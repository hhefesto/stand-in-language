// IC, native
// ==========

// nt.reduce (bend/Native.bend): bend/IC.bend's loop (`reduce`) in C, on
// the same net. The agents are one Array<U32>, eight words per agent; the
// templates another; the rest of the control state (Ctl) comes in and goes
// out as words. Every rule here is IC.bend's, word for word: the same
// agents allocated in the same order from the same free list, the same
// wires, the same LIFO stack of active pairs. So the net this leaves is
// the net IC.bend's loop would leave, and so are the interactions spent.
//
// It fires every pair it can and stops at the first it leaves to Bend:
// the rules that make a stuck value (their message is a Bend String, kept
// in Ctl's cold part), an applied unbounded-recursion step (--fast counts
// its unrolls there too), and a pair no rule fires. Bend fires that pair
// with IC.bend's own code (Native.bend's loop), then calls this again.
// An internal error comes back as a code (`why`) that Bend turns into
// IC.bend's message.
//
// The parts between `// <generated NAME>` and `// </generated>` are printed
// by bend/dev/genic.bend: the dispatch from IC.bend's rule.of, the rules from
// bend/Rules.bend's table. Change them there. What is written here by hand is
// the machine under them: the net's words, instantiation, guided copying and
// the loop.

// <generated dispatch>
#define NT_ROOT 1
#define NT_EXT 2
#define NT_ERA 3
#define NT_ZERO 4
#define NT_GATE 5
#define NT_CONST 6
#define NT_REF 7
#define NT_PAIR 8
#define NT_ABORTED 9
#define NT_DUP 10
#define NT_SPLIT 11
#define NT_SETENV 12
#define NT_APPLY 13
#define NT_SCRUT 14
#define NT_LEFT 16
#define NT_RIGHT 17
#define NT_STUCK 18
#define NT_KINDS 19

// The rules, as IC.bend's type Rule names them. NT_BEND: left to Bend.
enum {
  NT_NONE,
  NT_BEND,
  NT_SETENV_PAIR,
  NT_PASS,
  NT_APPLY_REF,
  NT_AWAIT_GATE,
  NT_PASS_APP,
  NT_SELECT_GATE,
  NT_SCRUT_PAIR,
  NT_PROJECT_LEFT,
  NT_PROJECT_RIGHT,
  NT_SPLIT_PAIR,
  NT_SPLIT_ZERO,
  NT_SPLIT_ABORTED,
  NT_SPLIT_STUCK,
  NT_ERA_PAIR,
  NT_ERA_ABORTED,
  NT_ERA_LEAF,
  NT_DUP_PLANNED,
  NT_DUP_ABORTED,
  NT_DUP_DUP,
  NT_DUP_LEAF,
  NT_OPEN,
};

// IC.bend's rule.of, for the first kind then the second.
static const u8 nt_rule[NT_KINDS][NT_KINDS] = {
  [NT_ERA] = {[NT_ZERO] = NT_ERA_LEAF, [NT_GATE] = NT_ERA_LEAF, [NT_CONST] = NT_ERA_LEAF, [NT_REF] = NT_ERA_LEAF, [NT_PAIR] = NT_ERA_PAIR, [NT_ABORTED] = NT_ERA_ABORTED, [NT_STUCK] = NT_ERA_LEAF, },
  [NT_DUP] = {[NT_ZERO] = NT_DUP_LEAF, [NT_GATE] = NT_DUP_LEAF, [NT_CONST] = NT_DUP_LEAF, [NT_REF] = NT_DUP_LEAF, [NT_PAIR] = NT_DUP_PLANNED, [NT_ABORTED] = NT_DUP_ABORTED, [NT_DUP] = NT_DUP_DUP, [NT_STUCK] = NT_DUP_LEAF, },
  [NT_SPLIT] = {[NT_ZERO] = NT_SPLIT_ZERO, [NT_GATE] = NT_BEND, [NT_CONST] = NT_OPEN, [NT_REF] = NT_BEND, [NT_PAIR] = NT_SPLIT_PAIR, [NT_ABORTED] = NT_SPLIT_ABORTED, [NT_STUCK] = NT_SPLIT_STUCK, },
  [NT_SETENV] = {[NT_ZERO] = NT_BEND, [NT_GATE] = NT_BEND, [NT_CONST] = NT_OPEN, [NT_REF] = NT_BEND, [NT_PAIR] = NT_SETENV_PAIR, [NT_ABORTED] = NT_PASS, [NT_STUCK] = NT_PASS, },
  [NT_APPLY] = {[NT_ZERO] = NT_BEND, [NT_GATE] = NT_AWAIT_GATE, [NT_CONST] = NT_OPEN, [NT_REF] = NT_APPLY_REF, [NT_PAIR] = NT_BEND, [NT_ABORTED] = NT_PASS_APP, [NT_STUCK] = NT_PASS_APP, },
  [NT_SCRUT] = {[NT_ZERO] = NT_SELECT_GATE, [NT_GATE] = NT_BEND, [NT_CONST] = NT_OPEN, [NT_REF] = NT_BEND, [NT_PAIR] = NT_SCRUT_PAIR, [NT_ABORTED] = NT_PASS, [NT_STUCK] = NT_PASS, },
  [NT_LEFT] = {[NT_ZERO] = NT_PASS, [NT_GATE] = NT_BEND, [NT_CONST] = NT_OPEN, [NT_REF] = NT_BEND, [NT_PAIR] = NT_PROJECT_LEFT, [NT_ABORTED] = NT_PASS, [NT_STUCK] = NT_PASS, },
  [NT_RIGHT] = {[NT_ZERO] = NT_PASS, [NT_GATE] = NT_BEND, [NT_CONST] = NT_OPEN, [NT_REF] = NT_BEND, [NT_PAIR] = NT_PROJECT_RIGHT, [NT_ABORTED] = NT_PASS, [NT_STUCK] = NT_PASS, },
};
// </generated>

// Internal errors (IC.bend's `fail` messages), for Bend to name.
#define NT_WHY_PAIR   1  // "dupRegion: nothing to pair"
#define NT_WHY_COPIES 2  // "dup-closure: no copies"

typedef struct {
  u32* m;    // the agents' words
  u32* t;    // the templates' words
  u32  sp, bump, free, label, fuel, err, cap, why;
  u32* js;   // guided copying's jobs (dupRegion), a stack of (s, p)
  u32  jn, jcap;
  u32* vs;   // and its copies
  u32  vn, vcap;
  Env  e;
  Term mt;   // the agents' block
  u32  tw;   // the templates' words (the GPU's copy, P8 N5)
} Nt;

// The x86-64 loop (generated below) reads Nt at these offsets.
_Static_assert(__builtin_offsetof(Nt, m) == 0 && __builtin_offsetof(Nt, t) == 8, "Nt's layout");
_Static_assert(__builtin_offsetof(Nt, sp) == 16 && __builtin_offsetof(Nt, bump) == 20, "Nt's layout");
_Static_assert(__builtin_offsetof(Nt, free) == 24 && __builtin_offsetof(Nt, label) == 28, "Nt's layout");
_Static_assert(__builtin_offsetof(Nt, fuel) == 32 && __builtin_offsetof(Nt, err) == 36, "Nt's layout");
_Static_assert(__builtin_offsetof(Nt, cap) == 40 && __builtin_offsetof(Nt, why) == 44, "Nt's layout");
_Static_assert(__builtin_offsetof(Nt, js) == 48 && __builtin_offsetof(Nt, jcap) == 60, "Nt's layout");
_Static_assert(__builtin_offsetof(Nt, vs) == 64 && __builtin_offsetof(Nt, vcap) == 76, "Nt's layout");

// The net
// -------

#define NT_K(x, n)  ((x)->m[(n) * 8])
#define NT_A(x, n)  ((x)->m[(n) * 8 + 4])
#define NT_B(x, n)  ((x)->m[(n) * 8 + 5])
#define NT_P1(x, n) ((x)->m[(n) * 8 + 2])
#define NT_P2(x, n) ((x)->m[(n) * 8 + 3])
#define NT_IDX(p)   (((p) >> 2) * 8 + 1 + ((p) & 3))

// grow: twice the room for agents and stacked pairs, the old ones copied
// over, the rest zero (a new block, as Array.new makes it).
static void nt_grow(Nt* x) {
  u64 words = (u64)x->cap * 8;
  u32 c = 0;
  while ((1ull << c) < words) {
    c += 1;
  }
  c += 1;
  u64 loc = heap_alloc(x->e, c - 1);
  u32* m = (u32*)blk_ptr(x->e.mem, loc, 0);
  memcpy(m, x->m, words * 4);
  memset(m + words, 0, words * 4);
  blk_free(x->e, x->mt);
  x->mt  = term_blk(false, c, loc);
  x->m   = m;
  x->cap = x->cap * 2;
}

// alloc: the last agent freed, else the next unused one.
static inline u32 nt_alloc(Nt* x, u32 k, u32 a, u32 b) {
  u32 id;
  if (x->free != 0) {
    id = x->free;
    x->free = x->m[id * 8 + 1];
  } else {
    if (x->bump >= x->cap) {
      nt_grow(x);
    }
    id = x->bump;
    x->bump = id + 1;
  }
  x->m[id * 8]     = k;
  x->m[id * 8 + 4] = a;
  x->m[id * 8 + 5] = b;
  return id;
}

// delete: the agent's kind cleared, and it heads the free list.
static inline void nt_delete(Nt* x, u32 n) {
  x->m[n * 8 + 1] = x->free;
  x->m[n * 8]     = 0;
  x->free         = n;
}

static inline void nt_push(Nt* x, u32 a, u32 b) {
  if (x->sp >= x->cap) {
    nt_grow(x);
  }
  x->m[x->sp * 8 + 6] = a;
  x->m[x->sp * 8 + 7] = b;
  x->sp += 1;
}

// connect: p wired to q; two principal ports meeting are an active pair.
static inline void nt_connect(Nt* x, u32 p, u32 q) {
  x->m[NT_IDX(p)] = q;
  x->m[NT_IDX(q)] = p;
  if ((p & 3) == 0 && (q & 3) == 0) {
    u32 a = p >> 2;
    u32 b = q >> 2;
    if (x->m[a * 8] > 2 && x->m[b * 8] > 2) {
      nt_push(x, a, b);
    }
  }
}

// spend: one interaction, or the error that fuel ran out.
static inline void nt_spend(Nt* x) {
  if (x->fuel == 0) {
    x->err = 1;
  } else {
    x->fuel -= 1;
  }
}

static inline void nt_del2(Nt* x, u32 n, u32 m) {
  nt_delete(x, n);
  nt_delete(x, m);
}

static inline void nt_fail(Nt* x, u32 why) {
  x->err = 2;
  x->why = why;
}

// Instantiation (IC.bend's `instantiate`; the store's layout is described
// there).
static inline u32 nt_tr(Nt* x, u32 p, u32 e, u32 env, u32 res, u32 map) {
  if ((p >> 2) == e) {
    return (p & 3) == 0 ? env : res;
  }
  return x->t[map + (p >> 2)] * 4 + (p & 3);
}

static void nt_instantiate(Nt* x, u32 tid, u32 env, u32 res) {
  u32* t   = x->t;
  u32 map  = t[1];
  u32 off  = t[2 + tid];
  u32 k    = t[off];
  u32 e    = t[off + 1];
  u32 l    = t[off + 2];
  u32 w    = t[off + 3];
  u32 base = x->label;
  x->label += l;
  for (u32 i = 0; i < k; i += 1) {
    if (i != e) {
      u32 at = off + 4 + 3 * i;
      u32 kk = t[at];
      t[map + i] = nt_alloc(x, kk, kk == NT_DUP ? t[at + 1] + base : t[at + 1], t[at + 2]);
    }
  }
  u32 at = off + 4 + 3 * k;
  for (u32 j = 0; j < w; j += 1, at += 2) {
    u32 p = nt_tr(x, t[at], e, env, res, map);
    u32 q = nt_tr(x, t[at + 1], e, env, res, map);
    nt_connect(x, p, q);
  }
}

// Guided copying (IC.bend's `region`): copy what the shapes vouch for and
// is materialized, agent by agent, a Dup of label l at every frontier.

#define NT_JOB_PAIR 0xFFFFFFFFu

static void nt_job(Nt* x, u32 s, u32 p) {
  if (x->jn + 2 > x->jcap) {
    x->jcap = x->jcap ? x->jcap * 2 : 256;
    x->js = realloc(x->js, x->jcap * sizeof(u32));
  }
  x->js[x->jn]     = s;
  x->js[x->jn + 1] = p;
  x->jn += 2;
}

static void nt_val(Nt* x, u32 v) {
  if (x->vn + 1 > x->vcap) {
    x->vcap = x->vcap ? x->vcap * 2 : 256;
    x->vs = realloc(x->vs, x->vcap * sizeof(u32));
  }
  x->vs[x->vn] = v;
  x->vn += 1;
}

// The walk's steps, for TELOMARE_IC_LOOP=prof (below).
static u64 np_region_jobs;

static void nt_region(Nt* x, u32 l) {
  while (x->jn > 0) {
    np_region_jobs += 1;
    x->jn -= 2;
    u32 s = x->js[x->jn];
    u32 p = x->js[x->jn + 1];
    if (s == NT_JOB_PAIR) {
      if (x->vn < 4) {
        nt_fail(x, NT_WHY_PAIR);
        x->jn = 0;
        return;
      }
      u32 b1 = x->vs[x->vn - 1];
      u32 b2 = x->vs[x->vn - 2];
      u32 a1 = x->vs[x->vn - 3];
      u32 a2 = x->vs[x->vn - 4];
      x->vn -= 4;
      u32 p1 = nt_alloc(x, NT_PAIR, 0, 0);
      u32 p2 = nt_alloc(x, NT_PAIR, 0, 0);
      nt_connect(x, p1 * 4 + 1, a1);
      nt_connect(x, p1 * 4 + 2, b1);
      nt_connect(x, p2 * 4 + 1, a2);
      nt_connect(x, p2 * 4 + 2, b2);
      nt_val(x, p2 * 4);
      nt_val(x, p1 * 4);
      continue;
    }
    u32 tag = x->t[s];
    u32 n   = p >> 2;
    u32 k   = NT_K(x, n);
    bool material = (p & 3) == 0;
    if (material && (k == NT_CONST || (tag == 1 && k == NT_ZERO) || (tag == 2 && k == NT_REF))) {
      u32 a = NT_A(x, n);
      u32 b = NT_B(x, n);
      nt_delete(x, n);
      u32 c1 = nt_alloc(x, k, a, b);
      u32 c2 = nt_alloc(x, k, a, b);
      nt_val(x, c2 * 4);
      nt_val(x, c1 * 4);
    } else if (material && k == NT_PAIR && (tag == 1 || tag == 4)) {
      u32 s1 = tag == 1 ? s : s + 2;
      u32 s2 = tag == 1 ? s : x->t[s + 1];
      u32 q1 = NT_P1(x, n);
      u32 q2 = NT_P2(x, n);
      nt_delete(x, n);
      nt_job(x, NT_JOB_PAIR, 0);
      nt_job(x, s2, q2);
      nt_job(x, s1, q1);
    } else {
      u32 d = nt_alloc(x, NT_DUP, l, 0);
      nt_connect(x, d * 4, p);
      nt_val(x, d * 4 + 2);
      nt_val(x, d * 4 + 1);
    }
  }
}

// The rules
// ---------

// A pair is (n, i) meeting (m, j), n first, as IC.bend's apply.rule has it.
typedef struct {
  u32 k, a, b, p1, p2;
} NtI;

static inline NtI nt_info(Nt* x, u32 n) {
  NtI i = {NT_K(x, n), NT_A(x, n), NT_B(x, n), NT_P1(x, n), NT_P2(x, n)};
  return i;
}

static void nt_dup_closure(Nt* x, u32 s, u32 n, NtI i, u32 m) {
  nt_spend(x);
  nt_delete(x, n);
  x->jn = 0;
  x->vn = 0;
  nt_job(x, s, m * 4);
  nt_region(x, i.a);
  if (x->vn < 2) {
    nt_fail(x, NT_WHY_COPIES);
    return;
  }
  u32 c1 = x->vs[x->vn - 1];
  u32 c2 = x->vs[x->vn - 2];
  nt_connect(x, c1, i.p1);
  nt_connect(x, c2, i.p2);
}

// A constant's part, word w: 0 as itself, a pair as a constant.
static inline u32 nt_const_node(Nt* x, u32 w) {
  return w == 0 ? nt_alloc(x, NT_ZERO, 0, 0) : nt_alloc(x, NT_CONST, w, 0);
}

// plan.of: where the plan of a pair headed at port p is, when p is a
// materialized code pointer whose code has one; else 0.
static inline u32 nt_plan_of(Nt* x, u32 p) {
  u32 h = p >> 2;
  if ((p & 3) == 0 && NT_K(x, h) == NT_REF) {
    return x->t[2 + x->t[0] + NT_A(x, h)];
  }
  return 0;
}

// <generated rules>
static void nt_dup_pair(Nt* x, u32 n, NtI i, u32 m, NtI j) {
  nt_spend(x);
  nt_del2(x, n, m);
  u32 p1 = nt_alloc(x, NT_PAIR, 0, 0);
  u32 p2 = nt_alloc(x, NT_PAIR, 0, 0);
  u32 dl = nt_alloc(x, NT_DUP, i.a, 0);
  u32 dr = nt_alloc(x, NT_DUP, i.a, 0);
  nt_connect(x, dl * 4, j.p1);
  nt_connect(x, dr * 4, j.p2);
  nt_connect(x, p1 * 4 + 1, dl * 4 + 1);
  nt_connect(x, p1 * 4 + 2, dr * 4 + 1);
  nt_connect(x, p2 * 4 + 1, dl * 4 + 2);
  nt_connect(x, p2 * 4 + 2, dr * 4 + 2);
  nt_connect(x, p1 * 4, i.p1);
  nt_connect(x, p2 * 4, i.p2);
}

// Inlined into its one caller: passed on the stack, the two infos cost a
// store-forwarding stall each (P8 N2: 15% of a run).
static inline __attribute__((always_inline)) void nt_apply(Nt* x, u8 r, u32 n, NtI i, u32 m, NtI j) {
  switch (r) {
    case NT_SETENV_PAIR: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 ap = nt_alloc(x, NT_APPLY, 0, 0);
      nt_connect(x, ap * 4, j.p1);
      nt_connect(x, ap * 4 + 1, j.p2);
      nt_connect(x, ap * 4 + 2, i.p1);
      return;
    }
    case NT_PASS: {
      nt_spend(x);
      nt_delete(x, n);
      nt_connect(x, m * 4, i.p1);
      return;
    }
    case NT_APPLY_REF: {
      nt_spend(x);
      nt_del2(x, n, m);
      nt_instantiate(x, j.a, i.p1, i.p2);
      return;
    }
    case NT_AWAIT_GATE: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 sc = nt_alloc(x, NT_SCRUT, 0, 0);
      nt_connect(x, sc * 4, i.p1);
      nt_connect(x, sc * 4 + 1, i.p2);
      return;
    }
    case NT_PASS_APP: {
      nt_spend(x);
      nt_delete(x, n);
      u32 e = nt_alloc(x, NT_ERA, 0, 0);
      nt_connect(x, e * 4, i.p1);
      nt_connect(x, m * 4, i.p2);
      return;
    }
    case NT_SELECT_GATE: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 sel = nt_alloc(x, NT_REF, 0, 4294967294u);
      nt_connect(x, sel * 4, i.p1);
      return;
    }
    case NT_SCRUT_PAIR: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 el = nt_alloc(x, NT_ERA, 0, 0);
      u32 er = nt_alloc(x, NT_ERA, 0, 0);
      nt_connect(x, el * 4, j.p1);
      nt_connect(x, er * 4, j.p2);
      u32 sel = nt_alloc(x, NT_REF, 1, 4294967293u);
      nt_connect(x, sel * 4, i.p1);
      return;
    }
    case NT_PROJECT_LEFT: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 e = nt_alloc(x, NT_ERA, 0, 0);
      nt_connect(x, e * 4, j.p2);
      nt_connect(x, j.p1, i.p1);
      return;
    }
    case NT_PROJECT_RIGHT: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 e = nt_alloc(x, NT_ERA, 0, 0);
      nt_connect(x, e * 4, j.p1);
      nt_connect(x, j.p2, i.p1);
      return;
    }
    case NT_SPLIT_PAIR: {
      nt_spend(x);
      nt_del2(x, n, m);
      nt_connect(x, j.p1, i.p1);
      nt_connect(x, j.p2, i.p2);
      return;
    }
    case NT_SPLIT_ZERO: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 c1 = nt_alloc(x, NT_ZERO, 0, 0);
      u32 c2 = nt_alloc(x, NT_ZERO, 0, 0);
      nt_connect(x, c1 * 4, i.p1);
      nt_connect(x, c2 * 4, i.p2);
      return;
    }
    case NT_SPLIT_ABORTED: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 l = x->label;
      x->label += 1;
      u32 dm = nt_alloc(x, NT_DUP, l, 0);
      nt_connect(x, dm * 4, j.p1);
      u32 a1 = nt_alloc(x, NT_ABORTED, j.a, 0);
      u32 a2 = nt_alloc(x, NT_ABORTED, j.a, 0);
      nt_connect(x, a1 * 4 + 1, dm * 4 + 1);
      nt_connect(x, a1 * 4, i.p1);
      nt_connect(x, a2 * 4 + 1, dm * 4 + 2);
      nt_connect(x, a2 * 4, i.p2);
      return;
    }
    case NT_SPLIT_STUCK: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 c1 = nt_alloc(x, NT_STUCK, j.a, 0);
      u32 c2 = nt_alloc(x, NT_STUCK, j.a, 0);
      nt_connect(x, c1 * 4, i.p1);
      nt_connect(x, c2 * 4, i.p2);
      return;
    }
    case NT_ERA_PAIR: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 el = nt_alloc(x, NT_ERA, 0, 0);
      u32 er = nt_alloc(x, NT_ERA, 0, 0);
      nt_connect(x, el * 4, j.p1);
      nt_connect(x, er * 4, j.p2);
      return;
    }
    case NT_ERA_ABORTED: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 e = nt_alloc(x, NT_ERA, 0, 0);
      nt_connect(x, e * 4, j.p1);
      return;
    }
    case NT_ERA_LEAF: {
      nt_spend(x);
      nt_del2(x, n, m);
      return;
    }
    case NT_DUP_PLANNED: {
      u32 s = nt_plan_of(x, j.p1);
      if (s == 0) {
        nt_dup_pair(x, n, i, m, j);
      } else {
        nt_dup_closure(x, s, n, i, m);
      }
      return;
    }
    case NT_DUP_ABORTED: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 a1 = nt_alloc(x, NT_ABORTED, j.a, 0);
      u32 a2 = nt_alloc(x, NT_ABORTED, j.a, 0);
      u32 dm = nt_alloc(x, NT_DUP, i.a, 0);
      nt_alloc(x, NT_ZERO, 0, 0);
      nt_connect(x, dm * 4, j.p1);
      nt_connect(x, a1 * 4 + 1, dm * 4 + 1);
      nt_connect(x, a2 * 4 + 1, dm * 4 + 2);
      nt_connect(x, a1 * 4, i.p1);
      nt_connect(x, a2 * 4, i.p2);
      return;
    }
    case NT_DUP_DUP: {
      nt_spend(x);
      nt_del2(x, n, m);
      if (i.a == j.a) {
        nt_connect(x, i.p1, j.p1);
        nt_connect(x, i.p2, j.p2);
      } else {
        u32 m1 = nt_alloc(x, NT_DUP, j.a, 0);
        u32 m2 = nt_alloc(x, NT_DUP, j.a, 0);
        u32 n1 = nt_alloc(x, NT_DUP, i.a, 0);
        u32 n2 = nt_alloc(x, NT_DUP, i.a, 0);
        nt_connect(x, m1 * 4, i.p1);
        nt_connect(x, m2 * 4, i.p2);
        nt_connect(x, n1 * 4, j.p1);
        nt_connect(x, n2 * 4, j.p2);
        nt_connect(x, m1 * 4 + 1, n1 * 4 + 1);
        nt_connect(x, m1 * 4 + 2, n2 * 4 + 1);
        nt_connect(x, m2 * 4 + 1, n1 * 4 + 2);
        nt_connect(x, m2 * 4 + 2, n2 * 4 + 2);
      }
      return;
    }
    case NT_DUP_LEAF: {
      nt_spend(x);
      nt_del2(x, n, m);
      u32 c1 = nt_alloc(x, j.k, j.a, j.b);
      u32 c2 = nt_alloc(x, j.k, j.a, j.b);
      nt_connect(x, c1 * 4, i.p1);
      nt_connect(x, c2 * 4, i.p2);
      return;
    }
    case NT_OPEN: {
      nt_spend(x);
      nt_delete(x, m);
      u32 v = nt_alloc(x, NT_PAIR, 0, 0);
      u32 cl = nt_const_node(x, x->t[j.a]);
      u32 cr = nt_const_node(x, x->t[j.a + 1]);
      nt_connect(x, v * 4 + 1, cl * 4);
      nt_connect(x, v * 4 + 2, cr * 4);
      nt_connect(x, v * 4, n * 4);
      return;
    }
  }
}
// </generated>

// Is fi the step of an unbounded recursion (Core.bend's is.limit)?
static inline bool nt_limit(u32 fi) {
  return fi >= 0x80000000u && fi <= 0xFFFFFFF2u;
}

// A turn of the loop: pop, skip a stale pair, fire. False where the loop
// stops: the next pair is Bend's to fire (it stays stacked).
static inline __attribute__((always_inline)) bool nt_step(Nt* x) {
  u32 top = x->sp - 1;
  u32 a   = x->m[top * 8 + 6];
  u32 b   = x->m[top * 8 + 7];
  u32 ka  = x->m[a * 8];
  u32 kb  = x->m[b * 8];
  if (ka == 0 || kb == 0 || x->m[a * 8 + 1] != b * 4 || x->m[b * 8 + 1] != a * 4) {
    x->sp = top;
    return true;
  }
  if (ka >= NT_KINDS || kb >= NT_KINDS) {
    return false;
  }
  u32 n = a;
  u32 m = b;
  u8  r = nt_rule[ka][kb];
  if (r == NT_NONE) {
    r = nt_rule[kb][ka];
    n = b;
    m = a;
  }
  if (r == NT_NONE || r == NT_BEND) {
    return false;
  }
  NtI i = nt_info(x, n);
  NtI j = nt_info(x, m);
  if (r == NT_APPLY_REF && nt_limit(j.b)) {
    return false;
  }
  x->sp = top;
  nt_apply(x, r, n, i, m, j);
  return true;
}

// The loop: turn until no pair is left, a rule failed, or the next pair is
// Bend's to fire.
static __attribute__((unused)) void nt_reduce(Nt* x) {
  while (x->err == 0 && x->sp != 0 && nt_step(x)) {
  }
}

// How parallel a run is (P8 N4)
// ----------------------------
//
// TELOMARE_IC_LOOP=prof runs C's loop, popping in TELOMARE_IC_ORDER's order
// (lifo, the default, as nt_reduce; bottom: the stack's bottom entry,
// swapped to the top; random: any, seeded by TELOMARE_IC_SEED), and keeps,
// for every stacked pair, its generation: the pairs a run starts with are
// generation 0, and a pair a rule makes is one past the pair the rule fired
// (a pair Bend fires counts as a rule too). The deepest generation is the
// run's critical path: no number of cores runs it in fewer rounds. At every
// run's end (the next run's start, or exit) it prints, on stderr, the
// interactions, the critical path, the guided copies and their walks, and
// the rounds a level-by-level schedule takes on P cores (each generation's
// pairs P at a time), an upper bound on a greedy schedule's. Only a
// measurement: the order changes the count (guided copying), never what a
// run shows.

static u32* np_gen;            // per stack slot
static u32  np_cap;
static u64* np_hist;           // pairs fired per generation
static u32  np_hcap;
static u32  np_depth;          // deepest generation fired this run
static u64  np_n, np_bend, np_calls, np_regions;
static u32  np_last_fuel = 0xFFFFFFFFu, np_last_sp, np_in_run;
static int  np_order = -1;     // 0 lifo, 1 bottom, 2 random
static u64  np_rng = 88172645463325252ull;
static u64  np_runs;

static void np_need(u32 n) {
  if (n > np_cap) {
    u32 c = np_cap ? np_cap : 1024;
    while (c < n) c *= 2;
    np_gen = realloc(np_gen, c * sizeof(u32));
    memset(np_gen + np_cap, 0, (c - np_cap) * sizeof(u32));
    np_cap = c;
  }
}

static void np_count(u32 g) {
  if (g >= np_hcap) {
    u32 c = np_hcap ? np_hcap : 1024;
    while (c <= g) c *= 2;
    np_hist = realloc(np_hist, c * sizeof(u64));
    memset(np_hist + np_hcap, 0, (c - np_hcap) * sizeof(u64));
    np_hcap = c;
  }
  np_hist[g] += 1;
  if (g + 1 > np_depth) np_depth = g + 1;
}

static void np_flush(void) {
  if (np_n == 0 && np_bend == 0) return;
  u64 rounds[4] = {0, 0, 0, 0};
  const u64 ps[4] = {2, 4, 8, 64};
  u64 wmax = 0, wide = 0;
  for (u32 g = 0; g < np_depth; g += 1) {
    u64 w = np_hist[g];
    if (w > wmax) wmax = w;
    if (w >= 8) wide += w;
    for (int k = 0; k < 4; k += 1) rounds[k] += (w + ps[k] - 1) / ps[k];
    np_hist[g] = 0;
  }
  u64 t1 = np_n + np_bend;
  fprintf(stderr, "ic prof run %llu: interactions %llu (bend %llu), calls %llu, critical path %u, "
          "most at once %llu, in rounds of 8 or more %.1f%%, regions %llu (%llu walk steps); "
          "speedup bound P=2 %.2f, P=4 %.2f, P=8 %.2f, P=64 %.2f, unbounded %.2f\n",
          (unsigned long long)np_runs, (unsigned long long)t1, (unsigned long long)np_bend,
          (unsigned long long)np_calls, np_depth, (unsigned long long)wmax,
          t1 ? 100.0 * wide / t1 : 0.0, (unsigned long long)np_regions, (unsigned long long)np_region_jobs,
          rounds[0] ? (double)t1 / rounds[0] : 0, rounds[1] ? (double)t1 / rounds[1] : 0,
          rounds[2] ? (double)t1 / rounds[2] : 0, rounds[3] ? (double)t1 / rounds[3] : 0,
          np_depth ? (double)t1 / np_depth : 0);
  np_n = np_bend = np_calls = np_region_jobs = np_regions = 0;
  np_depth = 0;
  np_runs += 1;
}

static u64 np_rand(void) {
  np_rng ^= np_rng << 13;
  np_rng ^= np_rng >> 7;
  np_rng ^= np_rng << 17;
  return np_rng;
}

static void np_swap(Nt* x, u32 r, u32 top) {
  u32 a = x->m[r * 8 + 6], b = x->m[r * 8 + 7], g = np_gen[r];
  x->m[r * 8 + 6] = x->m[top * 8 + 6];
  x->m[r * 8 + 7] = x->m[top * 8 + 7];
  np_gen[r] = np_gen[top];
  x->m[top * 8 + 6] = a;
  x->m[top * 8 + 7] = b;
  np_gen[top] = g;
}

static void nt_reduce_prof(Nt* x) {
  if (np_order < 0) {
    const char* o = getenv("TELOMARE_IC_ORDER");
    np_order = o == NULL ? 0 : strcmp(o, "bottom") == 0 ? 1 : strcmp(o, "random") == 0 ? 2 : 0;
    const char* s = getenv("TELOMARE_IC_SEED");
    if (s != NULL) np_rng = strtoull(s, NULL, 10) * 2654435761ull + 1;
    atexit(np_flush);
  }
  np_need(x->sp + 1);
  if (x->fuel > np_last_fuel || !np_in_run) {
    // a new run: its pairs are generation 0
    np_flush();
    for (u32 k = 0; k < x->sp; k += 1) np_gen[k] = 0;
    np_in_run = 1;
  } else if (np_last_sp > 0) {
    // Bend fired the pair C left on top (or found it stale): what it stacked
    // is one past it
    u32 bg = np_gen[np_last_sp - 1];
    for (u32 k = np_last_sp - 1; k < x->sp; k += 1) np_gen[k] = bg + 1;
    if (x->fuel < np_last_fuel) {
      np_bend += 1;
      np_count(bg);
    }
  }
  np_calls += 1;
  while (x->err == 0 && x->sp != 0) {
    u32 top = x->sp - 1;
    if (np_order == 1) np_swap(x, 0, top);
    else if (np_order == 2) np_swap(x, (u32)(np_rand() % x->sp), top);
    u32 a   = x->m[top * 8 + 6];
    u32 b   = x->m[top * 8 + 7];
    u32 ka  = x->m[a * 8];
    u32 kb  = x->m[b * 8];
    if (ka == 0 || kb == 0 || x->m[a * 8 + 1] != b * 4 || x->m[b * 8 + 1] != a * 4) {
      x->sp = top;
      continue;
    }
    if (ka >= NT_KINDS || kb >= NT_KINDS) {
      break;
    }
    u32 n = a;
    u32 m = b;
    u8  r = nt_rule[ka][kb];
    if (r == NT_NONE) {
      r = nt_rule[kb][ka];
      n = b;
      m = a;
    }
    if (r == NT_NONE || r == NT_BEND) {
      break;
    }
    NtI i = nt_info(x, n);
    NtI j = nt_info(x, m);
    if (r == NT_APPLY_REF && nt_limit(j.b)) {
      break;
    }
    u32 g = np_gen[top];
    x->sp = top;
    if (r == NT_DUP_PLANNED && nt_plan_of(x, j.p1) != 0) np_regions += 1;
    nt_apply(x, r, n, i, m, j);
    np_n += 1;
    np_count(g);
    np_need(x->sp + 1);
    for (u32 k = top; k < x->sp; k += 1) np_gen[k] = g + 1;
  }
  np_last_fuel = x->fuel;
  np_last_sp = x->sp;
}

// Many cores (P8 N4)
// ------------------
//
// With TELOMARE_IC_THREADS=N (1 to NTP_MAX), the pairs fire on N threads:
// this one and N - 1 workers, made at the first such call, that wait
// between calls (N = 1 measures what the threads' bookkeeping costs).
// Unset, nothing here runs.
//
// The net is C's, the rules are the same table's (printed again below over
// the threads' primitives). A thread keeps its own pairs, free list, run of
// fresh agents, labels and share of the fuel. Before a rule fires, the
// thread takes what the rule reads or writes of the net that is not its
// own: the pair's two agents, what their auxiliary ports are wired to, and
// for guided copying the whole region it copies and the agents at its
// frontier. An agent's owner is in its word 7 (a stack word in C's loop,
// unused here: the pairs are in the threads' bags), with the owner's epoch;
// a thread keeps what it took, so most rules find their agents its own
// already and take nothing, and lets go of everything at once by moving to
// its next epoch, between rules, when it has no pair left. When an agent is
// another's, the thread asks for it and fires the pair later; the other lets
// go of that agent between its rules (of everything, when two ask at once).
// Missing, a thread lets go of what it took for the pair, and of everything
// when the other thread comes first (a lower number): so of two threads that
// each have what the other wants, one gets on. The agents a thread makes are its own, and no other can reach
// them but through what it has. The pairs a rule makes go to the thread's
// own bag; a thread with none takes from the pairs the others give away
// when someone is hungry. When no thread has a pair, the call ends.
//
// What stays as on one thread: a pair left to Bend is set aside, and handed
// back stacked when the call ends, for Bend to fire as before. When a
// thread finds the fuel gone, every thread stops and the rest of the call
// runs on the one loop, with the fuel that is left, so a run dies of fuel as
// it does there. Growing the net stops every other thread first.
//
// What is not: the order pairs fire in. The displays do not depend on it,
// but the count does, through guided copying: a dup-closure copies what is
// materialized when it fires, and what is still being built becomes a
// frontier Dup, copied pair by pair later. So a threaded run's count can be
// a little more or less than C's (tictactoe's game: about 0.1% more), and
// can change from run to run. HANDOFF.md, P8, N4.

#include <pthread.h>

// TELOMARE_IC_REPORT, set: every call's loop, timed, on stderr (the
// threads' with what they did).
static bool nt_report(void) {
  static int r = -1;
  if (r < 0) {
    r = getenv("TELOMARE_IC_REPORT") != NULL;
  }
  return r;
}

#define NTP_MAX    64   // ids 1 to 64 fit NTP_IDB bits
#define NTP_CHUNK  4096  // fresh agents a thread takes at a time
#define NTP_LABELS 65536 // and labels
#define NTP_FUEL   4096  // and fuel
#define NTP_GIVE   16    // the fewest pairs a thread gives half of

typedef struct NtpSh NtpSh;

// A thread's epoch, the agent another thread asks it for (0: none), and
// whether two asked at once; word 7 of an agent it has is
// (epoch << NTP_IDB) | id.
#define NTP_IDB 7
#define NTP_IDM 127u
#define NTP_EPM ((1u << (32 - NTP_IDB)) - 1)

typedef struct {
  _Alignas(64) _Atomic u32 epoch;
  _Atomic u32 want;
  _Atomic u32 req;
} NtpOwn;

typedef struct {
  _Alignas(64) u32* m;   // the agents' words, as C's loop has them
  u32*   t;              // the templates (only read here)
  NtpSh* sh;
  u32    id;             // 1 + the thread's number: a lock's owner
  u32    free, ftail;    // own free list, and its last agent
  u32    bump, bend;     // own run of fresh agents [bump, bend)
  u32    lab, lend;      // own labels [lab, lend)
  u32    fuel;           // own share
  u32    err, why;
  u32*   js;             // guided copying's jobs and copies, as C's
  u32    jn, jcap;
  u32*   vs;
  u32    vn, vcap;
  u32*   map;            // instantiation's scratch (C's is in the templates)
  u32    mcap;
  u32*   bag;            // own pairs, two words each: [bh, bn) of them
  u32    bh, bn, bcap;
  u32    mine;           // what word 7 holds of an agent this thread has
  u32*   got;            // the agents taken for this pair, until it fires
  u32    gn, gcap;
  u32    blocker;        // the thread that had what it missed
  u64    rng;
  u32    backoff;
  u64    fired, misses, stale, mpair, maux, mregion, gives;
  char   pad[64];
} Ntp;

// What every thread reads at every pair shares a line; what is written often
// has a line of its own.
struct NtpSh {
  _Alignas(64) _Atomic u32 bump;  // next agent no thread has
  _Alignas(64) _Atomic u32 label;
  _Alignas(64) _Atomic u32 fuel;  // what no thread has taken
  _Alignas(64) _Atomic u32 grow;  // a thread grows the net
  _Atomic u32     stop;    // a rule failed
  _Atomic u32     dry;     // a thread found the fuel gone
  _Atomic u32     done;
  _Atomic u32     hungry;  // threads with no pair
  _Atomic u32     pool_n;
  _Alignas(64) _Atomic u32 parked; // threads waiting for a grow
  _Atomic u32     active;  // threads still in the call
  _Alignas(64) Nt* x;      // the net, and the Env it grows in
  u32             n;       // threads in this call
  pthread_mutex_t mu;      // the pool, idle, Bend's pairs
  u32*            pool;    // pairs given away, two words each
  u32             pn, pcap;
  u32             idle;
  u32*            bp;      // pairs left to Bend
  u32             bpn, bpcap;
  Ntp             ts[NTP_MAX];
  NtpOwn          own[NTP_MAX + 1];   // by id
};

static NtpSh ntp_sh = {.mu = PTHREAD_MUTEX_INITIALIZER};

static inline void ntp_pause(void) {
#if defined(__x86_64__) || defined(__i386__)
  __builtin_ia32_pause();
#endif
}

static __attribute__((noinline)) void ntp_more(u32** a, u32* cap, u32 need) {
  u32 c = *cap ? *cap : 256;
  while (c < need) {
    c *= 2;
  }
  *a   = realloc(*a, (u64)c * sizeof(u32));
  *cap = c;
}

static inline void ntp_room(u32** a, u32* cap, u32 need) {
  if (need > *cap) {
    ntp_more(a, cap, need);
  }
}

// Growing: every other thread still in the call parks first, wherever it
// is (between rules, or in a rule wanting room too); the net is grown as
// C's grows, and every thread's view of it moves.
static void ntp_park(Ntp* x) {
  NtpSh* sh = x->sh;
  atomic_fetch_add(&sh->parked, 1);
  while (atomic_load_explicit(&sh->grow, memory_order_acquire)) {
    ntp_pause();
  }
  atomic_fetch_sub(&sh->parked, 1);
}

static __attribute__((noinline)) void ntp_grow(Ntp* x) {
  NtpSh* sh = x->sh;
  for (;;) {
    if (atomic_load(&sh->grow)) {
      // another thread grows it: wait, then look again
      ntp_park(x);
      return;
    }
    // a grow before this one is over when its threads have all left it
    if (atomic_load(&sh->parked) == 0) {
      u32 no = 0;
      if (atomic_compare_exchange_strong(&sh->grow, &no, 1)) {
        break;
      }
    }
    ntp_pause();
  }
  while (atomic_load(&sh->parked) + 1 != atomic_load(&sh->active)) {
    ntp_pause();
  }
  nt_grow(sh->x);
  for (u32 k = 0; k < sh->n; k += 1) {
    sh->ts[k].m = sh->x->m;
  }
  atomic_store_explicit(&sh->grow, 0, memory_order_release);
}

// A run of fresh agents, growing the net when there are none left.
static __attribute__((noinline)) void ntp_claim(Ntp* x) {
  NtpSh* sh = x->sh;
  for (;;) {
    u32 b = atomic_load(&sh->bump);
    if ((u64)b + NTP_CHUNK <= sh->x->cap) {
      if (atomic_compare_exchange_weak(&sh->bump, &b, b + NTP_CHUNK)) {
        x->bump = b;
        x->bend = b + NTP_CHUNK;
        return;
      }
    } else {
      ntp_grow(x);
    }
  }
}

// An agent this thread makes is its own: no other can reach it yet.
static inline u32 ntp_alloc(Ntp* x, u32 k, u32 a, u32 b) {
  u32 id;
  if (x->free != 0) {
    id      = x->free;
    x->free = x->m[id * 8 + 1];
    if (x->free == 0) {
      x->ftail = 0;
    }
  } else {
    if (x->bump == x->bend) {
      ntp_claim(x);
    }
    id = x->bump;
    x->bump += 1;
  }
  x->m[id * 8]     = k;
  x->m[id * 8 + 4] = a;
  x->m[id * 8 + 5] = b;
  x->m[id * 8 + 7] = x->mine;
  return id;
}

// The agent stays this thread's; this thread alone reuses it.
static inline void ntp_delete(Ntp* x, u32 n) {
  x->m[n * 8 + 1] = x->free;
  x->m[n * 8]     = 0;
  if (x->free == 0) {
    x->ftail = n;
  }
  x->free = n;
}

static inline void ntp_del2(Ntp* x, u32 n, u32 m) {
  ntp_delete(x, n);
  ntp_delete(x, m);
}

static __attribute__((noinline)) void ntp_compact(Ntp* x) {
  memmove(x->bag, x->bag + 2 * x->bh, (u64)(x->bn - x->bh) * 2 * sizeof(u32));
  x->bn -= x->bh;
  x->bh = 0;
}

static inline void ntp_push(Ntp* x, u32 a, u32 b) {
  if (2 * (x->bn + 1) > x->bcap && x->bh > 0) {
    ntp_compact(x);
  }
  ntp_room(&x->bag, &x->bcap, 2 * (x->bn + 1));
  x->bag[2 * x->bn]     = a;
  x->bag[2 * x->bn + 1] = b;
  x->bn += 1;
}

static inline void ntp_connect(Ntp* x, u32 p, u32 q) {
  x->m[NT_IDX(p)] = q;
  x->m[NT_IDX(q)] = p;
  if ((p & 3) == 0 && (q & 3) == 0) {
    u32 a = p >> 2;
    u32 b = q >> 2;
    if (x->m[a * 8] > 2 && x->m[b * 8] > 2) {
      ntp_push(x, a, b);
    }
  }
}

// Every rule spends once, and the loop made sure there is fuel for it.
static inline void ntp_spend(Ntp* x) {
  x->fuel -= 1;
}

static inline void ntp_fail(Ntp* x, u32 why) {
  x->err = 2;
  x->why = why;
  atomic_store(&x->sh->stop, 1);
}

// l labels in a row, from the thread's own range.
static inline u32 ntp_labels(Ntp* x, u32 l) {
  if (x->lend - x->lab < l) {
    u32 c   = l > NTP_LABELS ? l : NTP_LABELS;
    x->lab  = atomic_fetch_add(&x->sh->label, c);
    x->lend = x->lab + c;
  }
  u32 base = x->lab;
  x->lab += l;
  return base;
}

static inline u32 ntp_fresh(Ntp* x) {
  return ntp_labels(x, 1);
}

static inline u32 ntp_tr(Ntp* x, u32 p, u32 e, u32 env, u32 res) {
  if ((p >> 2) == e) {
    return (p & 3) == 0 ? env : res;
  }
  return x->map[p >> 2] * 4 + (p & 3);
}

static void ntp_instantiate(Ntp* x, u32 tid, u32 env, u32 res) {
  u32* t   = x->t;
  u32 off  = t[2 + tid];
  u32 k    = t[off];
  u32 e    = t[off + 1];
  u32 l    = t[off + 2];
  u32 w    = t[off + 3];
  u32 base = ntp_labels(x, l);
  ntp_room(&x->map, &x->mcap, k);
  for (u32 i = 0; i < k; i += 1) {
    if (i != e) {
      u32 at = off + 4 + 3 * i;
      u32 kk = t[at];
      x->map[i] = ntp_alloc(x, kk, kk == NT_DUP ? t[at + 1] + base : t[at + 1], t[at + 2]);
    }
  }
  u32 at = off + 4 + 3 * k;
  for (u32 j = 0; j < w; j += 1, at += 2) {
    u32 p = ntp_tr(x, t[at], e, env, res);
    u32 q = ntp_tr(x, t[at + 1], e, env, res);
    ntp_connect(x, p, q);
  }
}

static inline void ntp_job(Ntp* x, u32 s, u32 p) {
  ntp_room(&x->js, &x->jcap, x->jn + 2);
  x->js[x->jn]     = s;
  x->js[x->jn + 1] = p;
  x->jn += 2;
}

static inline void ntp_val(Ntp* x, u32 v) {
  ntp_room(&x->vs, &x->vcap, x->vn + 1);
  x->vs[x->vn] = v;
  x->vn += 1;
}

// C's nt_region, on the thread's own stacks, over agents it has taken.
static void ntp_region(Ntp* x, u32 l) {
  while (x->jn > 0) {
    x->jn -= 2;
    u32 s = x->js[x->jn];
    u32 p = x->js[x->jn + 1];
    if (s == NT_JOB_PAIR) {
      if (x->vn < 4) {
        ntp_fail(x, NT_WHY_PAIR);
        x->jn = 0;
        return;
      }
      u32 b1 = x->vs[x->vn - 1];
      u32 b2 = x->vs[x->vn - 2];
      u32 a1 = x->vs[x->vn - 3];
      u32 a2 = x->vs[x->vn - 4];
      x->vn -= 4;
      u32 p1 = ntp_alloc(x, NT_PAIR, 0, 0);
      u32 p2 = ntp_alloc(x, NT_PAIR, 0, 0);
      ntp_connect(x, p1 * 4 + 1, a1);
      ntp_connect(x, p1 * 4 + 2, b1);
      ntp_connect(x, p2 * 4 + 1, a2);
      ntp_connect(x, p2 * 4 + 2, b2);
      ntp_val(x, p2 * 4);
      ntp_val(x, p1 * 4);
      continue;
    }
    u32 tag = x->t[s];
    u32 n   = p >> 2;
    u32 k   = NT_K(x, n);
    bool material = (p & 3) == 0;
    if (material && (k == NT_CONST || (tag == 1 && k == NT_ZERO) || (tag == 2 && k == NT_REF))) {
      u32 a = NT_A(x, n);
      u32 b = NT_B(x, n);
      ntp_delete(x, n);
      u32 c1 = ntp_alloc(x, k, a, b);
      u32 c2 = ntp_alloc(x, k, a, b);
      ntp_val(x, c2 * 4);
      ntp_val(x, c1 * 4);
    } else if (material && k == NT_PAIR && (tag == 1 || tag == 4)) {
      u32 s1 = tag == 1 ? s : s + 2;
      u32 s2 = tag == 1 ? s : x->t[s + 1];
      u32 q1 = NT_P1(x, n);
      u32 q2 = NT_P2(x, n);
      ntp_delete(x, n);
      ntp_job(x, NT_JOB_PAIR, 0);
      ntp_job(x, s2, q2);
      ntp_job(x, s1, q1);
    } else {
      u32 d = ntp_alloc(x, NT_DUP, l, 0);
      ntp_connect(x, d * 4, p);
      ntp_val(x, d * 4 + 2);
      ntp_val(x, d * 4 + 1);
    }
  }
}

static void ntp_dup_closure(Ntp* x, u32 s, u32 n, NtI i, u32 m) {
  ntp_spend(x);
  ntp_delete(x, n);
  x->jn = 0;
  x->vn = 0;
  ntp_job(x, s, m * 4);
  ntp_region(x, i.a);
  if (x->vn < 2) {
    ntp_fail(x, NT_WHY_COPIES);
    return;
  }
  u32 c1 = x->vs[x->vn - 1];
  u32 c2 = x->vs[x->vn - 2];
  ntp_connect(x, c1, i.p1);
  ntp_connect(x, c2, i.p2);
}

static inline u32 ntp_const_node(Ntp* x, u32 w) {
  return w == 0 ? ntp_alloc(x, NT_ZERO, 0, 0) : ntp_alloc(x, NT_CONST, w, 0);
}

static inline u32 ntp_plan_of(Ntp* x, u32 p) {
  u32 h = p >> 2;
  if ((p & 3) == 0 && NT_K(x, h) == NT_REF) {
    return x->t[2 + x->t[0] + NT_A(x, h)];
  }
  return 0;
}

static inline NtI ntp_info(Ntp* x, u32 n) {
  NtI i = {NT_K(x, n), NT_A(x, n), NT_B(x, n), NT_P1(x, n), NT_P2(x, n)};
  return i;
}

// <generated rules-par>
static const u8 ntp_aux[NT_KINDS] = {[NT_ROOT] = 0, [NT_EXT] = 1, [NT_ERA] = 0, [NT_ZERO] = 0, [NT_GATE] = 0, [NT_CONST] = 0, [NT_REF] = 0, [NT_PAIR] = 2, [NT_ABORTED] = 1, [NT_DUP] = 2, [NT_SPLIT] = 2, [NT_SETENV] = 1, [NT_APPLY] = 2, [NT_SCRUT] = 1, [NT_LEFT] = 1, [NT_RIGHT] = 1, [NT_STUCK] = 0, };

static void ntp_dup_pair(Ntp* x, u32 n, NtI i, u32 m, NtI j) {
  ntp_spend(x);
  ntp_del2(x, n, m);
  u32 p1 = ntp_alloc(x, NT_PAIR, 0, 0);
  u32 p2 = ntp_alloc(x, NT_PAIR, 0, 0);
  u32 dl = ntp_alloc(x, NT_DUP, i.a, 0);
  u32 dr = ntp_alloc(x, NT_DUP, i.a, 0);
  ntp_connect(x, dl * 4, j.p1);
  ntp_connect(x, dr * 4, j.p2);
  ntp_connect(x, p1 * 4 + 1, dl * 4 + 1);
  ntp_connect(x, p1 * 4 + 2, dr * 4 + 1);
  ntp_connect(x, p2 * 4 + 1, dl * 4 + 2);
  ntp_connect(x, p2 * 4 + 2, dr * 4 + 2);
  ntp_connect(x, p1 * 4, i.p1);
  ntp_connect(x, p2 * 4, i.p2);
}

// Inlined into its one caller: passed on the stack, the two infos cost a
// store-forwarding stall each (P8 N2: 15% of a run).
static inline __attribute__((always_inline)) void ntp_apply(Ntp* x, u8 r, u32 n, NtI i, u32 m, NtI j) {
  switch (r) {
    case NT_SETENV_PAIR: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 ap = ntp_alloc(x, NT_APPLY, 0, 0);
      ntp_connect(x, ap * 4, j.p1);
      ntp_connect(x, ap * 4 + 1, j.p2);
      ntp_connect(x, ap * 4 + 2, i.p1);
      return;
    }
    case NT_PASS: {
      ntp_spend(x);
      ntp_delete(x, n);
      ntp_connect(x, m * 4, i.p1);
      return;
    }
    case NT_APPLY_REF: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      ntp_instantiate(x, j.a, i.p1, i.p2);
      return;
    }
    case NT_AWAIT_GATE: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 sc = ntp_alloc(x, NT_SCRUT, 0, 0);
      ntp_connect(x, sc * 4, i.p1);
      ntp_connect(x, sc * 4 + 1, i.p2);
      return;
    }
    case NT_PASS_APP: {
      ntp_spend(x);
      ntp_delete(x, n);
      u32 e = ntp_alloc(x, NT_ERA, 0, 0);
      ntp_connect(x, e * 4, i.p1);
      ntp_connect(x, m * 4, i.p2);
      return;
    }
    case NT_SELECT_GATE: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 sel = ntp_alloc(x, NT_REF, 0, 4294967294u);
      ntp_connect(x, sel * 4, i.p1);
      return;
    }
    case NT_SCRUT_PAIR: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 el = ntp_alloc(x, NT_ERA, 0, 0);
      u32 er = ntp_alloc(x, NT_ERA, 0, 0);
      ntp_connect(x, el * 4, j.p1);
      ntp_connect(x, er * 4, j.p2);
      u32 sel = ntp_alloc(x, NT_REF, 1, 4294967293u);
      ntp_connect(x, sel * 4, i.p1);
      return;
    }
    case NT_PROJECT_LEFT: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 e = ntp_alloc(x, NT_ERA, 0, 0);
      ntp_connect(x, e * 4, j.p2);
      ntp_connect(x, j.p1, i.p1);
      return;
    }
    case NT_PROJECT_RIGHT: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 e = ntp_alloc(x, NT_ERA, 0, 0);
      ntp_connect(x, e * 4, j.p1);
      ntp_connect(x, j.p2, i.p1);
      return;
    }
    case NT_SPLIT_PAIR: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      ntp_connect(x, j.p1, i.p1);
      ntp_connect(x, j.p2, i.p2);
      return;
    }
    case NT_SPLIT_ZERO: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 c1 = ntp_alloc(x, NT_ZERO, 0, 0);
      u32 c2 = ntp_alloc(x, NT_ZERO, 0, 0);
      ntp_connect(x, c1 * 4, i.p1);
      ntp_connect(x, c2 * 4, i.p2);
      return;
    }
    case NT_SPLIT_ABORTED: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 l = ntp_fresh(x);
      u32 dm = ntp_alloc(x, NT_DUP, l, 0);
      ntp_connect(x, dm * 4, j.p1);
      u32 a1 = ntp_alloc(x, NT_ABORTED, j.a, 0);
      u32 a2 = ntp_alloc(x, NT_ABORTED, j.a, 0);
      ntp_connect(x, a1 * 4 + 1, dm * 4 + 1);
      ntp_connect(x, a1 * 4, i.p1);
      ntp_connect(x, a2 * 4 + 1, dm * 4 + 2);
      ntp_connect(x, a2 * 4, i.p2);
      return;
    }
    case NT_SPLIT_STUCK: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 c1 = ntp_alloc(x, NT_STUCK, j.a, 0);
      u32 c2 = ntp_alloc(x, NT_STUCK, j.a, 0);
      ntp_connect(x, c1 * 4, i.p1);
      ntp_connect(x, c2 * 4, i.p2);
      return;
    }
    case NT_ERA_PAIR: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 el = ntp_alloc(x, NT_ERA, 0, 0);
      u32 er = ntp_alloc(x, NT_ERA, 0, 0);
      ntp_connect(x, el * 4, j.p1);
      ntp_connect(x, er * 4, j.p2);
      return;
    }
    case NT_ERA_ABORTED: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 e = ntp_alloc(x, NT_ERA, 0, 0);
      ntp_connect(x, e * 4, j.p1);
      return;
    }
    case NT_ERA_LEAF: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      return;
    }
    case NT_DUP_PLANNED: {
      u32 s = ntp_plan_of(x, j.p1);
      if (s == 0) {
        ntp_dup_pair(x, n, i, m, j);
      } else {
        ntp_dup_closure(x, s, n, i, m);
      }
      return;
    }
    case NT_DUP_ABORTED: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 a1 = ntp_alloc(x, NT_ABORTED, j.a, 0);
      u32 a2 = ntp_alloc(x, NT_ABORTED, j.a, 0);
      u32 dm = ntp_alloc(x, NT_DUP, i.a, 0);
      ntp_alloc(x, NT_ZERO, 0, 0);
      ntp_connect(x, dm * 4, j.p1);
      ntp_connect(x, a1 * 4 + 1, dm * 4 + 1);
      ntp_connect(x, a2 * 4 + 1, dm * 4 + 2);
      ntp_connect(x, a1 * 4, i.p1);
      ntp_connect(x, a2 * 4, i.p2);
      return;
    }
    case NT_DUP_DUP: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      if (i.a == j.a) {
        ntp_connect(x, i.p1, j.p1);
        ntp_connect(x, i.p2, j.p2);
      } else {
        u32 m1 = ntp_alloc(x, NT_DUP, j.a, 0);
        u32 m2 = ntp_alloc(x, NT_DUP, j.a, 0);
        u32 n1 = ntp_alloc(x, NT_DUP, i.a, 0);
        u32 n2 = ntp_alloc(x, NT_DUP, i.a, 0);
        ntp_connect(x, m1 * 4, i.p1);
        ntp_connect(x, m2 * 4, i.p2);
        ntp_connect(x, n1 * 4, j.p1);
        ntp_connect(x, n2 * 4, j.p2);
        ntp_connect(x, m1 * 4 + 1, n1 * 4 + 1);
        ntp_connect(x, m1 * 4 + 2, n2 * 4 + 1);
        ntp_connect(x, m2 * 4 + 1, n1 * 4 + 2);
        ntp_connect(x, m2 * 4 + 2, n2 * 4 + 2);
      }
      return;
    }
    case NT_DUP_LEAF: {
      ntp_spend(x);
      ntp_del2(x, n, m);
      u32 c1 = ntp_alloc(x, j.k, j.a, j.b);
      u32 c2 = ntp_alloc(x, j.k, j.a, j.b);
      ntp_connect(x, c1 * 4, i.p1);
      ntp_connect(x, c2 * 4, i.p2);
      return;
    }
    case NT_OPEN: {
      ntp_spend(x);
      ntp_delete(x, m);
      u32 v = ntp_alloc(x, NT_PAIR, 0, 0);
      u32 cl = ntp_const_node(x, x->t[j.a]);
      u32 cr = ntp_const_node(x, x->t[j.a + 1]);
      ntp_connect(x, v * 4 + 1, cl * 4);
      ntp_connect(x, v * 4 + 2, cr * 4);
      ntp_connect(x, v * 4, n * 4);
      return;
    }
  }
}
// </generated>

// Owning
// ------

// Everything this thread has, let go of at once (between rules only): what
// it wrote is seen by whoever sees the new epoch.
static void ntp_let_go(Ntp* x) {
  NtpOwn* o = &x->sh->own[x->id];
  u32 e = (atomic_load_explicit(&o->epoch, memory_order_relaxed) + 1) & NTP_EPM;
  e = e == 0 ? 1 : e;
  atomic_store_explicit(&o->epoch, e, memory_order_release);
  x->mine = (e << NTP_IDB) | x->id;
}

// Agent a, taken: free (0, or its owner's epoch is past), or this thread's
// already. Another's now: ask for it.
static __attribute__((noinline)) bool ntp_take_slow(Ntp* x, u32 a) {
  u32* p = &x->m[a * 8 + 7];
  u32 w  = __atomic_load_n(p, __ATOMIC_ACQUIRE);
  for (;;) {
    if (w == x->mine) {
      return true;
    }
    if (w != 0) {
      u32 o = w & NTP_IDM;
      if (o != x->id && (w >> NTP_IDB) == atomic_load_explicit(&x->sh->own[o].epoch, memory_order_acquire)) {
        if (atomic_exchange_explicit(&x->sh->own[o].want, a, memory_order_relaxed) != 0) {
          atomic_store_explicit(&x->sh->own[o].req, 1, memory_order_relaxed);
        }
        x->blocker = o;
        return false;
      }
    }
    if (__atomic_compare_exchange_n(p, &w, x->mine, false, __ATOMIC_ACQUIRE, __ATOMIC_ACQUIRE)) {
      ntp_room(&x->got, &x->gcap, x->gn + 1);
      x->got[x->gn] = a;
      x->gn += 1;
      return true;
    }
  }
}

static inline bool ntp_take(Ntp* x, u32 a) {
  return x->m[a * 8 + 7] == x->mine || ntp_take_slow(x, a);
}

// The agents agent n's auxiliary ports are wired to by theirs. One whose
// principal port faces n is in no pair and in no other region, and only
// n's rule ever writes that port's word: it needs not be taken.
static inline bool ntp_take_aux(Ntp* x, u32 n) {
  u32 k = NT_K(x, n);
  for (u32 s = 1; s <= ntp_aux[k]; s += 1) {
    u32 q = x->m[n * 8 + 1 + s];
    if ((q & 3) != 0 && !ntp_take(x, q >> 2)) {
      return false;
    }
  }
  return true;
}

// The region guided copying would copy from m * 4 by shape s, and the
// agents at its frontier by an auxiliary port: the walk of ntp_region,
// reading only. (An agent at the frontier by its principal port is as a
// neighbor above; a material agent's kind is stable, as nothing but this
// rule can reach it by that port.)
static bool ntp_take_region(Ntp* x, u32 s, u32 m) {
  x->jn = 0;
  ntp_job(x, s, m * 4);
  while (x->jn > 0) {
    x->jn -= 2;
    u32 js = x->js[x->jn];
    u32 p  = x->js[x->jn + 1];
    u32 n  = p >> 2;
    u32 tag = x->t[js];
    bool material = (p & 3) == 0;
    u32 k   = material ? NT_K(x, n) : 0;
    bool pair = material && k == NT_PAIR && (tag == 1 || tag == 4);
    bool copied = pair || (material && (k == NT_CONST || (tag == 1 && k == NT_ZERO) || (tag == 2 && k == NT_REF)));
    if ((copied || !material) && !ntp_take(x, n)) {
      x->jn = 0;
      return false;
    }
    if (pair) {
      u32 s1 = tag == 1 ? js : js + 2;
      u32 s2 = tag == 1 ? js : x->t[js + 1];
      ntp_job(x, s2, NT_P2(x, n));
      ntp_job(x, s1, NT_P1(x, n));
    }
  }
  return true;
}

// The loop
// --------

static void ntp_bend(Ntp* x, u32 a, u32 b) {
  NtpSh* sh = x->sh;
  pthread_mutex_lock(&sh->mu);
  ntp_room(&sh->bp, &sh->bpcap, 2 * (sh->bpn + 1));
  sh->bp[2 * sh->bpn]     = a;
  sh->bp[2 * sh->bpn + 1] = b;
  sh->bpn += 1;
  pthread_mutex_unlock(&sh->mu);
}

// A pair with an agent another thread has: under the others, and tried
// again later.
static void ntp_miss(Ntp* x, u32 a, u32 b) {
  x->misses += 1;
  if (x->blocker < x->id) {
    ntp_let_go(x);
  } else {
    for (u32 k = 0; k < x->gn; k += 1) {
      __atomic_store_n(&x->m[x->got[k] * 8 + 7], 0, __ATOMIC_RELEASE);
    }
  }
  x->gn = 0;
  ntp_push(x, a, b);
  if (x->bn - x->bh > 1) {
    u32 k = 2 * (x->bn - 1);
    u32 o = 2 * x->bh;
    x->bag[k]     = x->bag[o];
    x->bag[k + 1] = x->bag[o + 1];
    x->bag[o]     = a;
    x->bag[o + 1] = b;
  } else {
    x->backoff = x->backoff < 1024 ? 2 * x->backoff + 1 : x->backoff;
    x->rng ^= x->rng << 13;
    x->rng ^= x->rng >> 7;
    x->rng ^= x->rng << 17;
    for (u32 k = (u32)(x->rng % (x->backoff + 1)); k > 0; k -= 1) {
      ntp_pause();
    }
  }
}

static bool ntp_refuel(Ntp* x) {
  NtpSh* sh = x->sh;
  u32 f = atomic_load(&sh->fuel);
  while (f != 0) {
    u32 take = f < NTP_FUEL ? f : NTP_FUEL;
    if (atomic_compare_exchange_weak(&sh->fuel, &f, f - take)) {
      x->fuel += take;
      return true;
    }
  }
  return false;
}

static void ntp_fire(Ntp* x, u32 a, u32 b) {
  NtpSh* sh = x->sh;
  x->gn = 0;
  if (x->fuel == 0 && !ntp_refuel(x)) {
    ntp_push(x, a, b);
    atomic_store(&sh->dry, 1);
    return;
  }
  if (!ntp_take(x, a) || !ntp_take(x, b)) {
    x->mpair += 1;
    ntp_miss(x, a, b);
    return;
  }
  u32 ka = x->m[a * 8];
  u32 kb = x->m[b * 8];
  if (ka == 0 || kb == 0 || x->m[a * 8 + 1] != b * 4 || x->m[b * 8 + 1] != a * 4) {
    x->stale += 1;
    return;
  }
  if (ka >= NT_KINDS || kb >= NT_KINDS) {
    ntp_bend(x, a, b);
    return;
  }
  u32 n = a;
  u32 m = b;
  u8  r = nt_rule[ka][kb];
  if (r == NT_NONE) {
    r = nt_rule[kb][ka];
    n = b;
    m = a;
  }
  if (r == NT_NONE || r == NT_BEND) {
    ntp_bend(x, a, b);
    return;
  }
  if (!ntp_take_aux(x, n) || !ntp_take_aux(x, m)) {
    x->maux += 1;
    ntp_miss(x, a, b);
    return;
  }
  NtI i = ntp_info(x, n);
  NtI j = ntp_info(x, m);
  if (r == NT_APPLY_REF && nt_limit(j.b)) {
    ntp_bend(x, a, b);
    return;
  }
  if (r == NT_DUP_PLANNED) {
    u32 s = ntp_plan_of(x, j.p1);
    if (s != 0 && !ntp_take_region(x, s, m)) {
      x->mregion += 1;
      ntp_miss(x, a, b);
      return;
    }
  }
  ntp_apply(x, r, n, i, m, j);
  x->fired += 1;
  x->backoff = 0;
}

// Pairs from the pool, for a thread with none; false when the call is
// over (no pair anywhere, or a thread stopped).
static bool ntp_find(Ntp* x) {
  NtpSh* sh = x->sh;
  ntp_let_go(x);
  pthread_mutex_lock(&sh->mu);
  sh->idle += 1;
  atomic_fetch_add(&sh->hungry, 1);
  for (;;) {
    if (sh->pn > 0) {
      u32 take = (sh->pn + sh->idle - 1) / sh->idle;
      x->bh = 0;
      x->bn = 0;
      ntp_room(&x->bag, &x->bcap, 2 * take);
      sh->pn -= take;
      memcpy(x->bag, sh->pool + 2 * sh->pn, (u64)take * 2 * sizeof(u32));
      x->bn = take;
      atomic_store(&sh->pool_n, sh->pn);
      sh->idle -= 1;
      atomic_fetch_sub(&sh->hungry, 1);
      pthread_mutex_unlock(&sh->mu);
      return true;
    }
    if (sh->idle == sh->n) {
      atomic_store(&sh->done, 1);
    }
    if (atomic_load(&sh->done) || atomic_load(&sh->stop) || atomic_load(&sh->dry)) {
      atomic_fetch_sub(&sh->hungry, 1);
      pthread_mutex_unlock(&sh->mu);
      return false;
    }
    pthread_mutex_unlock(&sh->mu);
    while (atomic_load_explicit(&sh->pool_n, memory_order_relaxed) == 0
           && !atomic_load_explicit(&sh->done, memory_order_relaxed)
           && !atomic_load_explicit(&sh->stop, memory_order_relaxed)
           && !atomic_load_explicit(&sh->dry, memory_order_relaxed)) {
      if (atomic_load_explicit(&sh->grow, memory_order_relaxed)) {
        ntp_park(x);
      }
      ntp_pause();
    }
    pthread_mutex_lock(&sh->mu);
  }
}

// Half its pairs, the oldest, for the hungry.
static void ntp_give(Ntp* x) {
  NtpSh* sh = x->sh;
  x->gives += 1;
  u32 h = (x->bn - x->bh) / 2;
  // the pairs' agents, let go of for whoever takes them
  for (u32 k = 2 * x->bh; k < 2 * (x->bh + h); k += 1) {
    u32 a = x->bag[k];
    if (x->m[a * 8 + 7] == x->mine) {
      __atomic_store_n(&x->m[a * 8 + 7], 0, __ATOMIC_RELEASE);
    }
  }
  pthread_mutex_lock(&sh->mu);
  ntp_room(&sh->pool, &sh->pcap, 2 * (sh->pn + h));
  memcpy(sh->pool + 2 * sh->pn, x->bag + 2 * x->bh, (u64)h * 2 * sizeof(u32));
  sh->pn += h;
  atomic_store(&sh->pool_n, sh->pn);
  pthread_mutex_unlock(&sh->mu);
  x->bh += h;
}

static void ntp_work(Ntp* x) {
  NtpSh* sh = x->sh;
  NtpOwn* own = &sh->own[x->id];
  // what the others may want of this thread is looked at every 8 pairs
  for (u32 tick = 0;; tick += 1) {
    if ((tick & 7) == 0 || x->bn == x->bh) {
      if (atomic_load_explicit(&sh->grow, memory_order_relaxed)) {
        ntp_park(x);
      }
      if (atomic_load_explicit(&own->want, memory_order_relaxed) != 0) {
        // what was written of it is seen by whoever takes it
        u32 a = atomic_exchange_explicit(&own->want, 0, memory_order_relaxed);
        if (a != 0 && x->m[a * 8 + 7] == x->mine) {
          __atomic_store_n(&x->m[a * 8 + 7], 0, __ATOMIC_RELEASE);
        }
      }
      if (atomic_load_explicit(&own->req, memory_order_relaxed)) {
        atomic_store_explicit(&own->req, 0, memory_order_relaxed);
        ntp_let_go(x);
      }
      if (atomic_load_explicit(&sh->stop, memory_order_relaxed) || atomic_load_explicit(&sh->dry, memory_order_relaxed)) {
        break;
      }
      if (x->bn == x->bh) {
        if (!ntp_find(x)) {
          break;
        }
        continue;
      }
      if (x->bn - x->bh >= NTP_GIVE && atomic_load_explicit(&sh->hungry, memory_order_relaxed) != 0
          && atomic_load_explicit(&sh->pool_n, memory_order_relaxed) == 0) {
        ntp_give(x);
      }
    }
    x->bn -= 1;
    ntp_fire(x, x->bag[2 * x->bn], x->bag[2 * x->bn + 1]);
  }
  // done with the net: a grow from now on does not wait for this thread
  atomic_fetch_sub(&sh->active, 1);
}

// The workers, made once, waiting between calls.
static pthread_mutex_t ntp_mu   = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t  ntp_go   = PTHREAD_COND_INITIALIZER;
static u32             ntp_gen;      // calls started
static u32             ntp_made;     // workers made
static u32             ntp_want;     // workers this call

static void* ntp_worker(void* arg) {
  u32 w    = (u32)(uintptr_t)arg;
  u32 seen = 0;
  for (;;) {
    pthread_mutex_lock(&ntp_mu);
    while (ntp_gen == seen || w >= ntp_want) {
      if (ntp_gen != seen) {
        seen = ntp_gen;   // a call without this worker
      }
      pthread_cond_wait(&ntp_go, &ntp_mu);
    }
    seen = ntp_gen;
    pthread_mutex_unlock(&ntp_mu);
    ntp_work(&ntp_sh.ts[w]);
  }
  return NULL;
}

// How many threads TELOMARE_IC_THREADS asks for (0, unset: none of this).
static u32 ntp_threads(void) {
  static int n = -1;
  if (n < 0) {
    const char* v = getenv("TELOMARE_IC_THREADS");
    n = v == NULL ? 0 : atoi(v);
    n = n < 0 ? 0 : n > NTP_MAX ? NTP_MAX : n;
  }
  return (u32)n;
}

// One call on n threads: the stack's pairs go to this thread's bag, word 7
// of every agent is cleared to be its lock, and when the threads are done
// their state goes back into x: the free lists and the runs of fresh agents
// left as one free list, the labels and the fuel no thread used, and the
// pairs left (Bend's on top) stacked.
static void ntp_reduce(Nt* x, u32 n) {
  NtpSh* sh = &ntp_sh;
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  sh->x = x;
  sh->n = n;
  atomic_store(&sh->bump, x->bump);
  atomic_store(&sh->label, x->label);
  atomic_store(&sh->fuel, x->fuel);
  atomic_store(&sh->stop, 0);
  atomic_store(&sh->dry, 0);
  atomic_store(&sh->grow, 0);
  atomic_store(&sh->parked, 0);
  atomic_store(&sh->hungry, 0);
  atomic_store(&sh->done, 0);
  atomic_store(&sh->pool_n, 0);
  atomic_store(&sh->active, n);
  sh->pn   = 0;
  sh->idle = 0;
  sh->bpn  = 0;
  for (u32 k = 0; k < n; k += 1) {
    Ntp* t = &sh->ts[k];
    t->m = x->m; t->t = x->t; t->sh = sh; t->id = k + 1;
    t->free = 0; t->ftail = 0; t->bump = t->bend = 0; t->lab = t->lend = 0;
    t->fuel = 0; t->err = 0; t->why = 0; t->jn = 0; t->vn = 0; t->bh = 0; t->bn = 0;
    atomic_store(&sh->own[k + 1].epoch, 1);
    atomic_store(&sh->own[k + 1].req, 0);
    atomic_store(&sh->own[k + 1].want, 0);
    t->mine = (1u << NTP_IDB) | (k + 1);
    t->gn = 0;
    t->blocker = 0;
    t->rng = 0x9E3779B97F4A7C15ull * (k + 1);
    t->backoff = 0; t->fired = 0; t->misses = 0; t->stale = 0;
    t->mpair = 0; t->maux = 0; t->mregion = 0; t->gives = 0;
  }
  Ntp* me   = &sh->ts[0];
  me->free  = x->free;   // its last agent unknown: this list goes last
  me->ftail = 0;
  ntp_room(&me->bag, &me->bcap, 2 * (x->sp + 1));
  for (u32 k = 0; k < x->sp; k += 1) {
    me->bag[2 * k]     = x->m[k * 8 + 6];
    me->bag[2 * k + 1] = x->m[k * 8 + 7];
  }
  me->bn = x->sp;
  for (u32 a = 0; a < x->cap; a += 1) {
    x->m[a * 8 + 7] = 0;
  }
  pthread_mutex_lock(&ntp_mu);
  while (ntp_made < n - 1) {
    pthread_t th;
    if (pthread_create(&th, NULL, ntp_worker, (void*)(uintptr_t)(ntp_made + 1)) != 0) {
      break;
    }
    pthread_detach(th);
    ntp_made += 1;
  }
  if (ntp_made < n - 1) {
    // fewer workers than asked: the others never come
    sh->n = n = ntp_made + 1;
    atomic_store(&sh->active, n);
  }
  ntp_want = n;
  ntp_gen += 1;
  pthread_cond_broadcast(&ntp_go);
  pthread_mutex_unlock(&ntp_mu);
  ntp_work(me);
  while (atomic_load(&sh->active) != 0) {
    ntp_pause();
  }
  // back to one net
  x->m = me->m;
  u32 acc = me->free;
  u32 fuel = atomic_load(&sh->fuel);
  u32 sp = 0;
  for (u32 k = 0; k < n; k += 1) {
    Ntp* t = &sh->ts[k];
    if (k != 0 && t->free != 0) {
      x->m[t->ftail * 8 + 1] = acc;
      acc = t->free;
    }
    for (u32 a = t->bump; a < t->bend; a += 1) {
      x->m[a * 8]     = 0;
      x->m[a * 8 + 1] = acc;
      acc = a;
    }
    fuel += t->fuel;
    if (t->err != 0 && x->err == 0) {
      x->err = t->err;
      x->why = t->why;
    }
  }
  x->free  = acc;
  x->bump  = atomic_load(&sh->bump);
  x->label = atomic_load(&sh->label);
  x->fuel  = fuel;
  for (u32 k = 0; k < n; k += 1) {
    Ntp* t = &sh->ts[k];
    for (u32 q = t->bh; q < t->bn; q += 1) {
      x->m[sp * 8 + 6] = t->bag[2 * q];
      x->m[sp * 8 + 7] = t->bag[2 * q + 1];
      sp += 1;
    }
  }
  for (u32 q = 0; q < sh->pn; q += 1) {
    x->m[sp * 8 + 6] = sh->pool[2 * q];
    x->m[sp * 8 + 7] = sh->pool[2 * q + 1];
    sp += 1;
  }
  for (u32 q = 0; q < sh->bpn; q += 1) {
    x->m[sp * 8 + 6] = sh->bp[2 * q];
    x->m[sp * 8 + 7] = sh->bp[2 * q + 1];
    sp += 1;
  }
  x->sp = sp;
  clock_gettime(CLOCK_MONOTONIC, &t1);
  if (nt_report()) {
    u64 fired = 0, misses = 0, stale = 0, mp = 0, ma = 0, mr = 0, gv = 0;
    for (u32 k = 0; k < n; k += 1) {
      fired += sh->ts[k].fired;
      misses += sh->ts[k].misses;
      stale += sh->ts[k].stale;
      mp += sh->ts[k].mpair; ma += sh->ts[k].maux; mr += sh->ts[k].mregion; gv += sh->ts[k].gives;
    }
    fprintf(stderr, "ic threads %u: %.2f ms, fired %llu, missed %llu (pair %llu, aux %llu, region %llu), "
            "gives %llu, stale %llu, Bend's %u, left %u%s\n", n,
            (t1.tv_sec - t0.tv_sec) * 1e3 + (t1.tv_nsec - t0.tv_nsec) / 1e6,
            (unsigned long long)fired, (unsigned long long)misses, (unsigned long long)mp,
            (unsigned long long)ma, (unsigned long long)mr, (unsigned long long)gv,
            (unsigned long long)stale, sh->bpn, sp, atomic_load(&sh->dry) ? ", out of fuel" : "");
  }
}

// The same loop in x86-64 assembly, printed from the same table (with
// instantiation and guided copying by hand): the machine it calls is C's,
// these three with the C calling convention. Guided copying's two stacks
// grow as nt_job and nt_val grow them, to hold need words.
#if defined(__x86_64__)
__attribute__((visibility("hidden"), noinline)) void nt_c_grow(Nt* x) {
  nt_grow(x);
}

__attribute__((visibility("hidden"), noinline)) void nt_c_jobs(Nt* x, u32 need) {
  while (need > x->jcap) {
    x->jcap = x->jcap ? x->jcap * 2 : 256;
  }
  x->js = realloc(x->js, x->jcap * sizeof(u32));
}

__attribute__((visibility("hidden"), noinline)) void nt_c_vals(Nt* x, u32 need) {
  while (need > x->vcap) {
    x->vcap = x->vcap ? x->vcap * 2 : 256;
  }
  x->vs = realloc(x->vs, x->vcap * sizeof(u32));
}

__attribute__((visibility("hidden"))) void nt_reduce_x64(Nt* x);

// <generated x64>
__asm__(
  ".text\n"
  ".p2align 4\n"
  ".globl nt_reduce_x64\n"
  ".hidden nt_reduce_x64\n"
  ".type nt_reduce_x64,@function\n"
  "nt_reduce_x64:\n"
  "pushq %rbp\n"
  "pushq %rbx\n"
  "pushq %r12\n"
  "pushq %r13\n"
  "pushq %r14\n"
  "pushq %r15\n"
  "subq $104,%rsp\n"
  "movq %rdi,%rbx\n"
  "movq (%rbx),%r12\n"
  "movl 16(%rbx),%r13d\n"
  "movl 20(%rbx),%r15d\n"
  "movl 24(%rbx),%r14d\n"
  ".Lnt_loop:\n"
  "cmpl $0,36(%rbx)\n"
  "jne .Lnt_done\n"
  "testl %r13d,%r13d\n"
  "jz .Lnt_done\n"
  "leal -1(%r13),%eax\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 24(%r12,%rdx),%r8d\n"
  "movl 28(%r12,%rdx),%r9d\n"
  "movl %r8d,%ecx\n"
  "shlq $5,%rcx\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl (%r12,%rcx),%esi\n"
  "movl (%r12,%rdx),%edi\n"
  "testl %esi,%esi\n"
  "jz .Lnt_stale\n"
  "testl %edi,%edi\n"
  "jz .Lnt_stale\n"
  "leal (,%r9,4),%r10d\n"
  "cmpl %r10d,4(%r12,%rcx)\n"
  "jne .Lnt_stale\n"
  "leal (,%r8,4),%r10d\n"
  "cmpl %r10d,4(%r12,%rdx)\n"
  "jne .Lnt_stale\n"
  "cmpl $19,%esi\n"
  "jae .Lnt_done\n"
  "cmpl $19,%edi\n"
  "jae .Lnt_done\n"
  "imull $19,%esi,%r10d\n"
  "addl %edi,%r10d\n"
  "leaq .Lnt_table(%rip),%r11\n"
  "movzbl (%r11,%r10),%r10d\n"
  "testl $128,%r10d\n"
  "jz 1f\n"
  "andl $127,%r10d\n"
  "movl %r8d,%ecx\n"
  "movl %r9d,%r8d\n"
  "movl %ecx,%r9d\n"
  "1:\n"
  "cmpl $1,%r10d\n"
  "jbe .Lnt_done\n"
  "cmpl $4,%r10d\n"
  "jne 2f\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 20(%r12,%rdx),%edx\n"
  "cmpl $2147483648,%edx\n"
  "jb 2f\n"
  "cmpl $4294967282,%edx\n"
  "jbe .Lnt_done\n"
  "2:\n"
  "movl %eax,%r13d\n"
  "leaq .Lnt_rules(%rip),%rcx\n"
  "movslq (%rcx,%r10,4),%rdx\n"
  "addq %rcx,%rdx\n"
  "jmp *%rdx\n"
  ".Lnt_stale:\n"
  "movl %eax,%r13d\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SETENV_PAIR:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $13,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_PASS:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "leal (,%r9,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_APPLY_REF:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "movl %r8d,0(%rsp)\n"
  "movl %r9d,4(%rsp)\n"
  "movl %r10d,8(%rsp)\n"
  "movl %r11d,12(%rsp)\n"
  "movl %esi,16(%rsp)\n"
  "movl %edi,20(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movq 8(%rbx),%rsi\n"
  "movl 4(%rsi),%edi\n"
  "movl 28(%rsp),%eax\n"
  "addl $2,%eax\n"
  "movl (%rsi,%rax,4),%eax\n"
  "movl (%rsi,%rax,4),%ecx\n"
  "movl %ecx,76(%rsp)\n"
  "movl 4(%rsi,%rax,4),%r8d\n"
  "movl 8(%rsi,%rax,4),%edx\n"
  "movl 12(%rsi,%rax,4),%ecx\n"
  "movl %ecx,80(%rsp)\n"
  "movl 28(%rbx),%ecx\n"
  "movl %ecx,84(%rsp)\n"
  "addl %edx,28(%rbx)\n"
  "leal 4(%rax),%r9d\n"
  "xorl %ebp,%ebp\n"
  ".Lx_NT_APPLY_REF_agent:\n"
  "cmpl 76(%rsp),%ebp\n"
  "jae .Lx_NT_APPLY_REF_wires\n"
  "cmpl %r8d,%ebp\n"
  "je .Lx_NT_APPLY_REF_next\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl (%rsi,%r9,4),%ecx\n"
  "movl %ecx,(%r12,%rdx)\n"
  "cmpl $10,%ecx\n"
  "movl 4(%rsi,%r9,4),%ecx\n"
  "jne 1f\n"
  "addl 84(%rsp),%ecx\n"
  "1:\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl 8(%rsi,%r9,4),%ecx\n"
  "movl %ecx,20(%r12,%rdx)\n"
  "leal (%rdi,%rbp),%ecx\n"
  "movl %eax,(%rsi,%rcx,4)\n"
  ".Lx_NT_APPLY_REF_next:\n"
  "addl $3,%r9d\n"
  "incl %ebp\n"
  "jmp .Lx_NT_APPLY_REF_agent\n"
  ".Lx_NT_APPLY_REF_wires:\n"
  "xorl %ebp,%ebp\n"
  ".Lx_NT_APPLY_REF_wire:\n"
  "cmpl 80(%rsp),%ebp\n"
  "jae .Lx_NT_APPLY_REF_done\n"
  "movl (%rsi,%r9,4),%eax\n"
  "movl %eax,%edx\n"
  "shrl $2,%edx\n"
  "cmpl %r8d,%edx\n"
  "jne 1f\n"
  "testl $3,%eax\n"
  "movl %r10d,%eax\n"
  "cmovnel %r11d,%eax\n"
  "jmp 2f\n"
  "1:\n"
  "andl $3,%eax\n"
  "addl %edi,%edx\n"
  "movl (%rsi,%rdx,4),%edx\n"
  "leal (%rax,%rdx,4),%eax\n"
  "2:\n"
  "movl 4(%rsi,%r9,4),%ecx\n"
  "movl %ecx,%edx\n"
  "shrl $2,%edx\n"
  "cmpl %r8d,%edx\n"
  "jne 1f\n"
  "testl $3,%ecx\n"
  "movl %r10d,%ecx\n"
  "cmovnel %r11d,%ecx\n"
  "jmp 2f\n"
  "1:\n"
  "andl $3,%ecx\n"
  "addl %edi,%edx\n"
  "movl (%rsi,%rdx,4),%edx\n"
  "leal (%rcx,%rdx,4),%ecx\n"
  "2:\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "addl $2,%r9d\n"
  "incl %ebp\n"
  "jmp .Lx_NT_APPLY_REF_wire\n"
  ".Lx_NT_APPLY_REF_done:\n"
  "movl 0(%rsp),%r8d\n"
  "movl 4(%rsp),%r9d\n"
  "movl 8(%rsp),%r10d\n"
  "movl 12(%rsp),%r11d\n"
  "movl 16(%rsp),%esi\n"
  "movl 20(%rsp),%edi\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_AWAIT_GATE:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $14,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_PASS_APP:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "leal (,%r9,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SELECT_GATE:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $7,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $4294967294,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SCRUT_PAIR:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $7,(%r12,%rdx)\n"
  "movl $1,16(%r12,%rdx)\n"
  "movl $4294967293,20(%r12,%rdx)\n"
  "movl %eax,56(%rsp)\n"
  "movl 56(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_PROJECT_LEFT:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl %esi,%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_PROJECT_RIGHT:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl %edi,%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SPLIT_PAIR:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %esi,%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl %edi,%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SPLIT_ZERO:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $4,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $4,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SPLIT_ABORTED:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl 28(%rbx),%eax\n"
  "movl %eax,48(%rsp)\n"
  "incl 28(%rbx)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 48(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $9,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,56(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $9,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,60(%rsp)\n"
  "movl 56(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 52(%rsp),%ecx\n"
  "leal 1(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 56(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 60(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 52(%rsp),%ecx\n"
  "leal 2(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 60(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_SPLIT_STUCK:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $18,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $18,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_ERA_PAIR:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_ERA_ABORTED:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rdx),%esi\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $3,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_ERA_LEAF:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_DUP_PLANNED:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 16(%r12,%rax),%ecx\n"
  "movl %ecx,24(%rsp)\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "movl %r8d,0(%rsp)\n"
  "movl %r9d,4(%rsp)\n"
  "movl %r10d,8(%rsp)\n"
  "movl %r11d,12(%rsp)\n"
  "movl %esi,16(%rsp)\n"
  "movl %edi,20(%rsp)\n"
  "movl %esi,%eax\n"
  "testl $3,%eax\n"
  "jnz .Lx_NT_DUP_PLANNED_plain\n"
  "shrl $2,%eax\n"
  "shlq $5,%rax\n"
  "cmpl $7,(%r12,%rax)\n"
  "jne .Lx_NT_DUP_PLANNED_plain\n"
  "movl 16(%r12,%rax),%eax\n"
  "movq 8(%rbx),%rcx\n"
  "addl (%rcx),%eax\n"
  "addl $2,%eax\n"
  "movl (%rcx,%rax,4),%eax\n"
  "testl %eax,%eax\n"
  "jz .Lx_NT_DUP_PLANNED_plain\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %eax,%r10d\n"
  "movq 48(%rbx),%rsi\n"
  "movq 64(%rbx),%rdi\n"
  "xorl %r8d,%r8d\n"
  "xorl %r9d,%r9d\n"
  "leal 2(%r8),%eax\n"
  "cmpl 60(%rbx),%eax\n"
  "jbe 1f\n"
  "call .Lnt_jobs\n"
  "movq 48(%rbx),%rsi\n"
  "1:\n"
  "movl %r10d,(%rsi)\n"
  "movl 4(%rsp),%eax\n"
  "shll $2,%eax\n"
  "movl %eax,4(%rsi)\n"
  "movl $2,%r8d\n"
  ".Lx_NT_DUP_PLANNED_job:\n"
  "testl %r8d,%r8d\n"
  "jz .Lx_NT_DUP_PLANNED_end\n"
  "subl $2,%r8d\n"
  "movl (%rsi,%r8,4),%r10d\n"
  "movl 4(%rsi,%r8,4),%r11d\n"
  "cmpl $4294967295,%r10d\n"
  "jne .Lx_NT_DUP_PLANNED_node\n"
  "cmpl $4,%r9d\n"
  "jb .Lx_NT_DUP_PLANNED_fail\n"
  "movl -4(%rdi,%r9,4),%eax\n"
  "movl %eax,88(%rsp)\n"
  "movl -8(%rdi,%r9,4),%eax\n"
  "movl %eax,92(%rsp)\n"
  "movl -12(%rdi,%r9,4),%eax\n"
  "movl %eax,96(%rsp)\n"
  "movl -16(%rdi,%r9,4),%eax\n"
  "movl %eax,100(%rsp)\n"
  "subl $4,%r9d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $8,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,40(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $8,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,44(%rsp)\n"
  "movl 40(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 96(%rsp),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 40(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 88(%rsp),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 44(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 100(%rsp),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 44(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 92(%rsp),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 44(%rsp),%eax\n"
  "shll $2,%eax\n"
  "movl %eax,(%rdi,%r9,4)\n"
  "movl 40(%rsp),%eax\n"
  "shll $2,%eax\n"
  "movl %eax,4(%rdi,%r9,4)\n"
  "addl $2,%r9d\n"
  "jmp .Lx_NT_DUP_PLANNED_job\n"
  ".Lx_NT_DUP_PLANNED_node:\n"
  "testl $3,%r11d\n"
  "jnz .Lx_NT_DUP_PLANNED_dup\n"
  "movq 8(%rbx),%rcx\n"
  "movl (%rcx,%r10,4),%ecx\n"
  "movl %r11d,%eax\n"
  "shrl $2,%eax\n"
  "shlq $5,%rax\n"
  "movl (%r12,%rax),%edx\n"
  "cmpl $6,%edx\n"
  "je .Lx_NT_DUP_PLANNED_leaf\n"
  "cmpl $4,%edx\n"
  "jne 1f\n"
  "cmpl $1,%ecx\n"
  "je .Lx_NT_DUP_PLANNED_leaf\n"
  "1:\n"
  "cmpl $7,%edx\n"
  "jne 1f\n"
  "cmpl $2,%ecx\n"
  "je .Lx_NT_DUP_PLANNED_leaf\n"
  "1:\n"
  "cmpl $8,%edx\n"
  "jne .Lx_NT_DUP_PLANNED_dup\n"
  "movl %r10d,%edx\n"
  "movl %r10d,%ebp\n"
  "cmpl $1,%ecx\n"
  "je 1f\n"
  "cmpl $4,%ecx\n"
  "jne .Lx_NT_DUP_PLANNED_dup\n"
  "leal 2(%r10),%edx\n"
  "movq 8(%rbx),%rcx\n"
  "movl 4(%rcx,%r10,4),%ebp\n"
  "1:\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl %r14d,4(%r12,%rax)\n"
  "movl $0,(%r12,%rax)\n"
  "shrq $5,%rax\n"
  "movl %eax,%r14d\n"
  "leal 6(%r8),%eax\n"
  "cmpl 60(%rbx),%eax\n"
  "jbe 1f\n"
  "call .Lnt_jobs\n"
  "movq 48(%rbx),%rsi\n"
  "1:\n"
  "movl $4294967295,(%rsi,%r8,4)\n"
  "movl $0,4(%rsi,%r8,4)\n"
  "movl %ebp,8(%rsi,%r8,4)\n"
  "movl %r11d,12(%rsi,%r8,4)\n"
  "movl %edx,16(%rsi,%r8,4)\n"
  "movl %r10d,20(%rsi,%r8,4)\n"
  "addl $6,%r8d\n"
  "jmp .Lx_NT_DUP_PLANNED_job\n"
  ".Lx_NT_DUP_PLANNED_leaf:\n"
  "movl 16(%r12,%rax),%r10d\n"
  "movl 20(%r12,%rax),%r11d\n"
  "movl %r14d,4(%r12,%rax)\n"
  "movl $0,(%r12,%rax)\n"
  "shrq $5,%rax\n"
  "movl %eax,%r14d\n"
  "movl %edx,%ebp\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl %ebp,(%r12,%rdx)\n"
  "movl %r10d,16(%r12,%rdx)\n"
  "movl %r11d,20(%r12,%rdx)\n"
  "movl %eax,88(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl %ebp,(%r12,%rdx)\n"
  "movl %r10d,16(%r12,%rdx)\n"
  "movl %r11d,20(%r12,%rdx)\n"
  "movl %eax,92(%rsp)\n"
  "leal 2(%r9),%eax\n"
  "cmpl 76(%rbx),%eax\n"
  "jbe 1f\n"
  "call .Lnt_vals\n"
  "movq 64(%rbx),%rdi\n"
  "1:\n"
  "movl 92(%rsp),%eax\n"
  "shll $2,%eax\n"
  "movl %eax,(%rdi,%r9,4)\n"
  "movl 88(%rsp),%eax\n"
  "shll $2,%eax\n"
  "movl %eax,4(%rdi,%r9,4)\n"
  "addl $2,%r9d\n"
  "jmp .Lx_NT_DUP_PLANNED_job\n"
  ".Lx_NT_DUP_PLANNED_dup:\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 24(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,88(%rsp)\n"
  "shll $2,%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "leal 2(%r9),%eax\n"
  "cmpl 76(%rbx),%eax\n"
  "jbe 1f\n"
  "call .Lnt_vals\n"
  "movq 64(%rbx),%rdi\n"
  "1:\n"
  "movl 88(%rsp),%eax\n"
  "leal 2(,%rax,4),%ecx\n"
  "movl %ecx,(%rdi,%r9,4)\n"
  "leal 1(,%rax,4),%ecx\n"
  "movl %ecx,4(%rdi,%r9,4)\n"
  "addl $2,%r9d\n"
  "jmp .Lx_NT_DUP_PLANNED_job\n"
  ".Lx_NT_DUP_PLANNED_fail:\n"
  "movl $2,36(%rbx)\n"
  "movl $1,44(%rbx)\n"
  ".Lx_NT_DUP_PLANNED_end:\n"
  "cmpl $2,%r9d\n"
  "jae 1f\n"
  "movl $2,36(%rbx)\n"
  "movl $2,44(%rbx)\n"
  "jmp .Lnt_loop\n"
  "1:\n"
  "movl -4(%rdi,%r9,4),%eax\n"
  "movl 8(%rsp),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl -8(%rdi,%r9,4),%eax\n"
  "movl 12(%rsp),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_DUP_PLANNED_plain:\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $8,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $8,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 24(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,56(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 24(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,60(%rsp)\n"
  "movl 56(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 60(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 1(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 60(%rsp),%ecx\n"
  "leal 1(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 2(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 60(%rsp),%ecx\n"
  "leal 2(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_DUP_ABORTED:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 16(%r12,%rax),%ecx\n"
  "movl %ecx,24(%rsp)\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $9,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $9,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 24(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,56(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $4,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl 56(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 1(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 2(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_DUP_DUP:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 16(%r12,%rax),%ecx\n"
  "movl %ecx,24(%rsp)\n"
  "movl 8(%r12,%rdx),%esi\n"
  "movl 12(%r12,%rdx),%edi\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl 24(%rsp),%eax\n"
  "cmpl 28(%rsp),%eax\n"
  "jne .Lx_NT_DUP_DUP_differ\n"
  "movl %r10d,%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl %r11d,%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_DUP_DUP_differ:\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 24(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,56(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $10,(%r12,%rdx)\n"
  "movl 24(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,60(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 56(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %esi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 60(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %edi,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 1(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 60(%rsp),%ecx\n"
  "leal 1(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 2(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 60(%rsp),%ecx\n"
  "leal 2(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_DUP_LEAF:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 8(%r12,%rax),%r10d\n"
  "movl 12(%r12,%rax),%r11d\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "movl 20(%r12,%rdx),%ecx\n"
  "movl %ecx,32(%rsp)\n"
  "movl (%r12,%rdx),%ecx\n"
  "movl %ecx,36(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r8d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r8d,%r14d\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl 36(%rsp),%ecx\n"
  "movl %ecx,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl 32(%rsp),%ecx\n"
  "movl %ecx,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl 36(%rsp),%ecx\n"
  "movl %ecx,(%r12,%rdx)\n"
  "movl 28(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl 32(%rsp),%ecx\n"
  "movl %ecx,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r10d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 52(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "movl %r11d,%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lx_NT_OPEN:\n"
  "movl %r8d,%eax\n"
  "shlq $5,%rax\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl 16(%r12,%rdx),%ecx\n"
  "movl %ecx,28(%rsp)\n"
  "cmpl $0,32(%rbx)\n"
  "je 1f\n"
  "decl 32(%rbx)\n"
  "jmp 2f\n"
  "1:\n"
  "movl $1,36(%rbx)\n"
  "2:\n"
  "movl %r9d,%edx\n"
  "shlq $5,%rdx\n"
  "movl %r14d,4(%r12,%rdx)\n"
  "movl $0,(%r12,%rdx)\n"
  "movl %r9d,%r14d\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl $8,(%r12,%rdx)\n"
  "movl $0,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,48(%rsp)\n"
  "movq 8(%rbx),%rcx\n"
  "movl 28(%rsp),%edx\n"
  "movl (%rcx,%rdx,4),%eax\n"
  "movl %eax,44(%rsp)\n"
  "movl $4,%edx\n"
  "movl $6,%ecx\n"
  "testl %eax,%eax\n"
  "cmovnel %ecx,%edx\n"
  "movl %edx,40(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl 40(%rsp),%ecx\n"
  "movl %ecx,(%r12,%rdx)\n"
  "movl 44(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,52(%rsp)\n"
  "movq 8(%rbx),%rcx\n"
  "movl 28(%rsp),%edx\n"
  "incl %edx\n"
  "movl (%rcx,%rdx,4),%eax\n"
  "movl %eax,44(%rsp)\n"
  "movl $4,%edx\n"
  "movl $6,%ecx\n"
  "testl %eax,%eax\n"
  "cmovnel %ecx,%edx\n"
  "movl %edx,40(%rsp)\n"
  "movl %r14d,%eax\n"
  "testl %eax,%eax\n"
  "jz 1f\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "movl 4(%r12,%rdx),%r14d\n"
  "jmp 2f\n"
  "1:\n"
  "cmpl 40(%rbx),%r15d\n"
  "jb 3f\n"
  "call .Lnt_grow\n"
  "3:\n"
  "movl %r15d,%eax\n"
  "incl %r15d\n"
  "movl %eax,%edx\n"
  "shlq $5,%rdx\n"
  "2:\n"
  "movl 40(%rsp),%ecx\n"
  "movl %ecx,(%r12,%rdx)\n"
  "movl 44(%rsp),%ecx\n"
  "movl %ecx,16(%r12,%rdx)\n"
  "movl $0,20(%r12,%rdx)\n"
  "movl %eax,56(%rsp)\n"
  "movl 48(%rsp),%eax\n"
  "leal 1(,%rax,4),%eax\n"
  "movl 52(%rsp),%ecx\n"
  "leal 0(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 2(,%rax,4),%eax\n"
  "movl 56(%rsp),%ecx\n"
  "leal 0(,%rcx,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "movl 48(%rsp),%eax\n"
  "leal 0(,%rax,4),%eax\n"
  "leal (,%r8,4),%ecx\n"
  "movl %eax,%edx\n"
  "andl $-4,%edx\n"
  "addl %eax,%edx\n"
  "movl %ecx,4(%r12,%rdx,4)\n"
  "movl %ecx,%edx\n"
  "andl $-4,%edx\n"
  "addl %ecx,%edx\n"
  "movl %eax,4(%r12,%rdx,4)\n"
  "movl %eax,%edx\n"
  "orl %ecx,%edx\n"
  "testl $3,%edx\n"
  "jnz 1f\n"
  "cmpl $2,(%r12,%rax,8)\n"
  "jbe 1f\n"
  "cmpl $2,(%r12,%rcx,8)\n"
  "jbe 1f\n"
  "cmpl 40(%rbx),%r13d\n"
  "jb 2f\n"
  "call .Lnt_grow\n"
  "2:\n"
  "movl %r13d,%edx\n"
  "shlq $5,%rdx\n"
  "shrl $2,%eax\n"
  "movl %eax,24(%r12,%rdx)\n"
  "shrl $2,%ecx\n"
  "movl %ecx,28(%r12,%rdx)\n"
  "incl %r13d\n"
  "1:\n"
  "jmp .Lnt_loop\n"
  ".Lnt_done:\n"
  "movl %r13d,16(%rbx)\n"
  "movl %r15d,20(%rbx)\n"
  "movl %r14d,24(%rbx)\n"
  "addq $104,%rsp\n"
  "popq %r15\n"
  "popq %r14\n"
  "popq %r13\n"
  "popq %r12\n"
  "popq %rbx\n"
  "popq %rbp\n"
  "ret\n"
  ".Lnt_grow:\n"
  "pushq %rax\n"
  "pushq %rcx\n"
  "pushq %rdx\n"
  "pushq %rsi\n"
  "pushq %rdi\n"
  "pushq %r8\n"
  "pushq %r9\n"
  "pushq %r10\n"
  "pushq %r11\n"
  "movl %r13d,16(%rbx)\n"
  "movl %r15d,20(%rbx)\n"
  "movl %r14d,24(%rbx)\n"
  "movq %rbx,%rdi\n"
  "call nt_c_grow\n"
  "movq (%rbx),%r12\n"
  "popq %r11\n"
  "popq %r10\n"
  "popq %r9\n"
  "popq %r8\n"
  "popq %rdi\n"
  "popq %rsi\n"
  "popq %rdx\n"
  "popq %rcx\n"
  "popq %rax\n"
  "ret\n"
  ".Lnt_jobs:\n"
  "pushq %rax\n"
  "pushq %rcx\n"
  "pushq %rdx\n"
  "pushq %rsi\n"
  "pushq %rdi\n"
  "pushq %r8\n"
  "pushq %r9\n"
  "pushq %r10\n"
  "pushq %r11\n"
  "movl %eax,%esi\n"
  "movq %rbx,%rdi\n"
  "call nt_c_jobs\n"
  "popq %r11\n"
  "popq %r10\n"
  "popq %r9\n"
  "popq %r8\n"
  "popq %rdi\n"
  "popq %rsi\n"
  "popq %rdx\n"
  "popq %rcx\n"
  "popq %rax\n"
  "ret\n"
  ".Lnt_vals:\n"
  "pushq %rax\n"
  "pushq %rcx\n"
  "pushq %rdx\n"
  "pushq %rsi\n"
  "pushq %rdi\n"
  "pushq %r8\n"
  "pushq %r9\n"
  "pushq %r10\n"
  "pushq %r11\n"
  "movl %eax,%esi\n"
  "movq %rbx,%rdi\n"
  "call nt_c_vals\n"
  "popq %r11\n"
  "popq %r10\n"
  "popq %r9\n"
  "popq %r8\n"
  "popq %rdi\n"
  "popq %rsi\n"
  "popq %rdx\n"
  "popq %rcx\n"
  "popq %rax\n"
  "ret\n"
  ".size nt_reduce_x64, .-nt_reduce_x64\n"
  ".section .rodata\n"
  ".p2align 2\n"
  ".Lnt_rules:\n"
  ".long .Lnt_done - .Lnt_rules\n"
  ".long .Lnt_done - .Lnt_rules\n"
  ".long .Lx_NT_SETENV_PAIR - .Lnt_rules\n"
  ".long .Lx_NT_PASS - .Lnt_rules\n"
  ".long .Lx_NT_APPLY_REF - .Lnt_rules\n"
  ".long .Lx_NT_AWAIT_GATE - .Lnt_rules\n"
  ".long .Lx_NT_PASS_APP - .Lnt_rules\n"
  ".long .Lx_NT_SELECT_GATE - .Lnt_rules\n"
  ".long .Lx_NT_SCRUT_PAIR - .Lnt_rules\n"
  ".long .Lx_NT_PROJECT_LEFT - .Lnt_rules\n"
  ".long .Lx_NT_PROJECT_RIGHT - .Lnt_rules\n"
  ".long .Lx_NT_SPLIT_PAIR - .Lnt_rules\n"
  ".long .Lx_NT_SPLIT_ZERO - .Lnt_rules\n"
  ".long .Lx_NT_SPLIT_ABORTED - .Lnt_rules\n"
  ".long .Lx_NT_SPLIT_STUCK - .Lnt_rules\n"
  ".long .Lx_NT_ERA_PAIR - .Lnt_rules\n"
  ".long .Lx_NT_ERA_ABORTED - .Lnt_rules\n"
  ".long .Lx_NT_ERA_LEAF - .Lnt_rules\n"
  ".long .Lx_NT_DUP_PLANNED - .Lnt_rules\n"
  ".long .Lx_NT_DUP_ABORTED - .Lnt_rules\n"
  ".long .Lx_NT_DUP_DUP - .Lnt_rules\n"
  ".long .Lx_NT_DUP_LEAF - .Lnt_rules\n"
  ".long .Lx_NT_OPEN - .Lnt_rules\n"
  ".Lnt_table:\n"
  ".byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\n"
  ".byte 0,128,128,128,128,128,128,128,128,128,128,128,128,128,128,0,128,128,128\n"
  ".byte 0,128,128,128,128,128,128,128,128,128,128,128,128,128,128,0,128,128,128\n"
  ".byte 0,128,128,128,17,17,17,17,15,16,128,128,128,128,128,0,128,128,17\n"
  ".byte 0,128,128,145,128,128,128,128,128,128,149,140,129,129,135,0,131,131,128\n"
  ".byte 0,128,128,145,128,128,128,128,128,128,149,129,129,133,129,0,129,129,128\n"
  ".byte 0,128,128,145,128,128,128,128,128,128,149,150,150,150,150,0,150,150,128\n"
  ".byte 0,128,128,145,128,128,128,128,128,128,149,129,129,132,129,0,129,129,128\n"
  ".byte 0,128,128,143,128,128,128,128,128,128,146,139,130,129,136,0,137,138,128\n"
  ".byte 0,128,128,144,128,128,128,128,128,128,147,141,131,134,131,0,131,131,128\n"
  ".byte 0,128,128,128,21,21,21,21,18,19,20,128,128,128,128,0,128,128,21\n"
  ".byte 0,128,128,128,12,1,22,1,11,13,128,128,128,128,128,0,128,128,14\n"
  ".byte 0,128,128,128,1,1,22,1,2,3,128,128,128,128,128,0,128,128,3\n"
  ".byte 0,128,128,128,1,5,22,4,1,6,128,128,128,128,128,0,128,128,6\n"
  ".byte 0,128,128,128,7,1,22,1,8,3,128,128,128,128,128,0,128,128,3\n"
  ".byte 0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0\n"
  ".byte 0,128,128,128,3,1,22,1,9,3,128,128,128,128,128,0,128,128,3\n"
  ".byte 0,128,128,128,3,1,22,1,10,3,128,128,128,128,128,0,128,128,3\n"
  ".byte 0,128,128,145,128,128,128,128,128,128,149,142,131,134,131,0,131,131,128\n"
  ".text\n"
);
// </generated>
#endif

// Which loop runs: the assembly on x86-64, unless TELOMARE_IC_LOOP=c asks
// for C's (to compare them, and so the tests run both), or =prof for C's
// measuring how parallel a run is; with TELOMARE_IC_THREADS=N, N threads
// (P8 N4, above). TELOMARE_IC_REPORT times every call's loop.
static int nt_loop_kind(void) {
  static int k = -1;
  if (k < 0) {
    const char* v = getenv("TELOMARE_IC_LOOP");
    k = v == NULL ? 0 : strcmp(v, "c") == 0 ? 1 : strcmp(v, "prof") == 0 ? 2 : 0;
  }
  return k;
}

static void nt_loop_one(Nt* x) {
  int k = nt_loop_kind();
  if (k == 2) {
    nt_reduce_prof(x);
    return;
  }
#if defined(__x86_64__)
  if (k == 0) {
    nt_reduce_x64(x);
    return;
  }
#endif
  nt_reduce(x);
}

// The GPU (P8 N5)
// ---------------
//
// With TELOMARE_IC_GPU=FILE, FILE being bend/effs/ic.comp compiled to
// SPIR-V (`glslangValidator -V bend/effs/ic.comp -o ic.spv`; =1, the one
// the flake's package installs beside the binary), a call's pairs fire on
// the GPU, through Vulkan: the shader is C's loop (nt_reduce), one
// invocation firing one pair at a time on the same words, so what it leaves
// is C's word for word and its count the one loop's (the first round: a
// GPU's many cores do nothing yet). The net, the templates, the control
// state and guided copying's stacks go to four buffers in memory both sides
// see; the host dispatches, waits, makes the buffers bigger when a rule
// could outgrow them, and dispatches again, until the shader stops where
// C's loop would. Then the words come back to Bend's blocks.
//
// Vulkan is opened at run time (TELOMARE_IC_VULKAN's path, else
// libvulkan.so.1 from the library path, else the package's beside the
// binary), so nothing here is needed to build or to run without the GPU; its
// few declarations are below, as vulkan_core.h has them. Anything missing
// (no library, no device, no shader) says why on stderr once, and the
// calls run on the CPU as without the variable.

#include <dlfcn.h>

// <vulkan>
typedef u32 VkFlags;
typedef u64 VkDeviceSize;
typedef u32 VkBool32;
typedef int VkResult;
typedef struct VkInstance_T* VkInstance;
typedef struct VkPhysicalDevice_T* VkPhysicalDevice;
typedef struct VkDevice_T* VkDevice;
typedef struct VkQueue_T* VkQueue;
typedef struct VkCommandBuffer_T* VkCommandBuffer;
typedef struct VkBuffer_T* VkBuffer;
typedef struct VkDeviceMemory_T* VkDeviceMemory;
typedef struct VkShaderModule_T* VkShaderModule;
typedef struct VkDescriptorSetLayout_T* VkDescriptorSetLayout;
typedef struct VkPipelineLayout_T* VkPipelineLayout;
typedef struct VkPipeline_T* VkPipeline;
typedef struct VkDescriptorPool_T* VkDescriptorPool;
typedef struct VkDescriptorSet_T* VkDescriptorSet;
typedef struct VkCommandPool_T* VkCommandPool;
typedef struct VkFence_T* VkFence;
typedef struct VkPipelineCache_T* VkPipelineCache;

typedef struct VkApplicationInfo {
  u32 sType; const void* pNext; const char* pApplicationName; u32 applicationVersion;
  const char* pEngineName; u32 engineVersion; u32 apiVersion;
} VkApplicationInfo;
typedef struct VkInstanceCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; const VkApplicationInfo* pApplicationInfo;
  u32 enabledLayerCount; const char* const* ppEnabledLayerNames;
  u32 enabledExtensionCount; const char* const* ppEnabledExtensionNames;
} VkInstanceCreateInfo;
typedef struct VkDeviceQueueCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 queueFamilyIndex; u32 queueCount;
  const float* pQueuePriorities;
} VkDeviceQueueCreateInfo;
typedef struct VkDeviceCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 queueCreateInfoCount;
  const VkDeviceQueueCreateInfo* pQueueCreateInfos; u32 enabledLayerCount;
  const char* const* ppEnabledLayerNames; u32 enabledExtensionCount;
  const char* const* ppEnabledExtensionNames; const void* pEnabledFeatures;
} VkDeviceCreateInfo;
typedef struct VkExtent3D {
  u32 width; u32 height; u32 depth;
} VkExtent3D;
typedef struct VkQueueFamilyProperties {
  VkFlags queueFlags; u32 queueCount; u32 timestampValidBits; VkExtent3D minImageTransferGranularity;
} VkQueueFamilyProperties;
typedef struct VkMemoryType {
  VkFlags propertyFlags; u32 heapIndex;
} VkMemoryType;
typedef struct VkMemoryHeap {
  VkDeviceSize size; VkFlags flags;
} VkMemoryHeap;
typedef struct VkPhysicalDeviceMemoryProperties {
  u32 memoryTypeCount; VkMemoryType memoryTypes[32]; u32 memoryHeapCount; VkMemoryHeap memoryHeaps[16];
} VkPhysicalDeviceMemoryProperties;
// VkPhysicalDeviceProperties' head (the rest is room)
typedef struct VkPhysicalDeviceProperties {
  u32 apiVersion; u32 driverVersion; u32 vendorID; u32 deviceID; u32 deviceType;
  char deviceName[256]; u8 rest[4096];
} VkPhysicalDeviceProperties;
typedef struct VkBufferCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; VkDeviceSize size; VkFlags usage;
  u32 sharingMode; u32 queueFamilyIndexCount; const u32* pQueueFamilyIndices;
} VkBufferCreateInfo;
typedef struct VkMemoryRequirements {
  VkDeviceSize size; VkDeviceSize alignment; u32 memoryTypeBits;
} VkMemoryRequirements;
typedef struct VkMemoryAllocateInfo {
  u32 sType; const void* pNext; VkDeviceSize allocationSize; u32 memoryTypeIndex;
} VkMemoryAllocateInfo;
typedef struct VkShaderModuleCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; size_t codeSize; const u32* pCode;
} VkShaderModuleCreateInfo;
typedef struct VkDescriptorSetLayoutBinding {
  u32 binding; u32 descriptorType; u32 descriptorCount; VkFlags stageFlags; const void* pImmutableSamplers;
} VkDescriptorSetLayoutBinding;
typedef struct VkDescriptorSetLayoutCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 bindingCount; const VkDescriptorSetLayoutBinding* pBindings;
} VkDescriptorSetLayoutCreateInfo;
typedef struct VkPipelineLayoutCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 setLayoutCount; const VkDescriptorSetLayout* pSetLayouts;
  u32 pushConstantRangeCount; const void* pPushConstantRanges;
} VkPipelineLayoutCreateInfo;
typedef struct VkPipelineShaderStageCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 stage; VkShaderModule module; const char* pName;
  const void* pSpecializationInfo;
} VkPipelineShaderStageCreateInfo;
typedef struct VkComputePipelineCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; VkPipelineShaderStageCreateInfo stage;
  VkPipelineLayout layout; VkPipeline basePipelineHandle; int32_t basePipelineIndex;
} VkComputePipelineCreateInfo;
typedef struct VkDescriptorPoolSize {
  u32 type; u32 descriptorCount;
} VkDescriptorPoolSize;
typedef struct VkDescriptorPoolCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 maxSets; u32 poolSizeCount; const VkDescriptorPoolSize* pPoolSizes;
} VkDescriptorPoolCreateInfo;
typedef struct VkDescriptorSetAllocateInfo {
  u32 sType; const void* pNext; VkDescriptorPool descriptorPool; u32 descriptorSetCount;
  const VkDescriptorSetLayout* pSetLayouts;
} VkDescriptorSetAllocateInfo;
typedef struct VkDescriptorBufferInfo {
  VkBuffer buffer; VkDeviceSize offset; VkDeviceSize range;
} VkDescriptorBufferInfo;
typedef struct VkWriteDescriptorSet {
  u32 sType; const void* pNext; VkDescriptorSet dstSet; u32 dstBinding; u32 dstArrayElement;
  u32 descriptorCount; u32 descriptorType; const void* pImageInfo; const VkDescriptorBufferInfo* pBufferInfo;
  const void* pTexelBufferView;
} VkWriteDescriptorSet;
typedef struct VkCommandPoolCreateInfo {
  u32 sType; const void* pNext; VkFlags flags; u32 queueFamilyIndex;
} VkCommandPoolCreateInfo;
typedef struct VkCommandBufferAllocateInfo {
  u32 sType; const void* pNext; VkCommandPool commandPool; u32 level; u32 commandBufferCount;
} VkCommandBufferAllocateInfo;
typedef struct VkCommandBufferBeginInfo {
  u32 sType; const void* pNext; VkFlags flags; const void* pInheritanceInfo;
} VkCommandBufferBeginInfo;
typedef struct VkFenceCreateInfo {
  u32 sType; const void* pNext; VkFlags flags;
} VkFenceCreateInfo;
typedef struct VkSubmitInfo {
  u32 sType; const void* pNext; u32 waitSemaphoreCount; const void* pWaitSemaphores;
  const VkFlags* pWaitDstStageMask; u32 commandBufferCount; const VkCommandBuffer* pCommandBuffers;
  u32 signalSemaphoreCount; const void* pSignalSemaphores;
} VkSubmitInfo;
typedef struct VkMemoryBarrier {
  u32 sType; const void* pNext; VkFlags srcAccessMask; VkFlags dstAccessMask;
} VkMemoryBarrier;

#define NG_API_1_1        0x401000u
#define NG_ST_APP         0u
#define NG_ST_INSTANCE    1u
#define NG_ST_QUEUE       2u
#define NG_ST_DEVICE      3u
#define NG_ST_SUBMIT      4u
#define NG_ST_ALLOC       5u
#define NG_ST_FENCE       8u
#define NG_ST_BUFFER      12u
#define NG_ST_SHADER      16u
#define NG_ST_STAGE       18u
#define NG_ST_COMPUTE     29u
#define NG_ST_PLAYOUT     30u
#define NG_ST_DSLAYOUT    32u
#define NG_ST_DPOOL       33u
#define NG_ST_DSALLOC     34u
#define NG_ST_DSWRITE     35u
#define NG_ST_CPOOL       39u
#define NG_ST_CBALLOC     40u
#define NG_ST_CBBEGIN     42u
#define NG_ST_BARRIER     46u
#define NG_QUEUE_COMPUTE  0x2u
#define NG_MEM_VISIBLE    0x2u
#define NG_MEM_COHERENT   0x4u
#define NG_MEM_CACHED     0x8u
#define NG_USE_STORAGE    0x20u
#define NG_DESC_STORAGE   7u
#define NG_STAGE_COMPUTE  0x20u
#define NG_BIND_COMPUTE   1u
#define NG_PIPE_COMPUTE   0x800u
#define NG_PIPE_HOST      0x4000u
#define NG_ACC_SHADER_W   0x40u
#define NG_ACC_HOST_R     0x2000u
#define NG_CB_ONCE        0x1u
#define NG_CP_RESET       0x2u
#define NG_DEV_INTEGRATED 1u
#define NG_DEV_DISCRETE   2u
// </vulkan>

typedef void (*NgFn)(void);
typedef NgFn (*PFN_ngGetProc)(VkInstance, const char*);

// One buffer, mapped for good.
typedef struct {
  VkBuffer b;
  VkDeviceMemory m;
  u32* p;
  u64 bytes;
} NgBuf;

static struct {
  int state;  // 0 not tried, 1 ready, -1 off
  VkInstance inst;
  VkPhysicalDevice pd;
  VkDevice dev;
  VkQueue q;
  u32 qf, memtype;
  VkDescriptorSetLayout dsl;
  VkPipelineLayout pl;
  VkPipeline pipe;
  VkDescriptorPool dp;
  VkDescriptorSet ds;
  VkCommandPool cp;
  VkCommandBuffer cb;
  VkFence fence;
  NgBuf buf[4];  // the agents, the templates, the control state, the work
  u32 budget;
  // the bytes the buffers hold, and the most they may: the GPU may also
  // draw the screen, and running it out of memory kills the display server
  // (2026-12-01, olimpo's RX 580)
  u64 held, limit;
  u64 calls, dispatches, rooms, fired;
  VkResult (*CreateInstance)(const VkInstanceCreateInfo*, const void*, VkInstance*);
  VkResult (*EnumeratePhysicalDevices)(VkInstance, u32*, VkPhysicalDevice*);
  void (*GetPhysicalDeviceProperties)(VkPhysicalDevice, VkPhysicalDeviceProperties*);
  void (*GetPhysicalDeviceQueueFamilyProperties)(VkPhysicalDevice, u32*, VkQueueFamilyProperties*);
  void (*GetPhysicalDeviceMemoryProperties)(VkPhysicalDevice, VkPhysicalDeviceMemoryProperties*);
  VkResult (*CreateDevice)(VkPhysicalDevice, const VkDeviceCreateInfo*, const void*, VkDevice*);
  void (*GetDeviceQueue)(VkDevice, u32, u32, VkQueue*);
  VkResult (*CreateBuffer)(VkDevice, const VkBufferCreateInfo*, const void*, VkBuffer*);
  void (*DestroyBuffer)(VkDevice, VkBuffer, const void*);
  void (*GetBufferMemoryRequirements)(VkDevice, VkBuffer, VkMemoryRequirements*);
  VkResult (*AllocateMemory)(VkDevice, const VkMemoryAllocateInfo*, const void*, VkDeviceMemory*);
  void (*FreeMemory)(VkDevice, VkDeviceMemory, const void*);
  VkResult (*BindBufferMemory)(VkDevice, VkBuffer, VkDeviceMemory, VkDeviceSize);
  VkResult (*MapMemory)(VkDevice, VkDeviceMemory, VkDeviceSize, VkDeviceSize, VkFlags, void**);
  VkResult (*CreateShaderModule)(VkDevice, const VkShaderModuleCreateInfo*, const void*, VkShaderModule*);
  VkResult (*CreateDescriptorSetLayout)(VkDevice, const VkDescriptorSetLayoutCreateInfo*, const void*, VkDescriptorSetLayout*);
  VkResult (*CreatePipelineLayout)(VkDevice, const VkPipelineLayoutCreateInfo*, const void*, VkPipelineLayout*);
  VkResult (*CreateComputePipelines)(VkDevice, VkPipelineCache, u32, const VkComputePipelineCreateInfo*, const void*, VkPipeline*);
  VkResult (*CreateDescriptorPool)(VkDevice, const VkDescriptorPoolCreateInfo*, const void*, VkDescriptorPool*);
  VkResult (*AllocateDescriptorSets)(VkDevice, const VkDescriptorSetAllocateInfo*, VkDescriptorSet*);
  void (*UpdateDescriptorSets)(VkDevice, u32, const VkWriteDescriptorSet*, u32, const void*);
  VkResult (*CreateCommandPool)(VkDevice, const VkCommandPoolCreateInfo*, const void*, VkCommandPool*);
  VkResult (*AllocateCommandBuffers)(VkDevice, const VkCommandBufferAllocateInfo*, VkCommandBuffer*);
  VkResult (*BeginCommandBuffer)(VkCommandBuffer, const VkCommandBufferBeginInfo*);
  VkResult (*EndCommandBuffer)(VkCommandBuffer);
  VkResult (*ResetCommandBuffer)(VkCommandBuffer, VkFlags);
  void (*CmdBindPipeline)(VkCommandBuffer, u32, VkPipeline);
  void (*CmdBindDescriptorSets)(VkCommandBuffer, u32, VkPipelineLayout, u32, u32, const VkDescriptorSet*, u32, const u32*);
  void (*CmdDispatch)(VkCommandBuffer, u32, u32, u32);
  void (*CmdPipelineBarrier)(VkCommandBuffer, VkFlags, VkFlags, VkFlags, u32, const VkMemoryBarrier*, u32, const void*, u32, const void*);
  VkResult (*CreateFence)(VkDevice, const VkFenceCreateInfo*, const void*, VkFence*);
  VkResult (*ResetFences)(VkDevice, u32, const VkFence*);
  VkResult (*WaitForFences)(VkDevice, u32, const VkFence*, VkBool32, u64);
  VkResult (*QueueSubmit)(VkQueue, u32, const VkSubmitInfo*, VkFence);
} ng;

static bool ng_off(const char* why) {
  fprintf(stderr, "telomare: TELOMARE_IC_GPU: %s; the CPU runs the net\n", why);
  ng.state = -1;
  return false;
}

// A host-visible, coherent buffer of at least `bytes`, mapped.
static bool ng_buf(NgBuf* nb, u64 bytes) {
  if (bytes > ng.limit || ng.held > ng.limit - bytes) {
    return false;
  }
  VkBufferCreateInfo bi = {NG_ST_BUFFER, NULL, 0, bytes, NG_USE_STORAGE, 0, 0, NULL};
  if (ng.CreateBuffer(ng.dev, &bi, NULL, &nb->b) != 0) {
    return false;
  }
  VkMemoryRequirements mr;
  ng.GetBufferMemoryRequirements(ng.dev, nb->b, &mr);
  if (!(mr.memoryTypeBits & (1u << ng.memtype))) {
    return false;
  }
  VkMemoryAllocateInfo ai = {NG_ST_ALLOC, NULL, mr.size, ng.memtype};
  if (ng.AllocateMemory(ng.dev, &ai, NULL, &nb->m) != 0) {
    return false;
  }
  if (ng.BindBufferMemory(ng.dev, nb->b, nb->m, 0) != 0) {
    return false;
  }
  void* p;
  if (ng.MapMemory(ng.dev, nb->m, 0, ~0ull, 0, &p) != 0) {
    return false;
  }
  nb->p = (u32*)p;
  nb->bytes = bytes;
  ng.held += bytes;
  return true;
}

static void ng_unbuf(NgBuf* nb) {
  if (nb->b != NULL) {
    ng.DestroyBuffer(ng.dev, nb->b, NULL);
    ng.FreeMemory(ng.dev, nb->m, NULL);  // unmaps it
    ng.held -= nb->bytes;
  }
  nb->b = NULL;
  nb->m = NULL;
  nb->p = NULL;
  nb->bytes = 0;
}

// The descriptor set over the four buffers, after any of them changed.
static void ng_bind(void) {
  VkDescriptorBufferInfo bi[4];
  VkWriteDescriptorSet w[4];
  for (u32 i = 0; i < 4; i += 1) {
    bi[i] = (VkDescriptorBufferInfo){ng.buf[i].b, 0, ~0ull};
    w[i] = (VkWriteDescriptorSet){NG_ST_DSWRITE, NULL, ng.ds, i, 0, 1, NG_DESC_STORAGE, NULL, &bi[i], NULL};
  }
  ng.UpdateDescriptorSets(ng.dev, 4, w, 0, NULL);
}

// Buffer i with room for `bytes`, keeping its first `keep` bytes and
// zeroing the rest; false if the GPU has no such buffer.
static bool ng_room(u32 i, u64 bytes, u64 keep) {
  NgBuf* nb = &ng.buf[i];
  if (nb->bytes >= bytes) {
    return true;
  }
  u64 want = nb->bytes ? nb->bytes : 4096;
  while (want < bytes) {
    want *= 2;
  }
  if (want > 0xFFFFFFFFull) {
    return false;
  }
  NgBuf nw = {0};
  if (!ng_buf(&nw, want)) {
    return false;
  }
  if (keep > 0) {
    memcpy(nw.p, nb->p, keep);
  }
  memset((u8*)nw.p + keep, 0, want - keep);
  ng_unbuf(nb);
  *nb = nw;
  ng_bind();
  return true;
}

#define NG_LOAD(f) (*(NgFn*)&ng.f = gp(ng.inst, "vk" #f))

// A file beside the binary's directory (the flake's package installs the
// shader as share/telomare/ic.spv and the Vulkan loader as
// lib/libvulkan.so.1 beside bin/), into buf.
static const char* ng_beside(char* buf, size_t n, const char* rel) {
  ssize_t k = readlink("/proc/self/exe", buf, n - 1);
  if (k <= 0) {
    return NULL;
  }
  buf[k] = 0;
  char* slash = strrchr(buf, '/');
  if (slash == NULL || (size_t)(slash - buf) + strlen(rel) + 2 > n) {
    return NULL;
  }
  strcpy(slash + 1, rel);
  return buf;
}

static bool ng_open(void) {
  static char spvb[4096], libb[4096];
  const char* spv = getenv("TELOMARE_IC_GPU");
  if (spv != NULL && strcmp(spv, "1") == 0) {
    spv = ng_beside(spvb, sizeof spvb, "../share/telomare/ic.spv");
  }
  const char* lib = getenv("TELOMARE_IC_VULKAN");
  void* h = dlopen(lib ? lib : "libvulkan.so.1", RTLD_NOW | RTLD_LOCAL);
  if (h == NULL && lib == NULL && ng_beside(libb, sizeof libb, "../lib/libvulkan.so.1") != NULL) {
    h = dlopen(libb, RTLD_NOW | RTLD_LOCAL);
  }
  if (h == NULL) {
    return ng_off("no Vulkan library (libvulkan.so.1; TELOMARE_IC_VULKAN names one)");
  }
  PFN_ngGetProc gp = (PFN_ngGetProc)dlsym(h, "vkGetInstanceProcAddr");
  if (gp == NULL) {
    return ng_off("no vkGetInstanceProcAddr");
  }
  ng.inst = NULL;
  NG_LOAD(CreateInstance);
  VkApplicationInfo app = {NG_ST_APP, NULL, "telomare", 1, "telomare", 1, NG_API_1_1};
  VkInstanceCreateInfo ii = {NG_ST_INSTANCE, NULL, 0, &app, 0, NULL, 0, NULL};
  if (ng.CreateInstance == NULL || ng.CreateInstance(&ii, NULL, &ng.inst) != 0) {
    return ng_off("no Vulkan instance");
  }
  NG_LOAD(EnumeratePhysicalDevices); NG_LOAD(GetPhysicalDeviceProperties);
  NG_LOAD(GetPhysicalDeviceQueueFamilyProperties); NG_LOAD(GetPhysicalDeviceMemoryProperties);
  NG_LOAD(CreateDevice); NG_LOAD(GetDeviceQueue); NG_LOAD(CreateBuffer); NG_LOAD(DestroyBuffer);
  NG_LOAD(GetBufferMemoryRequirements); NG_LOAD(AllocateMemory); NG_LOAD(FreeMemory);
  NG_LOAD(BindBufferMemory); NG_LOAD(MapMemory); NG_LOAD(CreateShaderModule);
  NG_LOAD(CreateDescriptorSetLayout); NG_LOAD(CreatePipelineLayout); NG_LOAD(CreateComputePipelines);
  NG_LOAD(CreateDescriptorPool); NG_LOAD(AllocateDescriptorSets); NG_LOAD(UpdateDescriptorSets);
  NG_LOAD(CreateCommandPool); NG_LOAD(AllocateCommandBuffers); NG_LOAD(BeginCommandBuffer);
  NG_LOAD(EndCommandBuffer); NG_LOAD(ResetCommandBuffer); NG_LOAD(CmdBindPipeline);
  NG_LOAD(CmdBindDescriptorSets); NG_LOAD(CmdDispatch); NG_LOAD(CmdPipelineBarrier);
  NG_LOAD(CreateFence); NG_LOAD(ResetFences); NG_LOAD(WaitForFences); NG_LOAD(QueueSubmit);
  // A discrete GPU first, then an integrated one, with a compute queue and
  // memory both sides see (cached for the host's reads when it has some).
  VkPhysicalDevice pds[16];
  u32 n = 16;
  ng.EnumeratePhysicalDevices(ng.inst, &n, pds);
  int best = -1, rank = 0;
  u32 bqf = 0;
  static VkPhysicalDeviceProperties pp;
  for (u32 d = 0; d < n; d += 1) {
    ng.GetPhysicalDeviceProperties(pds[d], &pp);
    int r = pp.deviceType == NG_DEV_DISCRETE ? 2 : pp.deviceType == NG_DEV_INTEGRATED ? 1 : 0;
    VkQueueFamilyProperties qs[16];
    u32 nq = 16;
    ng.GetPhysicalDeviceQueueFamilyProperties(pds[d], &nq, qs);
    for (u32 f = 0; f < nq; f += 1) {
      if ((qs[f].queueFlags & NG_QUEUE_COMPUTE) && r > rank) {
        best = (int)d;
        rank = r;
        bqf = f;
        break;
      }
    }
  }
  if (best < 0) {
    return ng_off("no GPU with a compute queue");
  }
  ng.pd = pds[best];
  ng.qf = bqf;
  ng.GetPhysicalDeviceProperties(ng.pd, &pp);
  VkPhysicalDeviceMemoryProperties mp;
  ng.GetPhysicalDeviceMemoryProperties(ng.pd, &mp);
  int mt = -1;
  for (u32 want = 0; want < 2 && mt < 0; want += 1) {
    u32 need = NG_MEM_VISIBLE | NG_MEM_COHERENT | (want == 0 ? NG_MEM_CACHED : 0);
    for (u32 t = 0; t < mp.memoryTypeCount; t += 1) {
      if ((mp.memoryTypes[t].propertyFlags & need) == need) {
        mt = (int)t;
        break;
      }
    }
  }
  if (mt < 0) {
    return ng_off("no memory both sides see");
  }
  ng.memtype = (u32)mt;
  float prio = 1.0f;
  VkDeviceQueueCreateInfo qi = {NG_ST_QUEUE, NULL, 0, ng.qf, 1, &prio};
  VkDeviceCreateInfo di = {NG_ST_DEVICE, NULL, 0, 1, &qi, 0, NULL, 0, NULL, NULL};
  if (ng.CreateDevice(ng.pd, &di, NULL, &ng.dev) != 0) {
    return ng_off("no Vulkan device");
  }
  ng.GetDeviceQueue(ng.dev, ng.qf, 0, &ng.q);
  // The shader.
  FILE* f = spv ? fopen(spv, "rb") : NULL;
  if (f == NULL) {
    return ng_off("cannot read the shader");
  }
  fseek(f, 0, SEEK_END);
  long len = ftell(f);
  fseek(f, 0, SEEK_SET);
  u32* code = malloc(len > 0 ? (size_t)len : 4);
  bool ok = len > 0 && len % 4 == 0 && fread(code, 1, (size_t)len, f) == (size_t)len;
  fclose(f);
  if (!ok) {
    free(code);
    return ng_off("cannot read the shader");
  }
  VkShaderModule sm;
  VkShaderModuleCreateInfo si = {NG_ST_SHADER, NULL, 0, (size_t)len, code};
  VkResult sr = ng.CreateShaderModule(ng.dev, &si, NULL, &sm);
  free(code);
  if (sr != 0) {
    return ng_off("the shader is not SPIR-V the device takes");
  }
  VkDescriptorSetLayoutBinding lb[4];
  for (u32 i = 0; i < 4; i += 1) {
    lb[i] = (VkDescriptorSetLayoutBinding){i, NG_DESC_STORAGE, 1, NG_STAGE_COMPUTE, NULL};
  }
  VkDescriptorSetLayoutCreateInfo li = {NG_ST_DSLAYOUT, NULL, 0, 4, lb};
  VkPipelineLayoutCreateInfo pli = {NG_ST_PLAYOUT, NULL, 0, 1, &ng.dsl, 0, NULL};
  if (ng.CreateDescriptorSetLayout(ng.dev, &li, NULL, &ng.dsl) != 0
      || ng.CreatePipelineLayout(ng.dev, &pli, NULL, &ng.pl) != 0) {
    return ng_off("no pipeline layout");
  }
  VkComputePipelineCreateInfo ci = {NG_ST_COMPUTE, NULL, 0,
    {NG_ST_STAGE, NULL, 0, NG_STAGE_COMPUTE, sm, "main", NULL}, ng.pl, NULL, -1};
  if (ng.CreateComputePipelines(ng.dev, NULL, 1, &ci, NULL, &ng.pipe) != 0) {
    return ng_off("no compute pipeline");
  }
  VkDescriptorPoolSize ps = {NG_DESC_STORAGE, 4};
  VkDescriptorPoolCreateInfo dpi = {NG_ST_DPOOL, NULL, 0, 1, 1, &ps};
  VkDescriptorSetAllocateInfo dai = {NG_ST_DSALLOC, NULL, NULL, 1, &ng.dsl};
  if (ng.CreateDescriptorPool(ng.dev, &dpi, NULL, &ng.dp) != 0) {
    return ng_off("no descriptor pool");
  }
  dai.descriptorPool = ng.dp;
  if (ng.AllocateDescriptorSets(ng.dev, &dai, &ng.ds) != 0) {
    return ng_off("no descriptor set");
  }
  VkCommandPoolCreateInfo cpi = {NG_ST_CPOOL, NULL, NG_CP_RESET, ng.qf};
  VkCommandBufferAllocateInfo cai = {NG_ST_CBALLOC, NULL, NULL, 0, 1};
  VkFenceCreateInfo fi = {NG_ST_FENCE, NULL, 0};
  if (ng.CreateCommandPool(ng.dev, &cpi, NULL, &ng.cp) != 0) {
    return ng_off("no command pool");
  }
  cai.commandPool = ng.cp;
  if (ng.AllocateCommandBuffers(ng.dev, &cai, &ng.cb) != 0 || ng.CreateFence(ng.dev, &fi, NULL, &ng.fence) != 0) {
    return ng_off("no command buffer");
  }
  // TELOMARE_IC_GPU_MEMORY: the MiB the buffers may hold, 1024 unless set
  const char* lm = getenv("TELOMARE_IC_GPU_MEMORY");
  ng.limit = (lm ? (u64)strtoull(lm, NULL, 10) : 1024) << 20;
  if (!ng_buf(&ng.buf[0], 4096) || !ng_buf(&ng.buf[1], 4096) || !ng_buf(&ng.buf[2], 4096)
      || !ng_buf(&ng.buf[3], 4096)) {
    return ng_off("no buffers");
  }
  ng_bind();
  const char* b = getenv("TELOMARE_IC_GPU_BUDGET");
  ng.budget = b ? (u32)strtoul(b, NULL, 10) : 1u << 18;
  ng.budget = ng.budget ? ng.budget : 1;
  if (nt_report()) {
    fprintf(stderr, "ic gpu: %s, memory type %u\n", pp.deviceName, ng.memtype);
  }
  ng.state = 1;
  return true;
}

static bool ng_ready(void) {
  if (ng.state == 0) {
    ng_open();
  }
  return ng.state == 1;
}

// The control state's words (ic.comp's Ctl).
enum { NG_SP, NG_BUMP, NG_FREE, NG_LABEL, NG_FUEL, NG_ERR, NG_CAP, NG_WHY, NG_ROOM, NG_WROOM,
       NG_BUDGET, NG_STOP, NG_FIRED, NG_WANT, NG_WWANT };
enum { NG_DONE, NG_ROOMS = 2, NG_MORE };

// One dispatch of the shader, waited for.
static void ng_dispatch(void) {
  VkCommandBufferBeginInfo bi = {NG_ST_CBBEGIN, NULL, NG_CB_ONCE, NULL};
  VkMemoryBarrier mb = {NG_ST_BARRIER, NULL, NG_ACC_SHADER_W, NG_ACC_HOST_R};
  ng.ResetCommandBuffer(ng.cb, 0);
  ng.BeginCommandBuffer(ng.cb, &bi);
  ng.CmdBindPipeline(ng.cb, NG_BIND_COMPUTE, ng.pipe);
  ng.CmdBindDescriptorSets(ng.cb, NG_BIND_COMPUTE, ng.pl, 0, 1, &ng.ds, 0, NULL);
  ng.CmdDispatch(ng.cb, 1, 1, 1);
  ng.CmdPipelineBarrier(ng.cb, NG_PIPE_COMPUTE, NG_PIPE_HOST, 0, 1, &mb, 0, NULL, 0, NULL);
  ng.EndCommandBuffer(ng.cb);
  VkSubmitInfo si = {NG_ST_SUBMIT, NULL, 0, NULL, NULL, 1, &ng.cb, 0, NULL};
  ng.ResetFences(ng.dev, 1, &ng.fence);
  ng.QueueSubmit(ng.q, 1, &si, ng.fence);
  ng.WaitForFences(ng.dev, 1, &ng.fence, 1, ~0ull);
  ng.dispatches += 1;
}

// The words back to Bend's blocks, grown as C's would have.
static void ng_back(Nt* x, u32* c) {
  while (x->cap < c[NG_CAP]) {
    nt_grow(x);
  }
  memcpy(x->m, ng.buf[0].p, (u64)x->cap * 32);
  memcpy(x->t, ng.buf[1].p, (u64)x->tw * 4);
  x->sp = c[NG_SP]; x->bump = c[NG_BUMP]; x->free = c[NG_FREE]; x->label = c[NG_LABEL];
  x->fuel = c[NG_FUEL]; x->err = c[NG_ERR]; x->why = c[NG_WHY];
}

// A call on the GPU; false if there is none (the CPU runs it, or goes on
// from where the GPU stopped).
static bool ng_reduce(Nt* x) {
  if (!ng_ready()) {
    return false;
  }
  ng.calls += 1;
  u64 net = (u64)x->cap * 32;
  if (!ng_room(0, net * 4, 0) || !ng_room(1, (u64)x->tw * 4, 0) || !ng_room(2, 64, 0)) {
    return ng_off("the net does not fit a buffer");
  }
  memcpy(ng.buf[0].p, x->m, net);
  memset((u8*)ng.buf[0].p + net, 0, ng.buf[0].bytes - net);
  memcpy(ng.buf[1].p, x->t, (u64)x->tw * 4);
  u32* c = ng.buf[2].p;
  c[NG_SP] = x->sp; c[NG_BUMP] = x->bump; c[NG_FREE] = x->free; c[NG_LABEL] = x->label;
  c[NG_FUEL] = x->fuel; c[NG_ERR] = x->err; c[NG_CAP] = x->cap; c[NG_WHY] = x->why;
  for (;;) {
    c[NG_ROOM] = (u32)(ng.buf[0].bytes / 32);
    c[NG_WROOM] = (u32)(ng.buf[3].bytes / 4);
    c[NG_BUDGET] = ng.budget;
    ng_dispatch();
    ng.fired += c[NG_FIRED];
    u32 stop = c[NG_STOP];
    if (stop == NG_MORE) {
      continue;
    }
    if (stop == NG_ROOMS) {
      // the agents kept, the work's stacks not (a walk starts them empty)
      ng.rooms += 1;
      if (c[NG_WANT] == 0xFFFFFFFFu || !ng_room(0, (u64)c[NG_WANT] * 32, ng.buf[0].bytes)
          || !ng_room(3, (u64)c[NG_WWANT] * 4, 0)) {
        // C's own stop for room: the words so far go back, and the CPU goes
        // on from them as C goes on after growing (a walk starts its stacks
        // empty), so the run ends the same
        ng_back(x, c);
        return ng_off("the net outgrew the GPU's memory (TELOMARE_IC_GPU_MEMORY)");
      }
      continue;
    }
    break;
  }
  ng_back(x, c);
  return true;
}

static void ng_report(void) {
  if (ng.state == 1 && nt_report()) {
    fprintf(stderr, "ic gpu: %llu calls, %llu dispatches, %llu pairs fired, %llu bigger buffers\n",
            (unsigned long long)ng.calls, (unsigned long long)ng.dispatches, (unsigned long long)ng.fired,
            (unsigned long long)ng.rooms);
  }
}

// Unset, empty or "0" leaves the GPU off, as no TELOMARE_IC_GPU at all.
static bool ng_wanted(void) {
  const char* s = getenv("TELOMARE_IC_GPU");
  return s != NULL && s[0] != '\0' && strcmp(s, "0") != 0 && ng.state >= 0;
}

// --meter keeps a run on the one loop (nt.one_loop, Native.bend: the user's
// decision, 2026-12-01), so the count it prints is IC.bend's.
static int nt_one;

Term nt_one_loop_run(Env e, Term* f, IoWork* w) {
  nt_one = 1;
  return term_pak(CID(Unit), 0);
}

static void __attribute__((constructor)) nt_one_loop_use(void) {
  io_eff(CID(nt.one_loop), nt_one_loop_run);
}

static void nt_loop(Nt* x) {
  // the GPU's loop is the one loop's, so --meter keeps it
  if (ng_wanted()) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    if (ng_reduce(x)) {
      if (nt_report()) {
        clock_gettime(CLOCK_MONOTONIC, &t1);
        fprintf(stderr, "ic gpu: %.2f ms\n", (t1.tv_sec - t0.tv_sec) * 1e3 + (t1.tv_nsec - t0.tv_nsec) / 1e6);
        ng_report();
      }
      return;
    }
  }
  u32 n = nt_one ? 0 : ntp_threads();
  if (n > 0) {
    ntp_reduce(x, n);
    // what is left runs on one loop only when the fuel ran short
    if (x->err != 0 || x->sp == 0 || !atomic_load(&ntp_sh.dry)) {
      return;
    }
  }
  if (!nt_report()) {
    nt_loop_one(x);
    return;
  }
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  nt_loop_one(x);
  clock_gettime(CLOCK_MONOTONIC, &t1);
  const char* names[3] = {"asm", "c", "prof"};
  fprintf(stderr, "ic %s: %.2f ms\n", names[nt_loop_kind()],
          (t1.tv_sec - t0.tv_sec) * 1e3 + (t1.tv_nsec - t0.tv_nsec) / 1e6);
}

Term nt_reduce_run(Env e, Term* f, IoWork* w) {
  Nt x = {0};
  x.e  = e;
  x.mt = f[0];
  if (!blk_shr(f[0]) && !blk_shr(f[1])) {
    x.m     = (u32*)blk_ptr(e.mem, blk_loc(e.mem, f[0]), 0);
    x.t     = (u32*)blk_ptr(e.mem, blk_loc(e.mem, f[1]), 0);
    x.sp    = (u32)f[2];
    x.bump  = (u32)f[3];
    x.free  = (u32)f[4];
    x.label = (u32)f[5];
    x.fuel  = (u32)f[6];
    x.err   = (u32)f[7];
    x.cap   = (u32)f[8];
    x.tw    = 1u << blk_cls(f[1]);
    nt_loop(&x);
    free(x.js);
    free(x.vs);
  } else {
    // a shared block (BLK_SHR) is not ours to write: Bend fires them all
    x.sp = (u32)f[2]; x.bump = (u32)f[3]; x.free = (u32)f[4]; x.label = (u32)f[5];
    x.fuel = (u32)f[6]; x.err = (u32)f[7]; x.cap = (u32)f[8];
  }
  return io_tup(e, x.mt, io_tup(e, f[1], io_tup(e, (Term)x.sp, io_tup(e, (Term)x.bump,
         io_tup(e, (Term)x.free, io_tup(e, (Term)x.label, io_tup(e, (Term)x.fuel,
         io_tup(e, (Term)x.err, io_tup(e, (Term)x.cap, (Term)x.why)))))))));
}

static void __attribute__((constructor)) nt_reduce_use(void) {
  io_eff(CID(nt.reduce), nt_reduce_run);
}
