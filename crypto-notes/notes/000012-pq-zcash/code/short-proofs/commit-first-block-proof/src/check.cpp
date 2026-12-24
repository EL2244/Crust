// check.cpp: lone native check of a wire form; interprets the program file of the verifier. check program pin c wires..
// | d wires records (admission) | r proofs 0 (records, wires accepted) | W proofs 0 wires | g proofs i (record flips) |
// w proofs i out | t proofs reps | f proofs i [first step]
extern "C" {
#include "field.h"
}
#include "field8.h"
#include "program.h"
#include "codec.h"
#include <algorithm>
#include "oracle_calls.h"
#include <x86intrin.h>
#include <sys/mman.h>
#define abort() (printf("bad program %d\n", __COUNTER__), exit(3))
using std::vector;
typedef uint32_t u32;
typedef uint16_t u16;
#ifdef S32
typedef u32 S;
#else
typedef u16 S;
#endif
// G: the verifier program read from the circuit files. LN: 64-bit lanes, 50 per oracle call (even in, odd out),
// then 50 for every twelve hints. W: wire values in K, by slot: constants (slot 0 is zero), a dump slot, then
// reused wire slots. RC_: the record, statement and proof bytes. MP: for each map, affine matrices on its
// nonzero input bytes. H1[s]: phase-1 ops of stage s in run order. R2[s]: phase-2 runs of stage s, four words
// each: class with assert flag at bit 12, count, nx, np. VW: lane, map and word indices that the runs read.
// ix: slot of each wire. OP: operand and output slots of all runs. nw_: number of slots.
// e: values handed to the decoder. tm_, t0: time per part.
static Prog G;
static u64 *LN;
static F *W;
static u8 *RC_;
struct Mp {
  V m[32];
  int na;
  u8 by[16];
};
static Mp *MP;
static vector<HOp> H1[NPH + 1];
static vector<u32> R2[NPH + 1], VW, ix;
static vector<S> OP;
static long nw_;
static F e[8192];
static u64 tm_[8], t0;
#define LA(i)                                                                                                          \
  {                                                                                                                    \
    u64 q_ = nanos();                                                                                                  \
    tm_[i] += q_ - t0;                                                                                                 \
    t0 = q_;                                                                                                           \
  }
// Classes of phase-2 runs: lane views, hints, inverse hints, public words, sums with up to 11 products,
// sums with more products, and XOR-only sums.
enum { WIN = 2048, cV, cH, cI, cP, cS, cL, cX };
// b3: BLAKE3 hash of a buffer. rm_: set while rck runs the program on a given record instead of a wire.
extern "C" void b3(void *, size_t, const void *, size_t);
static int rm_;
// Loads program file p and its decoder table p.dec, checks the pin, and compiles the program.
// Phase-1 ops are scheduled by depth; needed phase-2 wires are grouped into runs with operand lists and slots.
static void load(const char *p, const char *pin) {
  void *b[2];
  long n[2];
  // Read both files and compare the hash of their hashes with the pin; on a mismatch print it and exit.
  {
    u8 d[96];
    char s[300];
    for (int i = 0; i < 2; i++) {
      snprintf(s, 300, i ? "%s.dec" : "%s", p);
      FILE *f = fopen(s, "rb");
      if (!f) abort();
      fseek(f, 0, 2);
      b[i] = malloc(n[i] = ftell(f));
      rewind(f);
      if (!fread(b[i], n[i], 1, f)) abort();
      b3(d + 32 * i, 32, b[i], n[i]);
      fclose(f);
    }
    b3(d + 64, 32, d, 64);
    for (int i = 0; i < 32; i++) sprintf(s + 2 * i, "%02x", d[64 + i]);
    if (!pin || strcmp(s, pin)) printf("pin %s\n", s), exit(4);
  } // pin = B3(B3(program) | B3(.dec))
  G.file(fmemopen(b[0], n[0], "rb"), 0);
  dc_init(fmemopen(b[1], n[1], "rb"));
  free(b[0]);
  free(b[1]);
  fq_init();
  // Allocate the lanes and a zeroed record buffer.
  u32 NL = 50 * (G.ncall + (G.nhint + 11) / 12), N = G.w.size(), *d = DC.d;
  LN = (u64 *)aligned_alloc(64, 8 * NL + 64);
  memset(LN, 0, 8 * NL + 64);
  RC_ = (u8 *)calloc(G.rec + 64, 1);
  // z checks a lane index, and sends NOL to the spare lane NL.
  auto z = [&](u32 l) {
    if (l != NOL && l >= NL) abort();
    return l == NOL ? NL : l;
  };
  // Schedule phase 1 per stage: each op gets the depth of the lanes it touches, and a call adds a level.
  // A stable sort by depth, then plain ops, calls and nonce calls, lets up to eight calls run together.
  {
    vector<u32> lv(NL + 1), nn(G.h.size());
    for (u32 i = 0; i < d[7]; i += 4) nn[DC.NN[i]] = i + 1;
    for (int s = 0; s <= NPH; s++) {
      vector<std::pair<u32, HOp>> q;
      std::fill(lv.begin(), lv.end(), 0);
      for (u32 h = s ? DC.PH[s - 1][0] : 0; h < (s < NPH ? DC.PH[s][0] : G.h.size()); h++) {
        HOp o = G.h[h];
        u32 t[64], n = 0, L = 0;
        if (o.t == 2) {
          if (o.d >= G.ncall) abort();
          for (int i = 0; i < 50; i++) t[n++] = 50 * o.d + i;
          o.a = nn[h];
        } else {
          if (o.t == 0 ? o.a + 8 > G.rec + 64 : o.t == 4 && o.b + 8 > G.rec + 64) abort();
          if (o.t) t[n++] = o.a = z(o.a);
          if (o.t < 2) t[n++] = o.b = z(o.b);
          if (o.t != 4) t[n++] = z(o.d);
          if (o.t == 3)
            for (int i = 0; i < 8; i += 2) t[n++] = z(o.d + i), t[n++] = z(o.b + i);
        }
        lv[NL] = 0;
        for (u32 i = 0; i < n; i++) L = std::max(L, lv[t[i]]);
        for (u32 i = 0; i < n; i++) lv[t[i]] = L + (o.t == 2);
        q.push_back({4 * L + (o.t == 2 ? o.a ? 2 : 1 : 0), o});
      }
      std::stable_sort(q.begin(), q.end(), [](auto &a, auto &b) { return a.first < b.first; });
      for (u32 i = 0; i < q.size(); i++) {
        HOp o = q[i].second;
        if (o.t == 2)
          for (o.b = 1; o.b < 8 && i + o.b < q.size() && q[i + o.b].first == q[i].first;) o.b++;
        H1[s].push_back(o);
      }
    }
  } // calls of one depth run side by side
  // For each map, build GF(2) affine matrices for each input byte whose eight images are not all zero.
  int nm = G.mp.size() / 128;
  MP = (Mp *)aligned_alloc(64, sizeof(Mp) * nm);
  V px, idr = _mm512_set1_epi64(0x0102040810204080);
  {
    u8 b[64];
    for (int i = 0; i < 64; i++) b[i] = 16 * (7 - i % 8) + i / 8;
    px = VL(b);
  }
  for (int m = 0; m < nm; m++) {
    MP[m].na = 0;
    for (int y = 0; y < 16; y++) {
      V a = VL(&G.mp[128 * m + 8 * y]), b = VL(&G.mp[128 * m + 8 * y + 4]);
      if (_mm512_test_epi64_mask(a | b, a | b)) {
        int k = MP[m].na++;
        MP[m].by[k] = y;
        MP[m].m[2 * k] = AF(idr, _mm512_permutex2var_epi8(a, px, b));
        MP[m].m[2 * k + 1] = AF(idr, _mm512_permutex2var_epi8(a, _mm512_add_epi8(px, _mm512_set1_epi8(8)), b));
      }
    }
  }
  // Mark needed wires: asserted ones (the verifier's constraints), those exported to the decoder, and backwards
  // all they read. Check that operands come earlier and record which hint writes each lane (hw).
  vector<u8> nd(N), az(N);
  vector<u32> hw(NL + 1, NOL), key(N), o;
  for (u32 a : G.az) nd[a] = az[a] = 1;
  for (u32 e : DC.EX)
    if (e != NOL) nd.at(e) = 1;
  // us calls f on each wire that wire i reads; dp also adds, for a view, the hints that wrote its lanes.
  auto us = [&](u32 i, auto f) {
    Wire &w = G.w[i];
    if (w.t == 3) f(w.src);
    if (w.t == 1) {
      for (u32 j = 0; j < w.nx; j++) f(G.X[w.x0 + j]);
      for (u32 j = 0; j < w.nl; j++) f(G.L[w.l0 + j].w);
      for (u32 j = 0; j < w.np; j++) f(G.P[w.p0 + j].u), f(G.P[w.p0 + j].v);
    }
  };
  auto dp = [&](u32 i, auto f) {
    us(i, f);
    if (!G.w[i].t)
      for (u32 l : G.w[i].ln)
        if (hw[z(l)] != NOL) f(hw[l]);
  };
  for (u32 i = N; i--;) {
    Wire &w = G.w[i];
    if (w.t == 3) {
      if (w.op > 1 || w.k || w.map || hw[z(w.ln[0])] != NOL || w.ln[2] != w.ln[0] + 2) abort();
      nd[i] = 1;
      hw[w.ln[0]] = hw[z(w.ln[2])] = i;
    }
    if (w.map >= nm || w.t == 2 && w.k >= G.npub) abort();
    if (nd[i])
      us(i, [&](u32 x) {
        if (x >= i) abort();
        nd[x] = 1;
      });
  }
  // Key of a needed wire: its stage times 256, plus at least the keys of its inputs rounded up to even.
  // Inverse hints get an odd key.
  for (u32 i = 0; i < N; i++)
    if (nd[i]) {
      u32 k = 0;
      for (auto &p : DC.PH) k += (i >= p[1]) << 8;
      dp(i, [&](u32 x) {
        if (x >= i) abort();
        k = std::max(k, key[x] + 1 & ~1);
      });
      key[i] = k + (G.w[i].t == 3 && G.w[i].op);
      o.push_back(i);
    }
  std::stable_sort(o.begin(), o.end(),
                   [&](u32 a, u32 b) { return key[a] < key[b]; }); // inverses of one stage share one inversion
  // Within each key group (windows of WIN wires, except inverse groups), give each wire a level in the group and
  // a class, and sort by level, class, assert flag, np and nx, so that equal entries form runs.
  vector<u64> cl(N);
  vector<u32> wn(N, NOL), lv(N);
  for (u32 a = 0, b; a < o.size(); a = b) {
    for (b = a; b < o.size() && key[o[b]] == key[o[a]] && (b - a < WIN || key[o[a]] & 1); b++) {
      u32 i = o[b], L = 0;
      Wire &w = G.w[i];
      dp(i, [&](u32 x) {
        if (wn[x] == a) L = std::max(L, lv[x] + 1);
      });
      wn[i] = a;
      lv[i] = L;
      u64 nx = w.nx + !!w.k, np = w.nl + w.np,
          c = w.t == 0   ? cV
              : w.t == 2 ? cP
              : w.t == 3 ? w.op ? cI : cH
              : np > 11  ? cL
              : np       ? cS
                         : cX;
      if (w.t != 1) np = 0, nx = w.map ? MP[w.map].na + 1 : 0;
      if (c == cL) np = np + 3 & ~3;
      if (nx >> 16 || np >> 16) abort();
      cl[i] = (u64)L << 44 | (c - WIN) << 40 | (u64)az[i] << 32 | np << 16 | nx;
    }
    std::stable_sort(o.begin() + a, o.begin() + b, [&](u32 x, u32 y) { return cl[x] < cl[y]; });
  }
  // la: position of the last reader of each wire; wires exported to the decoder are kept to the end.
  vector<int> la(N, -1);
  for (u32 j = 0; j < o.size(); j++) us(o[j], [&](u32 x) { la[x] = j; });
  for (u32 e : DC.EX)
    if (e != NOL) {
      if (!nd[e]) abort();
      la[e] = N;
    }
  // Emit runs into R2, OP and VW, and assign slots: a slot is freed after its last reader and reused.
  u32 nk = G.kc.size(), ns = nk + 1;
  vector<u32> fr;
  ix.assign(N, nk); // slots: constants (0 is zero), a dump, wires
  for (u32 j = 0, b; j < o.size(); j = b) {
    u64 c = cl[o[j]];
    for (b = j; b < o.size() && cl[o[b]] == c && wn[o[b]] == wn[o[j]];) b++;
    u32 t = (c >> 40 & 15) + WIN, np = c >> 16 & 65535, nx = c & 65535, g = t == cS ? 4 : 1;
    auto &R = R2[key[o[j]] >> 8];
    R.insert(R.end(), {t | u32(c >> 32 & 1) << 12, (b - j + g - 1) / g, nx, np});
    // cS runs take four wires at a time with their operands interleaved in OP; the output slots come last.
    for (u32 a = j; a < b; a += g) {
      u32 at = OP.size(), n = t < cH || t == cP ? 0 : t < cP ? 1 : 2 * np + nx;
      OP.resize(at + g * (n + 1));
      for (u32 u = 0; u < g; u++) {
        S *q = &OP[at + u];
        q[g * n] = nk;
        if (a + u >= b) continue;
        Wire &w = G.w[o[a + u]];
        if (t == cV)
          for (u32 l : w.ln) VW.push_back(z(l));
        if (t < cS) VW.push_back(t == cV ? w.map : t == cP ? w.k : w.ln[0]);
        if (t == cH || t == cI) *q = ix[w.src];
        if (t >= cS) {
          auto pq = [&](u32 k, u32 x, u32 y) {
            if (t == cL)
              q[k / 4 * 8 + k % 4] = x, q[k / 4 * 8 + k % 4 + 4] = y;
            else
              q[8 * k] = x, q[8 * k + 4] = y;
          };
          for (u32 k = 0; k < w.nl; k++) {
            if (G.L[w.l0 + k].c >= nk) abort();
            pq(k, ix[G.L[w.l0 + k].w], G.L[w.l0 + k].c);
          }
          for (u32 k = 0; k < w.np; k++) pq(w.nl + k, ix[G.P[w.p0 + k].u], ix[G.P[w.p0 + k].v]);
          q += 2 * g * np;
          for (u32 k = 0; k < w.nx; k++) q[g * k] = ix[G.X[w.x0 + k]];
          if (w.k >= nk) abort();
          if (w.k) q[g * w.nx] = w.k;
        }
      }
      for (u32 u = a; u < a + g && u < b; u++) {
        if (t != cI)
          us(o[u], [&](u32 x) {
            if (la[x] == u) la[x] = -2, fr.push_back(ix[x]);
          });
        if (la[o[u]] >= 0) {
          if (fr.size())
            ix[o[u]] = fr.back(), fr.pop_back();
          else
            ix[o[u]] = ns++;
          OP[at + g * n + u - a] = ix[o[u]];
        }
      }
    }
  }
  // Refuse a nonzero first constant or more slots than S can index; allocate W and load the constants.
  if (G.kc[0] || (u64)ns >> 8 * sizeof(S)) puts("build with -DS32"), exit(2);
  nw_ = ns;
  W = (F *)aligned_alloc(64, 16 * ns + 64 & ~63);
  memcpy(W, G.kc.data(), 16 * nk);
  OP.resize(OP.size() + 64);
}
// Runs phase 1 of stage s on the lanes: record bytes, XORs, oracle calls, swaps, bit fields and admission
// checks. Returns 1 if the record is refused.
static int ph1(int s) {
  u64 *L = LN;
  const HOp *o = H1[s].data(), *e = o + H1[s].size();
  for (; o < e; o++) switch (o->t) {
    case 0: {
      u64 x;
      memcpy(&x, RC_ + o->a, 8);
      L[o->d] = _bzhi_u64(x, 8 * (o->c & 15)) ^ L[o->b];
    } break;
    case 1:
      L[o->d] = o->c ^ L[o->a] ^ L[o->b];
      break;
    case 2:
      // A call with a nonce goes through the decoder (dc_N); the nonce it returns is copied here into the record and
      // lane 40 of the call (input word 20). Otherwise one call, or a batch of up to eight by gather and scatter.
      if (o->a) {
        u64 x[50], *p = L + 50 * o->d;
        for (int l = 0; l < 25; l++) x[l] = p[2 * l];
        if (!dc_N(x, rm_ ? 0 : DC.NN[o->a + 2])) return 1;
        memcpy(RC_ + DC.NN[o->a + 1], x + 20, 4);
        p[40] = x[20];
        for (int l = 0; l < 25; l++) p[2 * l + 1] = x[25 + l];
      } else if (o->b == 1) {
        u64 x[25], *p = L + 50 * o->d;
        for (int l = 0; l < 25; l++) x[l] = p[2 * l];
        ob1(x);
        for (int l = 0; l < 25; l++) p[2 * l + 1] = x[l];
      } else {
        V x[25];
        u64 a[8];
        int n = o->b;
        for (int i = 0; i < 8; i++) a[i] = 50 * o[i < n ? i : 0].d;
        V y = VL(a);
        for (int l = 0; l < 25; l++) x[l] = _mm512_i64gather_epi64(y, L + 2 * l, 8);
        ob8(x);
        for (int l = 0; l < 25; l++) _mm512_mask_i64scatter_epi64(L + 2 * l + 1, (1 << n) - 1, y, x[l], 8);
        o += n - 1;
      }
      break;
    case 3: {
      u64 m = -(L[o->a] >> o->c & 1), *p = L + o->d, *q = L + o->b;
      for (int i = 0; i < 8; i += 2) {
        u64 t = (p[i] ^ q[i]) & m;
        p[i] ^= t;
        q[i] ^= t;
      }
    } break;
    case 5:
      L[o->d] = o->c ^ L[o->a] >> (o->b & 63) & (1 << (o->b >> 8)) - 1;
      break;
    default:
      if (memcmp(L + o->a, RC_ + o->b, 8)) return 1;
    }
  return 0;
}
// Read positions in OP and VW, carried from one stage to the next.
static const S *qo;
static const u32 *qv;
#define G4(p)                                                                                                          \
  _mm512_inserti32x4(                                                                                                  \
      _mm512_inserti32x4(_mm512_inserti32x4(_mm512_castsi128_si512(w[(p)[0]]), w[(p)[1]], 1), w[(p)[2]], 2),           \
      w[(p)[3]], 3)
#define MAC                                                                                                            \
  {                                                                                                                    \
    V x = G4(q), y = G4(q + 4);                                                                                        \
    l ^= CL(x, y, 0);                                                                                                  \
    h ^= CL(x, y, 0x11);                                                                                               \
    m = vx3(m, CL(x, y, 1), CL(x, y, 0x10));                                                                           \
    q += 8;                                                                                                            \
  }
// Evaluates n groups of four sum wires: np products, multiplied and reduced, plus nx XOR terms.
// z collects the results of asserted wires (k all ones) for the zero test.
template <int NP, int NX> AI const S *r4(const S *q, u32 n, u32 np, u32 nx, V &z, V k) {
  F *w = W;
  if (NP) np = NP;
  if (NX >= 0) nx = NX;
  for (; n--; q += 4) {
    V l = ZE, h = ZE, m = ZE;
    for (u32 i = np; i--;) MAC l = vred(l ^ _mm512_bslli_epi128(m, 8), h ^ _mm512_bsrli_epi128(m, 8));
    for (u32 i = nx; i--; q += 4) l ^= G4(q);
    z = _mm512_ternarylogic_epi64(z, l, k, 0xf8);
    w[q[0]] = _mm512_castsi512_si128(l);
    w[q[1]] = _mm512_extracti32x4_epi32(l, 1);
    w[q[2]] = _mm512_extracti32x4_epi32(l, 2);
    w[q[3]] = _mm512_extracti32x4_epi32(l, 3);
  }
  return q;
}
// Evaluates n XOR-only wires one at a time; z collects asserted results.
template <int NX> AI const S *rx(const S *q, u32 n, u32 nx, F &z, F k) {
  F *w = W;
  if (NX) nx = NX;
  for (; n--;) {
    F a = F0;
    for (u32 i = 0; i < nx; i++) a ^= w[q[i]];
    q += nx;
    z |= a & k;
    w[*q++] = a;
  }
  return q;
}
// Evaluates the phase-2 wires of stage s run by run into W, and writes hint values into their lanes.
// Returns 1 if any asserted wire, a constraint of the verifier, is nonzero.
static __attribute__((noinline)) int ph2(int s) {
  F *w = W, y = F0;
  u64 *L = LN;
  V z = ZE, pk = _mm512_setr_epi64(0x3830282018100800, 0x7870686058504840, 0, 0, 0, 0, 0, 0);
  const S *q = qo;
  const u32 *v = qv;
  for (const u32 *r = R2[s].data(), *e = r + R2[s].size(); r < e; r += 4) {
    u32 n = r[1], nx = r[2], np = r[3];
    V k = _mm512_set1_epi64(-(long)(*r >> 12));
    F k1 = _mm512_castsi512_si128(k);
    switch (*r & 4095) {
    case cV:
      // View: the XOR of two lane pairs as an element of K, then the map's affine image if it has one.
      for (; n--; v += 5) {
        F a = _mm_set_epi64x(L[v[2]] ^ L[v[3]], L[v[0]] ^ L[v[1]]);
        if (nx) {
          const Mp *m = MP + v[4];
          V x = _mm512_broadcast_i32x4(a), l = ZE, h = ZE;
          for (u32 i = 0; i < nx - 1; i++) {
            V t = _mm512_shuffle_epi8(x, _mm512_set1_epi8(m->by[i]));
            l ^= AF(t, m->m[2 * i]);
            h ^= AF(t, m->m[2 * i + 1]);
          }
          a = _mm512_castsi512_si128(_mm512_permutex2var_epi8(l, pk, h));
        }
        y |= a & k1;
        w[*q++] = a;
      }
      break;
    case cP:
      for (; n--;) {
        // Public word: eight bytes of the record at word index k.
        F a = _mm_loadl_epi64((F *)(RC_ + 8 * *v++));
        y |= a & k1;
        w[*q++] = a;
      }
      break;
    case cH:
      // Hint: copy the source wire, and write its two halves into lanes ln0 and ln0+2.
      for (; n--; q += 2) {
        F a = w[*q];
        L[*v] = a[0];
        L[*v++ + 2] = a[1];
        y |= a & k1;
        w[q[1]] = a;
      }
      break;
    case cI: {
      // Inverse hints of the run share one inversion by prefix products; a zero input is replaced by one.
      static V a[2048], p[2048];
      u32 c = (n + 3) / 4;
      if (c > 2048) abort();
      for (u32 i = 0; i < 4 * c; i++) {
        F t = i < n ? w[q[2 * i]] : F1;
        ((F *)a)[i] = fz(t) ? F1 : t;
      }
      V t = _mm512_broadcast_i32x4(F1);
      for (u32 i = 0; i < c; i++) p[i] = t, t = vm(t, a[i]);
      V u = _mm512_shuffle_i64x2(t, t, 0xb1), x = vm(t, u), b = _mm512_shuffle_i64x2(x, x, 0x4e);
      t = vm(vm(u, b), _mm512_broadcast_i32x4(fqi(_mm512_castsi512_si128(vm(x, b)))));
      for (u32 i = c; i--;) p[i] = vm(p[i], t), t = vm(t, a[i]);
      for (u32 i = 0; i < n; i++, q += 2) {
        F t = ((F *)p)[i];
        L[*v] = t[0];
        L[*v++ + 2] = t[1];
        y |= t & k1;
        w[q[1]] = t;
      }
    } break;
    case cS:
      // Sums with up to 11 products, four wires at a time.
      q = np == 1          ? nx == 0   ? r4<1, 0>(q, n, np, nx, z, k)
                             : nx == 1 ? r4<1, 1>(q, n, np, nx, z, k)
                                       : r4<1, -1>(q, n, np, nx, z, k)
                   : np == 2 && !nx ? r4<2, 0>(q, n, np, nx, z, k)
                           : r4<0, -1>(q, n, np, nx, z, k);
      break;
    case cL:
      // Sums with more than 11 products, padded to a multiple of four, one wire at a time.
      for (; n--;) {
        V l = ZE, h = ZE, m = ZE;
        for (u32 i = np / 4; i--;) MAC F a = vh(vred(l ^ _mm512_bslli_epi128(m, 8), h ^ _mm512_bsrli_epi128(m, 8)));
        for (u32 i = nx; i--;) a ^= w[*q++];
        y |= a & k1;
        w[*q++] = a;
      }
      break;
    default:
      // XOR-only sums.
      q = nx == 2 ? rx<2>(q, n, nx, y, k1) : nx == 3 ? rx<3>(q, n, nx, y, k1) : rx<0>(q, n, nx, y, k1);
    }
  }
  qo = q;
  qv = v;
  return !fz(y) || _mm512_test_epi64_mask(z, z);
}
// at_: the part where check last refused, for the statistics of mode f.
static int at_;
// Checks one wire form wi: decodes it into the record, then per stage runs phases 1 and 2, and hands the
// exported values and one call's output lanes to the decoder step. Returns 1 if accepted.
static int check(u8 *wi) {
  t0 = nanos();
  qo = OP.data();
  qv = VW.data();
  dc_cod(RC_, wi, 0);
  LA(0) for (u32 s = 0, k = 0; s <= NPH; s++) {
    at_ = s / 2 * 2;
    if (ph1(s)) return 0;
    LA(1 + s % 3 / 2) at_++;
    if (ph2(s)) return 0;
    LA(3)
    if (s < NPH) {
      u64 o[25];
      for (F *q = e; k < DC.PH[s][3]; k++) *q++ = DC.EX[k] == NOL ? F0 : W[ix[DC.EX[k]]];
      for (int l = 0; l < 25; l++) o[l] = LN[50 * DC.PH[s][2] + 2 * l + 1];
      at_ = 6;
      if (!dc_P(s, RC_, e, o)) return 0;
    }
    LA(4)
  }
  return 1;
}
// Runs the program on record r. With w, it runs only phase 1, on all stages but the last, then encodes r into w
// using the output lanes of two calls.
static int rck(const u8 *r, u8 *w) {
  memcpy(RC_, r, G.rec);
  qo = OP.data();
  qv = VW.data();
  int b = 0;
  rm_ = 1;
  for (int s = 0; s <= NPH - !!w; s++) b = b || ph1(s) || !w && ph2(s);
  rm_ = 0;
  if (w) {
    u64 o[50];
    for (int l = 0; l < 50; l++) o[l] = LN[50 * DC.PH[1 + l / 25 * 3][2] + l % 25 * 2 + 1];
    dc_cod(RC_, w, o);
  }
  return !b;
} // w = 0: the program on a record; else Enc, record -> wire
#ifdef CKLIB
// ck_open loads a program and returns the wire length if n is the record length or 0.
long ck_open(const char *p, const char *pin, long n) {
  load(p, pin);
  return G.rec == n || !n ? DC.wl : 0;
}
// ck_dec checks a wire and copies out its record.
int ck_dec(u8 *w, u8 *r) { return check(w) && memcpy(r, RC_, G.rec); }
int ck_rel(u8 *r, u8 *w) {
  rck(r, w);
  if (check(w) && !memcmp(RC_, r, G.rec)) return 1;
  long k = G.kc.size();
  memset(RC_, 0, G.rec);
  memset(LN, 0, 400 * (G.ncall + (G.nhint + 11) / 12));
  memset(W + k, 0, 16 * (nw_ - k));
  memset(e, 0, sizeof e);
  return 0;
} // record -> wire -> record -> all rows
#else
// Monotonic clock in milliseconds.
static double wall() {
  timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
// Arguments: program, pin, mode letter, then files and numbers as listed at the top of this file.
int main(int c, char **a) {
  double q0 = wall();
  load(a[1], a[2]);
  a++;
  c--;
  double q1 = wall();
  long wl = DC.wl;
  // Mode d: check every wire in a file and write the records of the accepted ones.
  if (*a[2] == 'd') {
    u8 *w = (u8 *)malloc(wl + 64);
    FILE *f = fopen(a[3], "rb"), *g = fopen(a[4], "wb");
    long n = 0, k = 0;
    for (; fread(w, wl, 1, f); n++)
      if (check(w)) fwrite(RC_, G.rec, 1, g), k++;
    fclose(g);
    printf("%ld of %ld, load %.1f ms, %.3f ms a leaf\n", k, n, q1 - q0, (wall() - q1) / n);
    return k < n;
  }
  // Mode c: check each wire file and print accept or refuse.
  if (*a[2] == 'c') {
    int bad = 0;
    u8 *w = (u8 *)malloc(wl + 64);
    for (int i = 3; i < c; i++) {
      FILE *f = fopen(a[i], "rb");
      int ok = f && fread(w, 1, wl + 1, f) == wl && check(w);
      if (f) fclose(f);
      bad += !ok;
      printf("%s %s\n", ok ? "accept" : "refuse", a[i]);
    }
    printf("load %.1f ms, check %.2f ms\n", q1 - q0, wall() - q1);
    return !!bad;
  }
  // Other modes read records after a 48-byte header and encode each one into a wire.
  FILE *f = fopen(a[3], "rb");
  fseek(f, 0, 2);
  int n = (ftell(f) - 48) / G.rec, i0 = atoi(a[4]);
  fseek(f, 48, 0);
  u8 *R = (u8 *)malloc((long)n * G.rec + 64), *w = (u8 *)malloc(n * wl + 64);
  fread(R, G.rec, n, f);
  for (int i = 0; i < n; i++) rck(R + (long)i * G.rec, w + i * wl);
  // Mode r: run the program on each record and check each wire.
  if (*a[2] == 'r') {
    int k = 0, j = 0;
    for (int i = 0; i < n; i++) k += rck(R + (long)i * G.rec, 0), j += check(w + i * wl);
    return printf("%d %d of %d\n", k, j, n), 0;
  }
  // Mode W writes all wires; mode w below writes wire i0.
  if (*a[2] == 'W') return f = fopen(a[5], "wb"), fwrite(w, wl, n, f), fclose(f);
  // Mode g: flip a random bit in chosen bytes of record i0 and count the records still accepted.
  if (*a[2] == 'g') {
    long t = 0, ok = 0;
    R += (long)i0 * G.rec;
    srand(i0);
    for (long p = c > 5 ? atoi(a[5]) : 0; p < G.rec; p += c > 6 ? atoi(a[6]) : 1, t++) {
      int b = 1 << rand() % 8;
      R[p] ^= b;
      if (rck(R, 0)) ok++, printf("accepted: byte %ld\n", p);
      R[p] ^= b;
    }
    return printf("record flips accepted %ld of %ld; honest again %d\n", ok, t, rck(R, 0)), !!ok;
  }
  if (*a[2] == 'w') return f = fopen(a[5], "wb"), fwrite(w + i0 * wl, wl, 1, f), fclose(f);
  // Mode f: flip a random bit in chosen bytes of wire i0, count acceptances and equal records,
  // and count refusals by part.
  if (*a[2] == 'f') {
    long t = 0, ok = 0, eq = 0, h[8] = {};
    w += i0 * wl;
    if (!check(w)) return puts("honest refused");
    srand(i0);
    double mx = 0;
    q1 = wall();
    for (long p = c > 5 ? atoi(a[5]) : 0; p < wl; p += c > 6 ? atoi(a[6]) : 1, t++) {
      int b = 1 << rand() % 8;
      w[p] ^= b;
      double q = wall();
      if (check(w))
        ok++, eq += !memcmp(RC_, R + (long)i0 * G.rec, G.rec), printf("accepted: byte %ld\n", p);
      else
        h[at_]++;
      mx = std::max(mx, wall() - q);
      w[p] ^= b;
    }
    printf("flips accepted %ld of %ld (equal record %ld); refused at nonce/rows A %ld/%ld, B %ld/%ld, decoder %ld, "
           "last %ld/%ld; mean %.2f max %.2f ms; honest again %d\n",
           ok, t, eq, h[0], h[1], h[2], h[3], h[6], h[4], h[5], (wall() - q1) / t, mx, check(w));
    return !!ok;
  }
  // Default mode t: one cold round and i0 warm rounds of checks on all wires, with timings per part.
  vector<double> t(n, 1e9);
  double f0 = 0, s = 0;
  int ok = 0;
  for (int r = 0; r <= i0; r++) {
    if (r == 1) memset(tm_, 0, 64);
    for (int i = 0; i < n; i++) {
      double q = wall();
      int k = check(w + i * wl);
      q = wall() - q;
      ok += k && !memcmp(RC_, R + (long)i * G.rec, G.rec);
      if (!r && !i) f0 = q;
      if (r) s += q, t[i] = std::min(t[i], q);
    }
  }
  std::sort(t.begin(), t.end());
  printf("wire %ld B; accepted, equal record %d/%d; load %.1f ms, first %.2f; warm mean %.3f, least a leaf %.3f..%.3f; "
         "us: expand %.0f chain %.0f columns %.0f rows %.0f decoder %.0f\n",
         wl, ok, n * (i0 + 1), q1 - q0, f0, s / n / i0, t[0], t[n - 1], tm_[0] / 1e3 / n / i0, tm_[1] / 1e3 / n / i0,
         tm_[2] / 1e3 / n / i0, tm_[3] / 1e3 / n / i0, tm_[4] / 1e3 / n / i0);
}
#endif
