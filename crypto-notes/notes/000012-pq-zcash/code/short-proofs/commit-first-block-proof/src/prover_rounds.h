// prover_rounds.h: the prover's side of the protocol: the commitment, the front (Section 4 of the page) and the opening
// (Section 3.3)
// UM: for each row kind, call and glue slot, a mask of the three Υ-coordinates that the row uses. nun: some call has
// an unnamed output. UQ: for each call, the glue constraints whose product reaches Υ^3 or Υ^4. nR: number of call rows.
// QQ: for each call and glue constraint j<8, the Υ^3 and Υ^4 coefficients of its product, i.e. its quotient by m.
// GA, GC, KP, KQ: linear and factor weights that the sumcheck rounds fold. E1: a table of eq(r, ·). PT, QT: scratch.
// RQ: the entries of RF, in runs of four consecutive words (RQ[1]) or one at a time (RQ[0]).
// MA, MW_, MC: bit-matrix tables for linear maps between slot bits and elements of K.
static u8 *UM, *UQ;
static int nun, nR;
static u64 (*QQ)[8][2];
static F *GA, *GC, *KP[3], *KQ[3], *E1, *PT, *QT;
static vector<Rf> RQ[2];
static V *MA, *MW_, MC[2][64];
// FB, FD, FX: Frobenius images y^(o) of the cell basis, of its dual basis DU, and of the unit vectors.
// CK_: call words recomputed from the slots. C0: their constant parts CN. PX: pext masks that give carry order.
// w: weights on the nodes of the layer DAG. yj: the answers y to the ℓ samples. g2: the words of h or ẑ as sent.
static F FB[128][128], FD[128][128], FX[128][128];
static u64 *CK_, *C0;
static vector<std::array<u64, 4>> PX;
static vector<K> w;
SS F yj[1544];
SS u32 g2[8200];
// fe_: flattened entries of the file's rows (word index, stride per copy, three coefficients).
// fg_: for each constraint, 17 offsets into fe_ (a and b rows by slot, then c), the end, and whether the row repeats.
struct FE {
  u32 o, s;
  u64 f[3];
};
static vector<FE> fe_;
static vector<std::array<u32, 19>> fg_;
// Groups the file rows FR by constraint into fe_ and fg_ for file_bad, then frees FR.
static void file_init() {
  std::map<u32, std::array<Row *, 17>> m;
  for (auto &w : FR)
    m[12 * w.I + (w.slot < 32 ? w.lo : w.slot - 28)][w.kind > 1 ? 16 : w.slot % 8 * (w.slot < 32) * 2 + w.kind] = &w;
  for (auto &g : m) {
    std::array<u32, 19> a;
    for (int k = 0; k < 17; k++)
      if (a[k] = fe_.size(), g.second[k]) {
        a[18] = g.second[k]->rep;
        for (auto &e : g.second[k]->e) fe_.push_back({e.blk * nw0 + e.wd - IO0, e.sh * nw0, {e.f[0], e.f[1], e.f[2]}});
      }
    a[17] = fe_.size();
    fg_.push_back(a);
  }
  FR = {};
}
// Returns nonzero if the caller's words fail the circuit file: the header words, each constraint a·b+c in
// L[Υ]/(Υ^3+Υ+1), the three check words, the words that LF selects, and output words that differ from the trace MS.
static int file_bad(const u64 *W) {
  u64 z = W[2] ^ 1 | W[7] ^ cidn | W[8] ^ NET_[4] | W[9]; // the header words
#pragma omp parallel for reduction(| : z) schedule(dynamic, 256)
  for (u32 i = 0; i < fg_.size(); i++)
    for (int y = 0; y < (fg_[i][18] ? 1 << kb : 1); y++) {
      u32 *g = &fg_[i][0];
      u64 a[2][3];
      F s[5] = {};
      for (int k = 0; k < 17; k++)
        if (k > 15 || g[k & 14] < g[k | 1] && g[k | 1] < g[(k | 1) + 1]) {
          F t[3] = {};
          for (u32 j = g[k]; j < g[k + 1]; j++) {
            FE &e = fe_[j];
            u64 x = W[e.o + e.s * y];
            U_ for (int u = 0; u < 3; u++)
              t[u] ^= cl(e.f[u], x);
          }
          U_ for (int u = 0; u < 3; u++)
            a[k & 1][u] = kred(t[u]);
          if (k & 1) U_
            for (int u = 0; u < 9; u++) s[u / 3 + u % 3] ^= cl(a[0][u / 3], a[1][u % 3]);
        }
      z |= kred(s[0] ^ s[3]) ^ a[0][0] | kred(s[1] ^ s[3] ^ s[4]) ^ a[0][1] | kred(s[2] ^ s[4]) ^ a[0][2];
    }
  for (int b = 0; b < NB; b++) {
    const u64 *w = W + (long)b * nw0 - IO0, *m = MS + 256 * b;
    for (int i = 0; i < 3 && LR[b << 7 | JC]; i++) z |= w[JC + i] ^ m[JC + i];
    if (LR[b << 7])
      for (int i = 0; i < 16; i++)
        z |= (i < 12 ? w[JCUR + i % 4] ^ w[(i < 4 ? JK : JM - 4) + i] : w[JCUR + i % 4] ^ m[JCUR + i % 4] ^ m[59 + i]) &
                 -(w[JLF] >> std::min(63, 57 + i / 2) & 1) |
             w[JOUT + i % 4] ^ m[JOUT + i % 4];
  }
  return !!z;
}
// Makes one proof of the witness words wit into out.
// Returns 1 on success and 0 on a failed check or a refused challenge.
static int prove(const u64 *wit, u8 *out) {
  int NN = 1 << NI, n2 = 1 << mm, bad = 0, nS = Cn / 2;
  F c[24], m[256], xx[16], xi[16];
  // Load the call words into MS, clearing the LF flag bits where LR is 2, and recompute every call by trace.
  for (int b = 0; b < NB; b++)
    for (int j = IO0; j < 71; j++)
      MS[256 * b + j] = LR[b << 7 | j] ? wit[(long)b * nw0 + j - IO0] & ~(126ull * (LR[b << 7 | j] / 2) << 56) : 0;
#pragma omp parallel for reduction(| : bad)
  for (int i = 0; i < 64 * EO; i++) bad |= trace(i / 64, i % 64);
  // Refuse a witness that fails the circuit file.
  if (!nof && file_bad(wit)) return !++why_;
// Put each call's carry words into the committed order given by PX.
#pragma omp parallel for
  for (int b = 0; b < NB; b++) {
    u64 *p = MS + 256 * b, t[NCW] = {};
    for (auto &q : PX) t[q[1]] |= _pext_u64(p[80 + q[0]], q[2]) << q[3];
    memcpy(p, t, 352);
    memcpy(p + 128, t + IO0, 952);
  }
// Fill the table's slots WI from CS with carries, call words or zero. Empty slots hold the number of the try.
#pragma omp parallel for
  for (int a = 0; a < Cn; a++)
    for (int i = 4; i < RD; i++) {
      u32 u = CS[a * (RD - 4) + i - 4];
      WI[a * NP_ + i] = !~u                                ? try_
                        : u / 128 / NB == 2                ? MS[(u / 128 - 2 * NB) * 256 + 128 + u % 128]
                        : u >> 7 >= NB                     ? 0
                        : LR[u] == 1 || u % 128 - JOUT < 4 ? MS[u / 128 * 256 + u % 128]
                                                           : wit[(long)u / 128 * nw0 + u % 128 - IO0];
    }
  // Cells without a symbol (CG) get their words too.
  for (u32 i = 0; i < CG.size(); i += 2)
    if (u32 u = CG[i]; u >> 7 < NB) {
      WI[CG[i + 1] / 1024 * NP_ + CG[i + 1] % 1024] =
          u % 128 - JOUT < 4 ? MS[u / 128 * 256 + u % 128] : wit[(long)u / 128 * nw0 + u % 128 - IO0];
    }
  auto ca = [](u64 c) { return c / 1024 * NP_ + c % 1024; };
  // Bits BT: a bit of a word, or a new bit that is the AND of two XORs of slots (PD). Each is set in its cell.
  for (auto &b : BT) {
    u32 u = b[0];
    u64 x[2] = {};
    if (u >> 7 >= NB)
      for (u32 *p = &PD[b[1]], k = 0; k < 2; p++)
        if (*p)
          x[k] ^= WI[ca(*p)];
        else
          k++;
    WI[ca(b[4])] |=
        (WI[ca(b[3])] = u >> 7 >= NB ? x[0] & x[1]
                                     : ((LR[u] == 1 || u % 128 - JOUT < 4 ? MS[u / 128 * 256 + u % 128]
                                                                          : wit[(long)u / 128 * nw0 + u % 128 - IO0]) ^
                                        b[1]) >>
                                               __builtin_ctzll(b[2]) &
                                           1)
        << b[5];
  }
  // Recompute the call words from the slots and the constants, and check them against MS.
  memcpy(CK_, C0, 2048 * NB);
  for (auto &q : RB) CK_[256 * q[0] + q[1]] ^= q[2] & -WI[ca(q[3])];
  for (auto &q : RF) CK_[256 * q.I + q.vw] ^= WI[q.col * NP_ + q.row];
  for (int b = 0; b < NB; b++) {
    for (int j = 0; j < 71; j++)
      if (vwd(j) < 68) bad |= CK_[256 * b + vwd(j)] != MS[256 * b + j];
    for (int j = 128; j < 247; j++) bad |= CK_[256 * b + j] != MS[256 * b + j];
  } // all later reads are of MS and WI, which agree
  for (int a = 0; a < Cn; a++) memset(WI + a * NP_, 0, 32);
  memset(IN_ + kd * MW, 0, 8 * MW);
  for (int I = 0; I < NB; I++) memset(GV[2 * NN + I][36], 0, 72); // four zero rows, zero tail
// Evaluate the a, b and c forms of every row on the slots into GV. Repeated rows are done four copies at a time.
#pragma omp parallel for schedule(dynamic, 256)
  for (u32 r = 0; r < RW.size(); r++) {
    Row &q = RW[r];
    int o1 = q.slot > 38;
    auto op = [&](int y) { return GV[q.kind * NN + q.I + y][q.slot]; };
    if (q.rep && kb > 1) {
      for (int y = 0; y < 1 << kb; y += 4) {
        __m256i a[6] = {};
        for (u32 i = tp[r]; i < tp[r + 1]; i++) {
          TE &e = te[i];
          u64 *p = WI + e.o;
          long s = (e.j >> 2) * NP_;
          p += s * y;
          __m256i x = _mm256_setr_epi64x(p[0], p[s], p[2 * s], p[3 * s]), c = _mm256_set1_epi64x(e.c),
                  *d = a + 2 * (e.j & 3);
          d[0] ^= _mm256_clmulepi64_epi128(x, c, 0);
          d[1] ^= _mm256_clmulepi64_epi128(x, c, 1);
        }
        for (int j = o1 ? q.lo : 0; j < (o1 ? q.lo + 1 : 3); j++) {
          V z = kr8(_mm512_castsi256_si512(a[2 * j]), _mm512_castsi256_si512(a[2 * j + 1]));
          for (int u = 0; u < 4; u++) op(y + u)[j] = z[u];
        }
      }
    } else
      for (int y = 0; y < (q.rep ? 1 << kb : 1); y++) {
        F a[3] = {};
        for (u32 i = tp[r]; i < tp[r + 1]; i++) {
          TE &e = te[i];
          u64 x = WI[e.o + (e.j >> 2) * y * NP_];
          a[e.j & 3] ^= e.c == 1 ? _mm_cvtsi64_si128(x) : cl(e.c, x);
        }
        u64 *o = op(y);
        if (o1)
          o[q.lo] = kred(a[q.lo]);
        else
          o[0] = kred(a[0]), o[1] = kred(a[1]), o[2] = kred(a[2]);
      }
  }
  // Add the output words to the c rows where the outputs are named.
  for (int I = 0; I < NB; I++)
    for (int t = 0; t < 8; t++)
      if (t > 3 || !(2 * UN[I] >> t - t / 3 & 1)) GV[2 * NN + I][36][t] ^= MS[256 * I + JOUT + t + t / 4 * 5];
  // Check each glue constraint a·b+c mod m for every call, and keep its quotient by m in QQ.
  for (int I = 0; I < nR; I++)
    for (int j = 0; j < 16; j++) {
      F s[5] = {};
      int p = j < 4 ? 8 * j : 28 + j;
      for (int i = p; i < p + (j < 4 ? 8 : j < 10); i++) {
        u64 *a = GV[I][i], *b = GV[NN + I][i];
        U_ for (int u = 0; u < 9; u++)
          s[u / 3 + u % 3] ^= cl(a[u / 3], b[u % 3]);
      }
      u64 *z = GV[2 * NN + I][p];
      bad |= !!(kred(s[0] ^ s[3]) ^ z[0] | kred(s[1] ^ s[3] ^ s[4]) ^ z[1] | kred(s[2] ^ s[4]) ^ z[2]);
      if (j < 8) QQ[I][j][0] = kred(s[3]), QQ[I][j][1] = kred(s[4]);
    }
  if (bad && !cheat) return !++why_;
  // Commit: encode the table's rows and build the first tree.
  KE = cheat == 3 ? kd + MU : K1;
  if (cheat == 3) IN_[(long)ch1 * MW + ch2] = 1;
  msg(MP, WI, 0);
  if (cheat == 3) IN_[(long)ch1 * MW + ch2] = 0;
  commit();
  wp = out;
  for (int i = 0; i < NX; i++) ((u64 *)wp)[i] = GV[3 * NN][i][0];
  if (cheat == 4) wp[ch1] ^= 1;
  // First transcript step: from the format digest cid, absorb the public words and the roots of the first tree.
  {
    u64 h[144] = {};
    memcpy(h, wp, 8 * NX);
    for (int s = 0; s < mt; s++) memcpy(h + NX + 4 * s, TR[sdep(s)] + 4 * (sbase(s) >> sdep(s)), 32);
    memcpy(st, cid, 32);
    stp = 0;
    step(h, 8 * NX + 32 * mt, 0, 0);
  }
  wp += 8 * NX;
  // Draw the ℓ samples ξ_j, and refuse any that lies in L or repeats an earlier one.
  SS F sw[4200], gm[1700];
  int nO = (KE + 7) / 8, NG = (MW + 4) / 8;
  if (OT && cheat == 17) st[1] ^= 1;
  sqz((u64 *)sw, 4 * rho, 4);
  for (int j = 0; j < rho; j++) {
    if (fe(sw[2 * j], fsn(sw[2 * j], 64))) return 0;
    for (int i = 0; i < j; i++)
      if (fe(sw[2 * i], sw[2 * j])) return 0;
  }
  // Regroup the committed rows MP into FV, through the tables MC[0], for computing the answers.
  {
    V ix = _mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), S64(MW));
#pragma omp parallel for
    for (int o = 0; o < nO; o++) {
      for (int g = 0; g < MW; g += 4) {
        V a[16] = {};
        U_ for (int u = 0; u < 4; u += 2) {
          V x = PB(_mm512_i64gather_epi64(ix, MP + o * 8 * MW + g + u, 8)),
            y = PB(_mm512_i64gather_epi64(ix, MP + o * 8 * MW + g + u + 1, 8));
          U_ for (int i = 0; i < 16; i++)
            a[i] = vx3(a[i], AF(x, MC[0][16 * u + i]), AF(y, MC[0][16 * u + 16 + i]));
        }
        t8(a);
        t8(a + 8);
        V z[8];
        U_ for (int i = 0; i < 4; i++)
          z[i % 2 * 4 + i / 2] = PB(vx3(a[4 * i], a[4 * i + 1], a[4 * i + 2] ^ a[4 * i + 3]));
        z[2] = z[4];
        z[3] = z[5];
        t8(z);
        U_ for (int i = 0; i < 8; i++)
          memcpy((u64 *)(FV + (g / 8 << mm) + 8 * o + i) + g % 8, z + i, 32);
      }
    }
  }
  // Answers to the samples: combine the rows with powers of a_j, and evaluate the combination at ξ_j.
  cy_init(sw);
  SS V ap[2048], a4_[2048], yv[2048];
  auto pw0 = [&](F *g) {
    for (int j = 0; j < cyo[cyn]; j++) {
      F a = sw[2 * j + 1], b = fs(a), q[4] = {F1, a, b, fm(a, b)};
      ap[j] = j < rho ? g ? vm(VL(q), bc(g[j])) : VL(q) : ZE;
      a4_[j] = bc(fs(b));
      yv[j] = ZE;
    }
  };
  pw0(0);
  static V *WG = (V *)big(131072L * NG);
#pragma omp parallel for schedule(dynamic)
  for (int g = 0; g < NG; g++) {
    V *f = FV + (g << mm), *w = WG + 2048 * g;
    memset(f + 8 * nO, 0, 64 * (n2 - 8 * nO));
    if (8 * g + 4 == MW)
      for (int i = 0; i < n2; i++) f[i] = _mm512_maskz_mov_epi64(15, f[i]);
    fft4(f, mm, 0);
    cy_bw(w, f, BUF + 16640L * omp_get_thread_num());
  }
#pragma omp parallel for
  for (int j = 0; j < rho; j++) {
    for (int g = 0; g < NG; g++) yv[j] ^= vm(WG[2048 * g + j], ap[j]), ap[j] = vm(ap[j], a4_[j]);
    yj[j] = fm(vh(yv[j]), sk(mm, sw[2 * j]));
  } // f(xi) = s(xi) sum_x f(x)/(x + xi)
  if (cheat == 6 || cheat == 12) yj[ch1] ^= F1;
  // Commit the answers y in tree A, or absorb them in the clear when there is no second table. Grind gb(10) bits.
  for (int j = 0; j < rho; j++) PT[j] = cm<16>(&cI, yj[j]);
  if (OT) {
    memcpy(wp, st, 32);
    wp += 32;
  }
  if (OT ? !step(yj, 16 * rho, gb(10), 1, LAG) : !l2_com(0, (u32 *)PT, rho, gb(10))) return 0;
  // Step (0): draw r, the challenges of λ, c' and c'' over ntop() transcript steps.
  for (int i = 0; i < ntop(); i++) {
    if (i) ST(m, 0, gb(10));
    memcpy(c + ML / 2 * i, CO + 4, 8 * ML);
  }
  // kap: λ(j) times c'. nu: λ(j) times c'' for glue constraints. U: the weight of each position 64j+z, with ϖ^z.
  F r[16], kap[256], nu[16];
  SS F U[NPS], A4[NPS], B4[NPS], eq_[4096], ep_[4096];
  memcpy(r, c, 16 * NI);
  kap[0] = F1;
  for (int i = 1; i < 256; i++) kap[i] = fm(kap[i & i - 1], c[NI + __builtin_ctz(i)]);
  for (int j = 0; j < 16; j++) nu[j] = fm(kap[j], c[NI + 8]);
  for (int i = 0; i < 256; i++) kap[i] = fm(kap[i], c[NI + 9]);
  for (int p = 0; p < NPS; p++)
    U[p] = p < 64 * GLC        ? fm(kap[p / 64], uf((K)1 << p % 64))
           : p < 64 * GLC + 44 ? nu[p % 64 < 32 ? p % 64 / 8 : p % 64 - 28]
                               : F0;
  // E1 = eq(r, I) over the calls.
  eql(r, NI, E1);
  // Step (1): send the quotient μ0+μ1Υ of Φ by m, draw θ, and set v = m(θ)(μ0+θμ1).
  m[0] = m[1] = F0;
  for (int j = 0; j < 8; j++)
    for (int u = 0; u < 2; u++) {
      F s = F0;
      for (int I = 0; I < nR; I++)
        if (UQ[I] >> j & 1) s ^= fm(E1[I], c8(0, QQ[I][j][u]));
      m[u] ^= fm(s, nu[j]);
    }
  ST(m, 32, gb(4));
  F eta = CI(0), et[3] = {F1, eta, fs(eta)};
  v = fm(fm(et[2], eta) ^ eta ^ F1, m[0] ^ fm(eta, m[1]));
  // Tables for multiplication by θ and θ^2.
  for (int j = 1; j < 3; j++) {
    F q[128] = {};
    for (int i = 0; i < 64; i++) q[i] = fm(et[j], uf(TH[i]));
    lm_make(EJ + j, q);
    cm_make(EC + j, EJ + j);
  }
  // ev: the value at θ of a glue operand, from the coordinates that UM marks.
  auto ev = [&](u64 *a) {
    F s = F0;
    int k = UM[(a - GV[0][0]) / 3];
    for (int j = 0; j < 3; j++)
      if (k >> j & 1) s ^= c8(j, a[j]);
    return s;
  };
  // Glue part: for each call, the weighted glue factors at θ in KP[1] and KQ[1], and its weighted glue value in GA.
  SS F T0[3][132];
  F WO[8], *P = KP[2];
  for (int t = 0; t < 8; t++) WO[t] = fm(nu[8 + t / 3], et[t % 3]);
  {
    E u[5];
    for (int i = 0; i < 5; i++) u[i] = f2e(U + 64 * GLC + 8 * i);
#pragma omp parallel for
    for (int I = 0; I < nR; I++) {
      E *p = (E *)KP[1] + 5 * I, *q = (E *)KQ[1] + 5 * I;
      F s = F0;
      A3 t = {};
      p[4] = q[4] = E0;
      for (int i = 0; i < 38; i++) ep(p + i / 8, i % 8, ev(GV[I][i])), ep(q + i / 8, i % 8, ev(GV[NN + I][i]));
      for (int j = 0; j < 16; j++) s ^= fm(ev(GV[2 * NN + I][j < 4 ? 8 * j : 28 + j]), nu[j]);
      for (int i = 0; i < 5; i++) mc3(&t, p[i], q[i] = em(q[i], u[i]));
      GA[I] = s ^ rd3(t);
      if (I < NB && nun) {
        u64 *o = MS + 256 * I + JOUT;
        ep(q + 4, 6, fm(WO[1], c8(0, o[1])));
        ep(q + 4, 7, fm(WO[2], c8(0, o[2])) ^ fm(WO[3], c8(0, o[3])));
        for (int i = 0; i < 2; i++) ep(p + 4, 6 + i, uf(UN[I] >> i & 1));
      }
    }
  } // public gate times output
  KT kr = {(E *)KP[1], (E *)KQ[1], GA, GC, 5, nR}, km_;
  enum { NC = 176 };
  w.assign(N0, 0);
  {
    // Step (2), rounds E_2. GAM holds, for each group of calls, the products on a grid of three points in each of the
    // low six bits of I.
    auto so = [&] {
      for (int i = 0; i < 512; i++) U[OP(i / 64, i % 64)] = fm(WO[i / 64], uf(TH[i % 64]));
    };
    so();
    SS V Mc[NC * 16];
    u8 ip[81];
    for (int i = 0, a = 0, b = 65; i < 81; i++)
      ip[i] = i % 3 > 1 || i / 3 % 3 > 1 || i / 9 % 3 > 1 || i > 53 ? a++ : b++;
    for (int k = 0; k < NC; k++) mkm(Mc + 16 * k, U + 64 * k);
#pragma omp parallel for schedule(dynamic)
    for (int ot = 0; ot < 9 * EO; ot++) {
      int o = ot / 9, t = ot % 9;
      E *gm = GAM + 729 * o;
      V *GP = BUF + 16640L * omp_get_thread_num();
      E q[81];
      for (int l = 0; l < NC; l += 44) {
        for (int k = 0; k < 44; k++) {
          V y[2][16];
          for (int u = 0; u < 2; u++) {
            V *s = TBL(u, o, l + k) + 3088 * (t % 3 & 1) + 6176 * (t / 3 & 1);
            U_ for (int i = 0; i < 16; i++, s += 193)
              y[u][i] = t == 8      ? vx3(*s, s[3088], s[6176] ^ s[9264])
                        : t > 5     ? *s ^ s[6176]
                        : t % 3 > 1 ? *s ^ s[3088]
                                    : *s;
          }
          U_ for (int c = 0; c < 9; c++) {
            V a[9], b[9];
            U_ for (int i = 0; i < 8; i++) {
              V *s = y[i / 4] + i % 4 + 4 * (c % 3 & 1) + 8 * (c / 3 & 1);
              (i < 4 ? a : b)[i % 2 + i / 2 % 2 * 3] = c == 8      ? vx3(s[0], s[4], s[8] ^ s[12])
                                                       : c > 5     ? s[0] ^ s[8]
                                                       : c % 3 > 1 ? s[0] ^ s[4]
                                                                   : s[0];
            }
            U_ for (int i = 2; i < 9; i++)
              if (i % 3 > 1 || i > 5)
                a[i] = i > 5 ? a[i - 6] ^ a[i - 3] : a[i - 2] ^ a[i - 1],
                b[i] = i > 5 ? b[i - 6] ^ b[i - 3] : b[i - 2] ^ b[i - 1];
            U_ for (int i = 0; i < 9; i++)
              GP[ip[9 * c + i] * 47 + k] = a[i] & b[i];
          }
        }
        ws(q, GP, t % 3 < 2 && t < 6 ? 65 : 81, 47, 1, 44, Mc + 16 * l, l);
      }
      for (int i = 0; i < 81; i++) gm[81 * t + i] = t % 3 < 2 && t < 6 && ip[i] > 64 ? E0 : q[ip[i]];
    }
    SS F G[729], wg[729];
    // Weight GAM by eq over the remaining bits of I.
    eql(r + 6, NI - 6, E1);
    {
      E q[16];
      for (int e = 0; e < 8 * EO; e++) ep(q + e / 8, e % 8, e < ng ? E1[e] : F0);
      for (int g = 0; g < 729; g++) {
        A3 a = {ZE, ZE, ZE};
        for (int o = 0; o < EO; o++) mc3(&a, GAM[729 * o + g], q[o]);
        G[g] = rd3(a);
      }
    }
    wg[0] = F1;
    // N rounds E_2 on the bits of I. P sends h1 and h2, grinding gb(2) bits, and V draws x.
    // Then v gains (x+τ)h1+(x²+τ)h2, where τ is the bit's r, and the factor tables fold at x.
    for (int b = 0, n = 729, nw = 1; b < NI; b++) {
      F o[9] = {};
      if (b < 6) {
        eql(r + b + 1, 5 - b, m);
        for (int i = 0; i < 32 >> b; i++) {
          int g = 0;
          for (int u = 5; u--;) g = 3 * g + (i >> u & 1);
          for (int j = 0; j < 3; j++) o[j] ^= fm(m[i], G[3 * g + j]);
        }
      }
      if (b == 6) {
        u64 MF[128] __attribute__((aligned(64)));
        eql(r, 6, m);
        mkf(MF, m);
#pragma omp parallel for schedule(dynamic)
        for (int ol = 0; ol < 4 * EO; ol++) {
          int o = ol / 4, e = std::min(8, ng - 8 * o);
          for (int k = ol % 4 * 44; k < ol % 4 * 44 + 44; k++) {
            E *p = (E *)KP[0] + 8 * (8 * o * NC + k), *q = (E *)KQ[0] + 8 * (8 * o * NC + k);
            fold64(p, 8 * NC, e, TBL(0, o, k), MF);
            fold64(q, 8 * NC, e, TBL(1, o, k), MF);
            for (int j = 0; j < 8; j++) {
              E u = f2e(U + 64 * k + 8 * j);
              for (int i = 0; i < e; i++) q[8 * NC * i + j] = em(q[8 * NC * i + j], u);
            }
          }
          if (ol % 4) continue;
          Ac a = A0;
          for (int g = 0; g < 729; g++) mac(&a, GAM[729 * o + g], eb(wg[g]));
          E T = red(a);
          e2f(T0[0] + 8 * o, &T, 1);
        }
        km_ = {(E *)KP[0], (E *)KQ[0], T0[0], T0[1], 8 * NC, ng};
      }
      if (b >= 6 || kr.n) eql(r + b + 1, NI - b - 1, E1);
      if (b >= 6) kq(km_, E1, o);
      if (kr.n) kq(kr, E1, o);
      o[1] ^= o[0] ^ o[2];
      ST(o + 1, 32, gb(2));
      F x = CI(0);
      v ^= fm(x ^ r[b], o[1]) ^ fm(fs(x) ^ r[b], o[2]);
      r[b] = x;
      if (b >= 6) kfold(km_, x);
      if (kr.n) kfold(kr, x);
      if (b < 6) {
        F q[3] = {x ^ F1, x, x ^ fs(x)};
        n /= 3;
        for (int g = 0; g < n; g++) G[g] = dot(G + 3 * g, q, 3);
        for (int j = 3; j--;)
          for (int i = 0; i < nw; i++) wg[j * nw + i] = fm(wg[i], q[j]);
        nw *= 3;
      }
    }
    // Gather the folded factors A and U·B by position, and run twelve rounds H on their inner product.
    memset(A4, 0, 16 * NPS);
    memset(B4, 0, 16 * NPS);
    eql(r, NI, E1);
    mkall(GP, E1, EO, NN);
    for (int k = 0; k < NC; k++) e2f(A4 + 64 * k, km_.P + 8 * k, 8), e2f(B4 + 64 * k, km_.Q + 8 * k, 8);
    if (kr.n) e2f(A4 + 64 * GLC, kr.P, kr.np), e2f(B4 + 64 * GLC, kr.Q, kr.np);
    {
      F *g = A4 + 64 * GLC + 38;
      for (int t = 1; t < 4; t++) WO[t] ^= fm(WO[t], g[t / 2]);
      g[0] = g[1] = B4[64 * GLC + 38] = B4[64 * GLC + 39] = F0;
      so();
    }
    for (int e = 0; e < NPS; e++) {
      int o = e % 4096 * 4 + e / 4096;
      QT[o] = e % 4096 > 4094 ? F0 : A4[e];
      PT[o] = B4[e];
      PT[o | 3] = F0;
    }
    if (!rR(QT, PT, 4, 12, 16384, xx, xi)) return 0;
    mono(ep_, xx, 12);
    mono(eq_, xi, 12);
    // Send the three left factors A*_s, draw c, and add Σ c_s A*_s to v.
    memcpy(m, QT, 48);
    ST(m, 48, gb(4));
    memcpy(c, CO + 4, 128);
    for (int i = 0; i < 3; i++) v ^= fm(c[i], m[i]);
    // New weights: c_s x(·) on A, A*_s x'(·) U on B, and U on C. Pull them back through the DAG's XORs to word bits.
    for (int e = 0; e < NPS; e += 4)
      VS(A4 + e, vm(bc(c[e / 4096]), VL(ep_ + e % 4096))),
          VS(B4 + e, vm(vm(bc(m[e / 4096]), VL(eq_ + e % 4096)), VL(U + e)));
    F cg[3][44];
    for (int k = 0; k < 3; k++) memcpy(cg[k], (k ? k > 1 ? U : B4 : A4) + 64 * GLC, 704);
    pull_dag(0, w, [&](int k, int p) {
      return fu(k < 1 ? A4[p] : k < 2 ? B4[p] : k < 3 ? U[p] : A4[p] ^ B4[p] ^ U[p]);
    });
    // Statement: add public word i with weight c4 c5^i0 c6^i1 to v. Then pull the row weights back to the slots in P.
    {
      F cs[4][44][3] = {};
      memset(P, 0, 16L * VC * NP_);
      for (int i = 0; i < NX; i++)
        v ^= fm(cs[3][i][0] = fm(c[4], fm(i & 1 ? c[5] : F1, i & 2 ? c[6] : F1)), c8(0, ((u64 *)out)[i]));
      for (int i = 0; i < 396; i++) cs[i / 132][i / 3 % 44][i % 3] = fm(cg[i / 132][i / 3 % 44], et[i % 3]);
      for (u32 r = 0; r < RW.size(); r++) {
        Row &q = RW[r];
        V s = VL(cs[q.kind][q.slot]);
        if (q.rep && kb > 1) {
          for (int y = 0; y < 1 << kb; y += 4) {
            V a[3], g = VL(E1 + q.I + y);
            int hv = 0;
            for (u32 i = tp[r]; i < tp[r + 1]; i++) {
              TE &e = te[i];
              int j = e.j & 3;
              if (!(hv >> j & 1)) hv |= 1 << j, a[j] = vm(g, bc(cs[q.kind][q.slot][j]));
              V x = e.c == 1 ? a[j] : vm(a[j], bc(e.ec));
              long t = (e.j >> 2) * NP_;
              F *p = P + e.o + t * y;
              p[0] ^= _mm512_castsi512_si128(x);
              p[t] ^= _mm512_extracti32x4_epi32(x, 1);
              p[2 * t] ^= _mm512_extracti32x4_epi32(x, 2);
              p[3 * t] ^= _mm512_extracti32x4_epi32(x, 3);
            }
          }
        } else
          for (int y = 0; y < (q.rep ? 1 << kb : 1); y++) {
            V a = q.kind > 2 ? s : vm(s, bc(E1[q.I + y]));
            for (u32 i = tp[r]; i < tp[r + 1]; i++) {
              TE &e = te[i];
              F x = ((F *)&a)[e.j & 3];
              P[e.o + (e.j >> 2) * y * NP_] ^= e.c == 1 ? x : fm(x, e.ec);
            }
          }
      }
    }
  }
  // The constant slot's weight moves into v.
  v ^= P[Cn * NP_];
  // words, columns, Frobenius
  F *Q = KQ[2], Rw[256], ee[128], ga[128], qo[128], s[128];
  SS F fz_[65536] __attribute__((aligned(64))), bz[65536] __attribute__((aligned(64))), Ap[1024], ta_[4096], DD[32768],
      es[8192], dx[8192];
  SS LM lm;
// Step (3): gather, for each word of the virtual table, its 64 bit values into QT and its bit weights into PT.
#pragma omp parallel for schedule(dynamic)
  for (int k = IO0; k < NWD; k++)
    if (k >= CW0)
      foldall(A4 + 64 * (k - CW0), WT + 65 * k, 65 * NWD, EO, GP);
    else if (k < 71 && vwd(k) < 64)
      foldall(QT + 64 * vwd(k), WT + 65 * k, 65 * NWD, EO, GP), memcpy(PT + 64 * vwd(k), &w[4096 + 64 * k], 1024);
  for (int i = 0; i < 64 * NCW; i++) {
    int p = PI_[i], o = i + (i >= 64 * IO0) * 64 * 84;
    QT[o] = p < 0 ? F0 : A4[p];
    PT[o] = uf(p < 0 ? 0 : w[4096 + 64 * CW0 + p]);
  }
  for (F *p : {PT, QT}) memset(p + 4096, 0, 65536);
  memcpy(PT + 64 * 63, TH, 1024);
  // Row 63 gathers the weights P on the bits of the slots themselves.
  {
    V a[16] = {};
    u64 M[16] __attribute__((aligned(64)));
    E t[8];
    for (long i = 0; i < Cn * NP_; i += 8) {
      V z = VL(P + i) | VL(P + i + 4);
      if (_mm512_test_epi64_mask(z, z)) m8r(M, P + i), bit8(a, VL(WI + i), M);
    }
    pl2e(t, a);
    e2f(QT + 64 * 63, t, 8);
  }
  // The bits in RB add to their words' rows; the bits in BT get rows 68 + z of their own.
  {
    for (auto &q : RB) {
      F t = F0, e = E1[q[0]] & _mm_set1_epi64x(-WI[ca(q[3])]);
      for (u64 d = q[2]; d; d &= d - 1)
        t ^= PT[64 * q[1] + __builtin_ctzll(d)], QT[64 * q[1] + __builtin_ctzll(d)] ^= e;
      P[ca(q[3])] ^= fm(t, E1[q[0]]);
    }
    for (auto &b : BT) {
      V *a = (V *)(QT + 64 * (68 + b[5])), t = bc(P[ca(b[3])]);
      u64 x = WI[ca(b[4])], k[2] = {_pdep_u64(x, 0x5555555555555555) * 3, _pdep_u64(x >> 32, 0x5555555555555555) * 3};
      U_ for (int i = 0; i < 16; i++)
        a[i] = _mm512_mask_xor_epi64(a[i], ((u8 *)k)[i], a[i], t);
    }
    for (int i = 0; i < 60; i++) PT[64 * 68 + 65 * i] = F1;
  } // row 68 + z views bit z of a cell
  // Eight rounds H on the word index u.
  if (!rR(QT, PT, 64, 8, 64 * 247, xx, xi)) return 0;
  // Substitute slots for words: the constants CN go into v, and the word weights Rw go onto the slot weights P.
  mono(Rw, xx, 8);
  memcpy(ee, PT, 1024);
  lm_make(&lm, PT);
  for (auto &q : CN) v ^= fm(fm(E1[q[0]], Rw[q[1]]), l8(&lm, q[2]));
  for (long i = 0; i < Cn * NP_; i += 4) {
    V z = VL(P + i);
    if (_mm512_test_epi64_mask(z, z)) VS(P + i, vm(z, bc(Rw[63])));
  }
  for (auto &b : BT) P[ca(b[4])] ^= fm(Rw[68 + b[5]], P[ca(b[3])]);
  for (auto &q : RQ[1]) {
    F *p = P + q.col * NP_ + q.row;
    VS(p, VL(p) ^ vm(bc(E1[q.I]), VL(Rw + q.vw)));
  }
  for (auto &q : RQ[0]) P[q.col * NP_ + q.row] ^= fm(E1[q.I], Rw[q.vw]);
  // Map each slot's bit weights onto its symbol in K (Q), then run rounds H on a slot's place in its row.
  for (int y = 0; y < 8; y++) m8(ee + 8 * y, MA + 2 * y, MA + 2 * y + 1);
#pragma omp parallel for
  for (long a = 0; a < Cn * NP_; a += 32) {
    V t[4];
    E S[4];
    U_ for (int i = 0; i < 4; i++)
      t[i] = PB(VL(WI + a + 8 * i));
    U_ for (int i = 0; i < 4; i++)
      S[i] = apl<8>((u64 *)(t + i), MA);
    e2f(Q + a, S, 4);
  }
  if (!rR(Q, P, NP_, CB_, Cn * NP_, xx, xi)) return 0;
  memcpy(Ap, P, 16 * NP_);
  mono(ta_, xx, CB_ - 1);
  for (int i = 0; i < 64; i++) ee[64 + i] = fm(ee[i], xx[CB_ - 1]);
  // Sum the remaining weighted slots over all columns into the 16 elements s.
  {
    u64 *M = (u64 *)MW_;
    E t[16];
    for (int i = 0; i < NP_; i += 8) m8r(M + 2 * i, Ap + i);
    memset(t, 0, sizeof t);
#pragma omp parallel
    {
      Ac z[16] = {};
      E u[8];
#pragma omp for
      for (int a = 0; a < Cn; a++) {
        V x[16] = {};
        for (int i = 0; i < NP_; i += 8) bit8(x, VL(WI + a * NP_ + i), M + 2 * i);
        pl2e(u, x);
        for (int i = 0; i < 8; i++) mac(z + a % 2 * 8 + i, u[i], eb(ta_[a / 2]));
      }
#pragma omp critical
      for (int i = 0; i < 16; i++) t[i] = ex(t[i], red(z[i]));
    }
    e2f(s, t, 16);
  }
  for (int o = 0; o < 128; o++) qo[o] = fm(ga[o] = fdot(ee, FD[o], 128), fdot(s, FB[o], 128));
  // Rounds S_64, ..., S_1: send ε, grinding gb(1) bits, and draw b≠0.
  // Then v gains ε^(h)+bε, and the terms fold.
  for (int h = 64; h; h /= 2) {
    F t = F0;
    for (int o = h; o < 2 * h; o++) t ^= qo[o] = fsn(qo[o], 128 - h);
    m[0] = t;
    ST(m, 16, gb(1));
    F x = ee[h] = CI(0);
    if (fz(x)) return 0;
    v ^= fsn(m[0], h) ^ fm(x, m[0]);
    axpy(qo, x, qo + h, h);
  }
  // Write the public weights on the symbols into WB, and encode them as MB.
  s[0] = F1;
  for (int o = 1; o < 128; o++) s[o] = fm(s[o & o - 1], fsn(ee[o & -o], o)), ga[o] = fsn(fm(ga[o], s[o]), 128 - o);
  for (int i = 0; i < 128; i++) qo[i] = cm<16>(&cI, fdot(ga, FX[i], 128));
  for (int y = 0; y < 16; y++) m8(qo + 8 * y, MA + 2 * y, MA + 2 * y + 1);
#pragma omp parallel for
  for (int a = 0; a < nS; a++) {
    E t[128];
    for (int i = 0; 8 * i < RD; i++) {
      E u = em(f2e(Ap + 8 * i), eb(ta_[a]));
      t[i] = {PB(u.l), PB(u.h)};
    }
    for (int i = 0; 8 * i < RD; i++) {
      E u = apl<16>((u64 *)(t + i), MA);
      int k = RD - 8 * i < 8 ? (1 << RD - 8 * i) - 1 : 255;
      _mm512_mask_storeu_epi64(WB + 2 * a * NP_ + 8 * i, k, u.l);
      _mm512_mask_storeu_epi64(WB + (2 * a + 1) * NP_ + 8 * i, k, u.h);
    }
  }
  msg(MB, WB, 1);
  // Fold: h = Σ B̂ f, of degree below 8J. The prover checks that λ0(h) = v.
  int mh = 0;
  while (1 << mh < NH) mh++;
  prods(es, MP, 4 * J_ + 1, MB, 4 * J_, MU * MW, mh);
  ifft(es, mh, 0);
  F dh = v ^ fdot(es, (F *)LA0, NH);
  if (!cheat && !fz(dh)) {
    puts("running claim differs");
    return 0;
  }
  SS F es0[520];
  memcpy(es0, es, 16 * NH);
  if (XF & 1) {
    F z = lm_ap(&CWI, dh);
    for (int e = 0; e < 4 * J_; e++)
      for (int j : CV[0][e])
        if (j / 4 == J_ - 1) es[e] ^= sv(((u32 *)&z)[j % 4]);
  }
  // Send h, grinding gz() bits, and draw ζ, refusing ζ in L.
  for (int a = 0; a < NH; a++) g2[a] = cm<16>(&cI, es[a])[0];
  ST(g2, 4 * NH, gz());
  F ze = CI(0), yq[256] = {}, de[256] = {}, dy[256];
  if (fe(ze, fsn(ze, 64))) return 0;
  dx[0] = F1;
  for (int a = 1; a < NH; a++) dx[a] = fm(dx[a & a - 1], sk(__builtin_ctz(a), ze));
  if (!mg) atz(fz_, MP, dx);
  atz(bz, MB, dx);
  auto rr = [&](F *o, F *t) {
    ifft(t, mb + 1, 0);
    for (int a = 0; a < MU; a++) o[a] = t[a] ^ fm(ze, t[MU + a]);
  };
  {
    V z[256][3] = {};
#pragma omp parallel for
    for (int i = 4; i < NS; i += 4) {
      V *p = (V *)(bz + 2 * MU * i), *f = (V *)(fz_ + 2 * MU * i);
      for (int b = 1; b < MU; b *= 2)
        for (int a = 0; a < MU; a++)
          if (!(a & b)) {
            V t = p[a];
            p[a] ^= p[a + b];
            p[a + b] = t;
          }
      for (V *q : {p, f})
        if (q == p || !mg) memcpy(q + MU, q, 64 * MU), fft4(q, mb, 0), fft4(q + MU, mb, MU);
    }
    for (int i = 4; i < NS * !mg; i += 4)
      for (int a = 0; a < 2 * MU; a++)
        MACV(z[a][0], z[a][1], z[a][2], ((V *)(bz + 2 * MU * i))[a], ((V *)(fz_ + 2 * MU * i))[a]);
    for (int a = 0; a < 2 * MU; a++) yq[a] = vh(rd(z[a][0], z[a][1], z[a][2]));
  }
  rr(yq, yq);
  F hz = fdot(es, dx, NH), hzt = XF ? fdot(es0, dx, NH) : hz;
  if (!mg) yq[MU - 1] = hz;
  if (XF & 2) yq[MU - 1] = hz ^ hzt;
  if (!mg) ST(yq, 16 * MU - 16, gp);
  // Squeeze γ: gm weights the samples' quotients, and de the final claim's.
  sqz((u64 *)gm, 2 * (rho + MU), 14);
  memcpy(de, gm + rho, 16 * MU);
  memset(gm + rho, 0, 128);
  fft(de, mb + 1, 0);
  memset(yq + MU, 0, 16 * MU);
  fft(yq, mb + 1, 0);
  for (int a = 0; a < 2 * MU; a++) yq[a] = fm(yq[a], de[a]);
  rr(dy, yq);
  ivs(dx, mm - mb, ze, m);
  {
    F z[4], t[128];
    for (int a = 0; a < 4; a++) {
      m[a] = F1;
      for (int i = 1; i < 4; i++) m[a] = fm(m[a], WF[a] ^ (z[i] = fsn(ze, 32 * i)));
    }
    ifft(m, 2, 0);
    for (int i = 0; i < 512; i++) ((u32 *)t)[i] = lm_ap(&CWI, fm(m[i % 4], uf((K)1 << i / 4)))[0];
    lm_make(&lm, t);
    cm_make(EC + 1, &lm);
    for (int i = 1; i < 4; i++) {
      ivs(QT, mm - mb, z[i], m);
      for (int x = 0; x < n2 >> mb; x++) E1[x] = fm(QT[x], (i > 1 ? E1 : dx)[x]);
    }
  } // c_i = chunk 0 of D_i M(Y)/(Y + ze), over F
  memset(HB[1], 0, 32 * MU * MW);
#pragma omp parallel for
  for (int i = 4; i < NS; i += 4) {
    V *p = (V *)(bz + 2 * MU * i);
    for (int a = 0; a < 2 * MU; a++) p[a] = vm(p[a], bc(de[a]));
    ifft4(p, mb + 1, 0);
    for (int a = 0; a < MU; a++) {
      p[a] ^= vm(p[MU + a], bc(ze));
      for (int u = 0; u < 4; u++) {
        F z = cm<16>(EC + 1, DD[MU * (i + u) + a] = ((F *)(p + a))[u]);
        u8 *o = (u8 *)(HB[1] + a * MW + i / 8 * 4) + i % 8 + u;
        for (int y = 0; y < 16; y++) o[y / 4 * 8 * MU * MW + y % 4 * 8] = ((u8 *)&z)[y];
      }
    }
  }
  // Compute ẑ: m_ζ(σ) times γ of the quotients, summed over rows and samples, then as coefficients in g2.
  prods(es, MP, KE, HB[1], 4 * MU, MW, mm);
  for (int x = 0; x < n2 * !mg; x += MU) {
    memcpy(PT, dy, 16 * MU);
    fft(PT, mb, x);
    for (int a = 0; a < MU; a += 4)
      VS(es + x + a, vm(VL(es + x + a), bc(E1[x >> mb])) ^ vm(VL(PT + a), bc(dx[x >> mb])));
  }
  pw0(gm);
  {
    V *z = (V *)PT;
    memset(z, 0, 64 * n2);
    for (int j = 0; j < rho; j++) yv[j] = _mm512_zextsi128_si512(fm(gm[j], yj[j]));
#pragma omp parallel for
    for (int j = 0; j < cyo[cyn]; j++)
      for (int g = 0; g < NG; g++) WG[2048 * g + j] = ap[j], ap[j] = vm(ap[j], a4_[j]);
#pragma omp parallel for schedule(dynamic)
    for (int g = 0; g <= NG; g++) {
      V *t = BUF + 16640L * omp_get_thread_num(), *r = t + 4096, *f = FV + (g << mm);
      if (g == NG) {
        cy_fw(z, yv, t);
        continue;
      }
      memset(r, 0, 64 * n2);
      cy_fw(r, WG + 2048 * g, t);
      for (int x = 0; x < n2; x++) f[x] = vm(r[x], f[x]);
    }
#pragma omp parallel for
    for (int x = 0; x < n2; x++)
      for (int g = 0; g < NG; g++) z[x] ^= FV[(g << mm) + x];
    if (mg) finvn(E1, n2 >> mb);
    for (int x = 0; x < n2 && cheat == 13; x++) z[x][0] ^= 1;
    for (int x = 0; x < n2; x++) es[x] ^= mg ? fm(vh(z[x]), E1[x >> mb]) : vh(z[x]);
    if (XF & 2)
      for (int x = 0; x < n2; x += MU) {
        F t[128];
        memcpy(t, dy, 16 * MU);
        fft(t, mb, x);
        for (int a = 0; a < MU; a++) es[x + a] ^= fm(t[a], fm(dx[x >> mb], E1[x >> mb]));
      }
    ifft(es, mm, 0);
    for (int a = 0; a < K2; a++) g2[a] = cm<16>(&cI, es[a])[0];
  }
  if (cheat && OT) g2[K2 - 1] = 0;
  if (cheat == 11) g2[ch1] ^= 1;
  // Commit ẑ in tree B, or absorb it when there is no second table. Grind for the positions.
  if (OT ? !step(g2, 4 * K2, gq + 64, 1) : !l2_com(1, g2, K2 / 4, gq + 64 * !!UP_)) return 0;
  // Draw the q positions x_s, and open those columns with their Merkle paths.
  u32 xs[32] = {};
  SS u64 col[32][520], pa[32][200];
  for (int s = 0; s < tq; s++) xs[s] = xpos(CO, s);
#pragma omp parallel for
  for (int a = 0; a < tq; a += 4) {
    u64 *t = MT_ + 1024L * MW * omp_get_thread_num();
    open4(xs + a, t);
    for (int s = a; s < a + 4 && s < tq; s++) openc(xs[s], sdep(s), col[s], pa[s], t + 64 * (s - a) * MW);
  }
  for (int s = 0; s < tq; s++) {
    u8 *q = wp;
    for (int i = 0; i < MW; i++) {
      int n = std::min(8, NS - i / 4 * 8);
      memcpy(q, col[s] + i, n);
      q += n;
    }
    memcpy(q, pa[s], qlen(s) - 4 * NS), wp += qlen(s);
  }
  if (UP_) memcpy(wp, TR[dd], 32 * mt), wp += 32 * mt;
  SS F CC[32][1024];
  // At each position, the terms of the claim at ζ (CC) and of dy (m).
  for (int s = 0; s < tq; s++) {
    es[0] = finv(ze ^ om(xs[s] >> mb));
    for (int i = 1; i < MU; i++) es[i] = fm(es[i & i - 1], om(xs[s] >> __builtin_ctz(i)));
    for (int i = 0; i < 1 << 2 * nh; i++) CC[s][i] = i < NS ? fdot(es, DD + MU * i, MU) : F0;
    m[s] = XF && mg && !(XF & 4) ? F0 : fdot(es, dy, MU);
  }
  if (cheat / 2 == 6)
    for (int s = 0; s < tq; s++) {
      es[0] = F1;
      hz_[s] = F0;
      for (int a = 0; a < K2; a++)
        hz_[s] ^= fm(es[a] = a ? fm(es[a & a - 1], om(xs[s] >> __builtin_ctz(a))) : F1, sv(g2[a]));
      if (mg) hz_[s] = fm(hz_[s], finv(nrm(ze ^ om(xs[s] >> mb))));
      F t = F0;
      for (int j = 0; j < rho * !OT; j++) t ^= fm(fm(gm[j], yj[j]), finv(sw[2 * j] ^ om(xs[s])));
      hz_[s] ^= sv(lm_ap(&CWI, t)[0]);
    }
  if (!helper(col, xs, sw, gm, yj, CC, m, 0, PT, QT)) return 0;
  if (mg && !rinv(de, ze)) return 0;
  if (XF & 16) {
    F t = fm(hz, finv(hzt));
    for (int i = 0; i < MU; i++) de[i] = fm(de[i], t);
    memcpy(wp - 16 * MU, de, 16 * MU);
  }
  // Open the second table, and check the record's length.
  if (!OT && !l2_fin(xs, sw, gm, yj, g2, m, de, ze, hz)) return 0;
  if (wp - out != reclen()) abort();
  return 1;
}
// Sets the constant slot to 1.
static void cst() { WI[Cn * NP_] = 1; }
// Zeroes the resident pages of every arena and a megabyte of each thread's stack, then restores the constant slot.
static void wipe() {
  static vector<u8> m;
  for (int i = 0; i <= na_; i++) {
    u8 *a = AR_[i][0], *e = AR_[i][1], *p = a - (u64)a % 4096;
    long n = (e - p + 4095) / 4096;
    m.resize(n);
    if (mincore(p, e - p, &m[0])) abort(); // resident pages of the arena and of SS, stacks
#pragma omp parallel
    {
      if (!i) {
        u8 b[1 << 20];
        memset(b, 0, 1 << 20);
        asm volatile("" ::"r"(b) : "memory");
      }
#pragma omp for schedule(static, 64)
      for (long j = 0; j < n; j++)
        if (m[j] & 1) {
          u8 *x = std::max(a, p + 4096 * j);
          memset(x, 0, std::min(e, p + 4096 * j + 4096) - x);
        }
    }
  }
  cst();
}
long ck_open(const char *, const char *, long);
int ck_rel(u8 *, u8 *);
static long WL_;
// Up to three tries of prove, and of ck_rel when a wire length is set. A failed try clears rec and wire.
// The arena, the stacks and the variables declared SS are wiped after every try.
static int release(const u64 *w, u8 *rec, u8 *wire) {
  int ok = 0;
  for (why_ = try_ = 0; try_ < 3 && !ok && !why_; try_++) {
    if (!(ok = prove(w, rec) && (!WL_ || ck_rel(rec, wire)))) memset(rec, 0, reclen() + 4096), memset(wire, 0, WL_);
    wipe();
  }
  try_ = 0;
  return ok;
} // nothing leaves unless V accepts it; unused slots hold the number of the try
// Builds the prover's tables: Frobenius images, slot-to-K matrices, the masks UM and UQ, the entry list te.
// Also allocates the buffers.
static void init() {
  fq_init();
  f_init();
  consts();
  pk_init();
  file_init();
  ng = (NB + 63) / 64;
  EO = (ng + 7) / 8;
  NP_ = 2 * MW;
  int NN = 1 << NI, kc = K1 + 640;
  F q[128];
  for (int i = 0; i < 128; i++) {
    F a = uf(cellw(i)), b = uf(DU[i]), d = uf((K)1 << i);
    for (int o = 0; o < 128; o++) FB[o][i] = a, FD[o][i] = b, FX[i][-o & 127] = d, a = fs(a), b = fs(b), d = fs(d);
  }
  for (int u = 0; u < 8; u++) {
    for (int i = 0; i < 64; i++) q[i] = uf(km(KA[i / 8 % 4], BS[u % 4 * 8 + i % 8]));
    mkm(MC[u / 4] + u % 4 * 16, q);
  }
  for (int c = 0; c < 32; c++)
    for (int j = 0; j < 16; j++) {
      u8 z[8];
      for (int k = 0; k < 8; k++) z[k] = lm_ap(&CWI, uf(km(BS[c], BS[8 * (j + j / 4 & 3) + k])))[0] >> 8 * (j & 3);
      GB_[c][j] = mat_cols(z);
    }
  for (int i = 0; i < 128; i++) q[i] = uf(km(TH[i % 64], 1 + i / 64));
  lm_make(EJ, q);
  UM = (u8 *)calloc(1, 176L * NN);
  UQ = (u8 *)calloc(1, NN);
  for (auto &r : RW)
    for (auto &e : r.e)
      for (int j = 0; j < 3; j++)
        if (e.f[j])
          for (int y = 0; y < (r.rep ? 1 << kb : 1); y++) UM[44 * (r.kind * NN + r.I + y) + r.slot] |= 1 << j;
  nR = NB;
  for (int i = 0; i < 3 * NB; i++) UM[44 * (2 * NN + i / 3) + 36 + i % 3] = 7;
  for (int i = 0; i < 44 * NN; i++) {
    int a = UM[i], b = UM[44 * NN + i];
    if (a & 4 && b & 6 || a & 6 && b & 4) UQ[i / 44] |= 1 << (i % 44 < 32 ? i % 44 / 8 : i % 44 - 28);
  }
  for (u8 x : UN) nun |= x;
  tp.push_back(0);
  for (auto &r : RW) {
    for (auto &e : r.e)
      for (int j = 0; j < 3; j++)
        if (e.f[j]) te.push_back({e.blk * NP_ + e.wd, j + 4u * e.sh, e.f[j], uf(ek(e.f[j]))});
    tp.push_back(te.size());
    nR = std::max(nR, r.I + (r.rep ? 1 << kb : 1));
  }
  MS = (u64 *)big(2048L * NN);
  CK_ = (u64 *)big(2048L * NN);
  C0 = (u64 *)calloc(1, 2048L * NN);
  for (u64 i = 0; i < 64 * NCW; i++)
    if (PI_[i] >= 0) {
      u64 p = PI_[i];
      if (i % 64 == 0 || PI_[i - 1] > p || PI_[i - 1] / 64 != p / 64) PX.push_back({p / 64, i / 64, 0, i % 64});
      PX.back()[2] |= 1ull << p % 64;
    }
  for (auto &q : CN) C0[256 * q[0] + q[1]] = q[2];
  for (u64 **p : {&IN_, &MB}) *p = (u64 *)big(8L * MW * kc);
  for (u64 *&p : HB) p = (u64 *)big(std::max(32L * MU * MW, 64L * omp_get_max_threads() << mm));
  FV = (V *)big(8L * (MW + 4) << mm);
  g_init();
  for (u32 i = 0; i < RF.size(); i++) {
    Rf *q = &RF[i];
    int o = i + 3 < RF.size();
    for (int y = 1; y < 4 && o; y++)
      o = q[y].I == q->I && q[y].col == q->col && q[y].vw == q->vw + y && q[y].row == q->row + y;
    RQ[o].push_back(*q);
    i += 3 * o;
  }
  MP = (u64 *)big(8L * MW * kc);
  MT_ = (u64 *)big(16L * MW * kc * omp_get_max_threads());
  TB = (V *)big(4 * 798720L * EO);
  WT = (V *)big(4160L * EO * NWD);
  GP = (V *)big(1 << 20);
  BUF = (V *)big(16640L * 64 * omp_get_max_threads());
  GAM = (E *)big(128 * 793 * EO);
  {
    u64 *p = (u64 *)big(npts + 65536);
    for (int h = SL0; h <= dd + 1; h++) TR[h] = p, p += (4L * npts >> h) + 256 & ~7;
  }
  GV = (u64(*)[44][3])big(4224L * NN);
  QQ = (u64(*)[8][2])big(128L * NN);
  for (u64 **p : {&WI, &WB}) *p = (u64 *)big(8L * (VC + 4) * NP_);
  cst();
  for (F **p : {&GA, &GC}) *p = (F *)big(32L * NN + 256);
  for (F **p : {KP + 1, KQ + 1}) *p = (F *)big(1024L * NN + 4096);
  for (F **p : {KP + 2, KQ + 2}) *p = (F *)big(16L * (VC + 4) * NP_);
  for (F **p : {KP, KQ}) *p = (F *)big(3 * 65536L * 8 * EO);
  E1 = (F *)big(16 * 16384);
  PT = (F *)big(2 << 20);
  QT = (F *)big(2 << 20);
  MA = (V *)big(65536);
  MW_ = (V *)big(1024 * NWD);
  if (!OT) l2_init();
}
#include "prover_main.h"
