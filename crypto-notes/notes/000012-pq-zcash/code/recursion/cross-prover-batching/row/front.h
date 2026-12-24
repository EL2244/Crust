// front.h: admission and the front end of the batch proof for row proofs (Section E). It ends in a claim <Uin,Sin> + <Uout,Sout> = v for the calls stage.
#include "check.h"
enum { NCP = 64 * CH, NODES = RT * RDEP, NCOL = 128 * RG,      // the entries e of Wt and Dt: columns, then the rest; V_ is the place in the index that the sumcheck binds
       E_MSG = 0, E_P = 768, E_A = 1280, E_B = 1664, E_RD = 2048, E_PATH = 2432, E_UNIT = 2624, NREST = 2632, NENT = NCOL + NREST,
       V_MSG = 8192, V_P = V_MSG + 1024, V_A = V_P + 512, V_B = V_A + 512, V_RD = V_B + 512, V_PATH = V_RD + 512, V_UNIT = V_PATH + 256, EB = 14, NPHI = 4 * NCALL + 1024 };
static int LN, n, real, ablate, lie;      // tests: ablate 1 points, 2 (V0), 4 paths, 8 fixed constraints, 16 and 32 the ends of the two sumchecks, 64 Coins,
// 256 k one class of fixed constraints (OFF below); lie: how far the aggregator carries a false claim
static Kept *store, **kept; static V *IN, *OUT; static F *Sin, *Sout, *Uin, *Uout, XP[128]; static E *TW, *TD, (*PD)[25];
static struct { F r0[16], lam[RT], nu[NODES], nw[4]; } ch; static F v0w, rA[24], mu, rw[16], rho[EB], *eq0, *eqA, eqe[1 << EB], eqg[64], tA[32], tB[32], tR[32];
static double lap[16], lap0;
#define LAP(i) { double t_ = now(); lap[i] += t_ - lap0; lap0 = t_; }
void pc_params(u32*);
static void front_init(int ln, int prover) { LN = ln; n = 1 << ln; check_init(); sb_init(ln); pc_init(ln); for (int i = 0; i < 128; i++) XP[i] = xp(i); eq0 = big(16 * n); eqA = big(16 * n);
  if (!prover) return; size_t s = (size_t)NCP * 25600; Sin = big(s); Sout = big(s); Uin = big(s); Uout = big(s); store = big(sizeof(Kept) * n); kept = calloc(n, 8);
  IN = big((size_t)n * NCP * 200 + 65536); OUT = big((size_t)n * NCP * 200 + 65536); TW = big((size_t)n * NENT * 4); TD = big((size_t)n * NENT * 4); PD = big(sizeof *PD * n);
  V A[25] = {0}; kp8(A, HR); for (int g = 0; g < n / 8; g++) for (int c = NCALL; c < NCP; c++) memcpy(OUT + ((size_t)g * NCP + c) * 25, A, 1600); }
// Admission is Coins and Check. Refused proofs are dropped, and the batch is padded with copies of its first proof. Returns the number of submissions read.
static int admit(const u8* wires, int m, u8* rec) { int next = 0; real = 0; Chal c;
  for (int g = 0; g < n / 8; g++) { Kept** k = kept + 8 * g; int open = 255, pad = 0;
    while (open) { for (int i = 0; i < 8; i++) if (open >> i & 1) { k[i] = 0;
        while (!k[i] && next < m) { const u8* w = wires + (size_t)RWIRE * next++; int ok = coins(w, &c); LAP(0) ok = ok && !check_algebra(w, &c, store + 8 * g + i); LAP(1) if (ok) k[i] = store + 8 * g + i; }
        if (!k[i]) pad |= 1 << i; }
      // with no submissions left, close the gaps, so that the real proofs come first
      if (pad) { int j = 0; for (int i = 0; i < 8; i++) if (!(pad >> i & 1)) k[j++] = k[i]; if (!j && !g) return -1; pad = 255 << j & 255; for (int i = j; i < 8; i++) k[i] = kept[0]; }
      open = check_hashes(k, IN + (size_t)g * NCP * 25, OUT + (size_t)g * NCP * 25); LAP(2) }
    real += 8 - __builtin_popcount(pad); }
  for (int i = 0; i < real; i++) memcpy(rec + REC * i, kept[i]->wire, REC); _mm_sfence(); return next; }
static void start(Tr* t, const u8* rec) { u32 h[96] = {0x726f77, n, real, HR, NCALL, K_NODE, K_TOP, K_G, K_P, K_Z, K_CHAIN, V_P, V_A, V_B, V_RD, V_PATH, V_UNIT, NPHI}; pc_params(h + 32); tr_pub(t, h, sizeof h); tr_pub(t, row_id, 32); tr_pub(t, rec, (size_t)real * REC); }
static void first_challenge(Tr* t) { tr_xof(t, 4, (F*)&ch, sizeof ch / 16); v0w = ablate & 2 ? F0 : F1; if (ablate & 1) memset(ch.lam, 0, sizeof ch.lam); if (ablate & 4) memset(ch.nu, 0, sizeof ch.nu); eqt(ch.r0, LN, eq0); }
static F cubic(F v, const F* m, F x) { return fx(m[0], fm(x, fx(fx(v, fx(m[1], m[2])), fm(x, fx(m[1], fm(x, m[2])))))); }
static F quadratic(F v, const F* m, F x) { return fx(m[0], fm(x, fx(fx(v, m[1]), fm(x, m[1])))); }
// After the cubic sumcheck: the weights of z's components in the two sent values, and the part of the second that comes from the factors 1
static F after_products(void) { F ones = F0; eqt(rA, LN, eqA); eqt(rA + LN, 6, eqg); memset(tA, 0, 512); memset(tB, 0, 512);
  for (int g = 0; g < GATES; g++) tA[CI_(READ_A(g))] = fx(tA[CI_(READ_A(g))], eqg[g]), tA[CI_(g)] = fx(tA[CI_(g)], eqg[32 + g]), tB[CI_(READ_B(g))] = eqg[g], ones = fx(ones, eqg[32 + g]);
  for (int u = 0; u < 16; u++) tR[u] = F0, tR[16 + u] = TRM >> u & 1 ? F1 : F0; return ones; }
// Matrices that embed a block of symbols in F, with a factor for each point
static void point_maps(V (*M)[16], const F* f) { for (int p = 0; p < 2; p++) { V* a = M[p]; for (int s = 0; s < 8; s++) { E e = em(load8(TB + 8 * p), eb(f[s])); a[s] = TRN(_mm512_permutexvar_epi8(PMR, e.l)); a[8 + s] = TRN(_mm512_permutexvar_epi8(PMR, e.h)); } t8(a); t8(a + 8); } }
AI E over_points(const Sym* x, V (*M)[2][16]) { V a[16]; U_ for (int o = 0; o < 16; o++) a[o] = vx(vx3(AF(x[0].l, M[0][0][o]), AF(x[0].h, M[0][1][o]), AF(x[1].l, M[1][0][o])), AF(x[1].h, M[1][1][o])); return (E){PB(sum_words(a)), PB(sum_words(a + 8))}; }

// ---- weights on the bits of In and Out: as tables for the prover, or folded over the calls for the verifier
enum { S_E, S_A0, S_A1, S_B0, S_B1, S_R, S_K, S_LO, S_HI, KINDS };
static const F* fold_eq; static F acc_[2][KINDS][100], phi[NPHI]; static u8 goes_on[NCP];
AI const F* kind_table(int k) { return k == S_E || k == S_K ? TB : k == S_R ? tR + 16 : k == S_LO ? XP : k == S_HI ? XP + 64 : (k < S_B0 ? tA : tB) + 16 * (~k & 1); }
AI void put(int out, int call, int b, int kind, F w) {
  if (fold_eq) { F* a = &acc_[out][kind][b / 16]; *a = fx(*a, fm(w, fold_eq[call])); if (!out && goes_on[call]) a = &acc_[1][kind][b / 16], *a = fx(*a, fm(w, fold_eq[call - 1])); return; }
  F* u = (out ? Uout : Uin) + 1600 * call + b; const F* t = kind_table(kind); V x = BF(w); for (int i = 0; i < (kind < S_K ? 16 : 64); i += 4) VS(u + i, vx(VL(u + i), vm(x, VL(t + i)))); }
#define AT(c, o) 0, (c) + (o) / 136, (o) % 136 * 8      // byte o of the string that starts at call c
AI void word(int out, int call, int h, F w) { put(out, call, 128 * h, S_LO, w); put(out, call, 128 * h + 64, S_HI, w); }
// Returns the constants of the fixed constraints. stub: the fold of the stubs. mode 0: constants only.
static F bit_weights(const F* stub, int mode) { F v = F0, *p = phi;
  static const int str[4][2] = {{0, LEAF}, {K_G, 8 * GLEN}, {K_P, 16 * PLEN}, {K_Z, 6 * ZLEN}};
  if (mode && !fold_eq) memset(Uin, 0, (size_t)NCP * 25600), memset(Uout, 0, (size_t)NCP * 25600);
#define W_(x) if (mode) x
#define OFF(k) if (ablate >> 8 == (k)) *p = F0;      // 1 capacities, 2 padding, 3 top nodes, 4 id, 5 the link before, 6 rt, 7 a link's padding, 8 the stub
  for (int c = 0; c < NCALL; c++) for (int h = 0; h < 4; h++, p++) { OFF(1) W_(put(0, c, 1088 + 128 * h, S_LO, *p)); W_(put(0, c, 1152 + 128 * h, S_HI, *p)); }      // capacities
  for (int k = 0; k < RT + 3 + NODES + RT - 1; k++) { int node = k >= RT + 3, len = node ? 128 : str[k < RT ? 0 : k - RT + 1][1], c0 = node ? K_NODE + k - RT - 3 : k < RT ? k * BLK(LEAF) : str[k - RT + 1][0], c1 = c0 + BLK(len) - 1;
    int role = node ? (c0 < K_TOP ? H_NODE : H_TOP) : k < RT ? H_LEAF : H_G + k - RT; for (int c = c0 + 1; c <= c1; c++) goes_on[c] = 1;
    for (int l = len % 136 / 8; l < 17; l++, p++) { OFF(2) W_(put(0, c1, 64 * l, S_LO, *p)); v = fx(v, fm(*p, uf((l == len % 136 / 8 ? 0x1f00 | role : 0) | (l == 16 ? 1ULL << 63 : 0)))); } }      // padding
  for (int i = 0; i < RT - 1; i++) for (int h = 0; h < 8; h++, p++) { OFF(3) int ch_ = 2 * i + h / 4; W_(word(0, K_TOP + i, h, *p)); W_(word(1, ch_ < RT ? K_NODE + RDEP * ch_ + RDEP - 1 : K_TOP + ch_ - RT, h % 4, *p)); }
  for (int r = 0; r < 4; r++) { int c = K_CHAIN + r;
    for (int h = r ? 0 : 2; h < 8; h++, p++) { OFF(h >= 4 ? 6 : r ? 5 : 4) W_(word(0, c, h, *p)); if (h >= 4) { W_(word(1, (r == 0 ? K_G : r == 1 ? K_P : r == 2 ? K_Z : K_CHAIN) - 1, h - 4, *p)); } else if (r) { W_(word(1, c - 1, h, *p)); } else v = fx(v, fm(*p, ld(row_id + 16 * (h - 2)))); }
    OFF(7) W_(put(0, c, 1072, S_E, *p)); v = fx(v, fm(*p++, emb(CHAIN_PAD >> 48))); for (int h = 0; h < 2; h++, p++) { OFF(8) W_(word(1, c, h, *p)); v = fx(v, fm(*p, stub[2 * r + h])); } }
  if (p - phi > NPHI) abort(); if (!mode) return v; F unit = eqe[V_UNIT];
  for (int s = 0; s < RT; s++) { int c = s * BLK(LEAF); for (int i = 0; i < ROWS; i++) put(AT(c, 32 + 2 * i), S_E, fm(ch.lam[s], eqe[128 * (i >> 3) + 8 * s + (i & 7)])); put(AT(c, LEAF - 8), S_K, fm(ch.lam[s], unit)); }
  for (int i = 0; i < GLEN; i++) put(AT(K_G, 8 * i), S_K, eqe[V_MSG + i]);
  for (int i = 0; i < PLEN; i++) put(AT(K_P, 16 * i), S_LO, eqe[V_P + i]), put(AT(K_P, 16 * i + 8), S_HI, eqe[V_P + i]);
  for (int k = 0; k < 3; k++) for (int i = 0; i < ZLEN; i++) { put(AT(K_Z, 2 * (k * ZLEN + i)), S_E, fm(eqe[V_MSG + i], TB[64 + 16 * k]));
    if (k < 2 || i & 1) put(AT(K_Z, 2 * (k * ZLEN + i)), k == 2 ? S_R : S_A0 + 2 * k + (i & 1), eqe[V_A + 512 * k + i / 2]); }
  for (int k = 0; k < NODES; k++) for (int h = 0; h < 4; h++) { F x = fm(ch.nu[k], ch.nw[h]), a = fm(x, unit), b = fm(x, eqe[V_PATH + k]);
    word(0, K_NODE + k, h, fx(a, b)); word(0, K_NODE + k, 4 + h, b); word(1, k % RDEP ? K_NODE + k - 1 : (k / RDEP + 1) * BLK(LEAF) - 1, h, a); }
  if (!fold_eq) for (int c = 1; c < NCALL; c++) if (goes_on[c]) memcpy(Uout + 1600 * (c - 1), Uin + 1600 * c, 25600);
  return v; }
static F stub_fold[8];
static void fold_stubs(const u8* rec) { F* e = malloc(16 * n); eqt(rw, LN, e); V a = ZE, b = ZE; for (int i = 0; i < n; i++) { const u8* s = rec + REC * (i < real ? i : 0) + W_STUB; a = vx(a, vm(BF(e[i]), VL(s))); b = vx(b, vm(BF(e[i]), VL(s + 64))); } VS(stub_fold, a); VS(stub_fold + 4, b); free(e); }
static void fold_hook(const F* e, F* ui, F* uo) { fold_eq = e; memset(acc_, 0, sizeof acc_); bit_weights(stub_fold, 1); fold_eq = 0; memset(ui, 0, 25600); memset(uo, 0, 25600);
  for (int o = 0; o < 2; o++) for (int k = 0; k < KINDS; k++) for (int i = 0; i < 100; i += k < S_K ? 1 : 4) { F* u = (o ? uo : ui) + 16 * i; for (int j = 0; j < (k < S_K ? 16 : 64); j++) u[j] = fx(u[j], fm(acc_[o][k][i], kind_table(k)[j])); } }
static F join_fixed(Tr* t, const u8* rec, F d, int mode) { tr_xof(t, 0, phi, NPHI); if (ablate & 8) memset(phi, 0, sizeof phi); eqt(rho, EB, eqe); fold_stubs(rec); return fx(d, bit_weights(stub_fold, mode)); }
