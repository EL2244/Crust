// oracle_hooks.h: test hooks that log the committed columns, change them, and program calls of the hash. Empty outside -DHOOKS.
// LOG=file: the columns as hashed. ORACLE=file: the programmed calls, 25 words in and 25 out.
// KEEP=n,kind,aim: all but n columns are changed (kind 1: random, 2: another codeword); aim 1 programs the positions to kept columns.
// POLES=row,row,..: adds c M(sigma(X))/(X + x0) to each row, and programs the challenges that let the poles through. SIM=1: the simulator of Corollary 16(b).
#ifndef HOOKS
#define HK(...)
enum{sim};
#else
#define HK(...) __VA_ARGS__
#include "extractor.h"
#include <fcntl.h>
#include <unistd.h>
struct Pole { int row; F c, x, y; Poly rho; vector<u32> at; }; // y = sigma(x); rho: components of (sigma + y)/(X + x); at: the term at each point
static vector<Pole> poles; static vector<u8> junk; static vector<std::array<u64, 50>> prog; static u64 *logt, last_in[25], sim_x[8]; static int sim = !!getenv("SIM"), aim; static F sim_zeta;
static F Mof(F y) { F r = cantor(J_, y), s = cantor(4, r); for (int a = 0; a < 4; a++) s ^= fm(uf(MA_[a]), cantor(a, r)); return s; } // M(y)
static F pole_at(const Pole &p, F x) { return fm(fm(p.c, Mof(sk(mb, x))), finv(x ^ p.x)); }
static void hk_init() { if (char *s = getenv("LOG")) { int f = open(s, O_RDWR | O_CREAT | O_TRUNC, 0644); long n = 8L * MW * npts; if (ftruncate(f, n)) abort(); logt = (u64 *)mmap(0, n, 3, MAP_SHARED, f, 0); close(f); }
  if (char *s = getenv("SEED")) rs_ += atol(s); sim_zeta = _mm_set_epi64x(rnd(), rnd());
  if (char *s = getenv("KEEP")) { long n; int k; sscanf(s, "%ld,%d,%d", &n, &k, &aim); junk.assign(npts, k); while (n) { u8 &j = junk[rnd() % npts]; n -= !!j; j = 0; } }
  for (char *s = getenv("POLES"); s && *s; s += *s == ',') { u32 ix = (1 << 27) + rnd() % (1 << 27); Pole p = {(int)strtol(s, &s, 10), sym(rnd()), om(ix), om(ix >> mb), Poly(MU), vector<u32>(npts)};
    for (int t = 0; t < MU; t++) p.rho[t] = fm(p.y, finv(WF[t] ^ p.x)); ifft(&p.rho[0], mb, 0);
_Pragma("omp parallel for")
    for (u32 x = 0; x < npts; x++) p.at[x] = lm_ap(&CWI, pole_at(p, om(x)))[0];
    poles.push_back(p); } }
static u64 delta(u32 x, int w) { u64 d = 0; // change to word w of column x
  if (junk.size() && junk[x] == 1) { d = (x * 1024ull + w + 1) * 0x9e3779b97f4a7c15; d = (d ^ d >> 30) * 0xbf58476d1ce4e5b9; d = (d ^ d >> 27) * 0x94d049bb133111eb; d = (d ^ d >> 31) & (w < MW - 4 ? ~0ull : ~0ull >> 8 * (2 * MW - NS)); }
  if (junk.size() && junk[x] == 2 && !w) d = 1ull << 32; // row 4 plus the constant 1, which changes a slot
  for (auto &p : poles) if (p.row / 8 == w / 4) d ^= u64(p.at[x] >> 8 * (w % 4) & 255) << 8 * (p.row % 8);
  return d; }
static void hk_lanes(V *p, int w0, int nw, V x) { for (int l = 0; l < 8; l++) for (int w = 0; w < nw; w++) { p[w][l] ^= delta(x[l], w0 + w); if (logt) logt[x[l] * MW + w0 + w] = p[w][l]; } }
static void hk_block(u64 *t, u32 b) { for (int i = 0; i < 64 * MW; i++) t[i] ^= delta(b + i / MW, i % MW); }
static void program(const u64 *in, const u64 *out) { prog.push_back({}); memcpy(&prog.back()[0], in, 200); memcpy(&prog.back()[25], out, 200); }
static void program_step() { if (rk_mode < 2) program(last_in, CO), memcpy(rkc[rkn - 1], CO, 200); }
static void hk_done() { if (char *s = getenv("ORACLE")) { FILE *f = fopen(s, "wb"); fwrite(prog.data(), 400, prog.size(), f); fclose(f); printf("programmed calls %zu\n", prog.size()); } }
template<class A> static Poly solve(int eqs, int n, A f) { vector<Poly> M(eqs, Poly(n + 1)); for (int k = 0; k < eqs; k++) for (int i = 0; i <= n; i++) M[k][i] = f(k, i); // sum_i t_i f(k, i) = f(k, n) over F
  auto piv = echelon(M, n + 1); Poly t(n, F0); for (int k = 0; k < piv.size(); k++) if (piv[k] == n) abort(); else t[piv[k]] = M[k][n]; return t; }
static F shift_by(const Poly &t) { F r = F0; for (int a = 0; a < 4; a++) r ^= fm(t[a], uf(KA[a])); return r; }
static F weight(const Pole &p, F a) { F r = uf(KA[p.row % 4]); for (int e = p.row / 4; e--;) r = fm(r, a); return r; }
static void hk_subfield(F *sw) { u64 in[25] = {}, o[25]; memcpy(in, st, 32); in[TL] = TAG(4, 0); kf(in, o); sw[0] ^= fsn(sw[0], 64); memcpy(o, sw, 16); program(in, o); } // the first sample is moved into L
static void hk_answers(F *y, const F *sw) { for (auto &p : poles) for (int j = 0; j < rho; j++) y[j] ^= fm(weight(p, sw[2 * j + 1]), pole_at(p, sw[2 * j])); }
// the challenge of S_1 is moved so that the weights of each data row vanish on its pole, which keeps h a polynomial
static void hk_last_round(const F *ga, const F *xi, const F *Ap, const F *ta) { vector<std::array<F, 3>> W; F b = CI(0);
  for (auto &p : poles) if (p.row > 3 && p.row < RD) { W.push_back({F0, F0, cantor(J_, p.y)});
    for (int j = 0; j < J_; j++) { F d = F0; for (int i = 0; i < J_; i++) if (GI_[j] >> i & 1) d ^= cantor(i, p.y);
      for (int c = 0; c < MU; c++) for (int o = 0; o < 128; o++) { F t = F1; for (int u = o & ~1; u; u &= u - 1) t = fm(t, fsn(xi[__builtin_ctz(u)], u)); W.back()[o & 1] ^= fm(fm(p.rho[c], d), fsn(fm(fm(ga[o], t), fm(Ap[p.row], ta[c + MU * j])), 128 - o)); } } }
  if (W.empty()) return;
  auto phi = [&](int k, F x) { F r = F0; for (int a = 0; a < 4; a++) r ^= fm(coord(x, a), cantor(a, W[k][2])); return r; };
  CI(0) ^= shift_by(solve(W.size(), 4, [&](int k, int i) { return phi(k, i < 4 ? fm(uf(KA[i]), W[k][1]) : W[k][0] ^ fm(b, W[k][1])); })); program_step(); }
static void hk_h_values(F *h, int m, const u64 *B) { for (auto &p : poles) { Poly N(1 << m, F0); for (int e = 0; e < 4 * J_; e++) for (int c = 0; c < MU; c++) N[e] ^= fm(p.rho[c], sym(entry(B + (e * MU + c) * MW, p.row)));
    fft(&N[0], m, 0); for (int t = 0; t < 1 << m; t++) h[t] ^= fm(fm(p.c, Mof(WF[t])), fm(N[t], finv(WF[t] ^ p.y))); } }
// the simulator adds to h a multiple of the minimal polynomial of zeta that makes lambda_0(h) = v
static void hk_h_repair(F *h, int m, F v) { if (!sim) return; int n = NH - 4; vector<Poly> q(n, Poly(1 << m)); Poly l(n + 1);
  for (int e = 0; e < n; e++) { for (int t = 0; t < 1 << m; t++) { F z = cantor(e, WF[t]); for (int i = 0; i < 4; i++) z = fm(z, WF[t] ^ fsn(sim_zeta, 32 * i)); q[e][t] = z; } ifft(&q[e][0], m, 0); l[e] = fdot(&q[e][0], (F *)LA0, NH); }
  l[n] = v ^ fdot(h, (F *)LA0, NH); Poly t = solve(4, n, [&](int k, int i) { return coord(l[i], k); }); for (int e = 0; e < n; e++) add_scaled(h, t[e], &q[e][0], NH); }
static void hk_zeta() { if (sim) CI(0) = sim_zeta, program_step(); }
static void hk_components(F *f, F ze) { for (auto &p : poles) for (int c = 0; c < MU; c++) f[(p.row / 4 * 2 * MU + c) * 4 + p.row % 4] ^= fm(fm(p.c, Mof(ze)), fm(p.rho[c], finv(ze ^ p.y))); }
// gamma_0 is moved so that the projection cancels every pole; then the poles' share of the test row is added at the points 0 .. n - 1
static void hk_test_row(F *z, int n, F *gm, const F *sw, const F *D, F ze) { if (poles.empty()) return;
  auto Dx = [&](const Pole &p, F x) { F r = F0; for (int c = 0; c < MU; c++) r ^= fm(D[MU * p.row + c], cantor(c, x)); return fm(r, finv(sk(mb, x) ^ ze)); };
  auto term = [&](const Pole &p, int j, F x) { return fm(weight(p, sw[2 * j + 1]), finv(x ^ sw[2 * j])); };
  gm[0] ^= shift_by(solve(poles.size(), 4, [&](int k, int i) { Pole &p = poles[k]; F r = i < 4 ? fm(uf(KA[i]), term(p, 0, p.x)) : Dx(p, p.x); for (int j = 0; j < rho && i > 3; j++) r ^= fm(gm[j], term(p, j, p.x)); return coord(r, 0); }));
  u64 in[25] = {}, o[25]; memcpy(in, st, 32); in[TL] = TAG(12, 0); kf(in, o); memcpy(o, gm, 16); program(in, o);
  for (auto &p : poles) for (int x = 0; x < n; x++) { F v = pole_at(p, WF[x]); z[x] ^= fm(Dx(p, WF[x]), v); for (int j = 0; j < rho; j++) z[x] ^= fm(fm(gm[j], term(p, j, WF[x])), v ^ pole_at(p, sw[2 * j])); } }
static void hk_positions() { if (!aim) return; for (int s = 0; s < tq; s++) { u32 &f = ((u32 *)(CO + 6))[s], m = (1 << sdep(s)) - 1; do f = rnd(); while (junk[sbase(s) | f & m]); } program_step(); }
#endif
