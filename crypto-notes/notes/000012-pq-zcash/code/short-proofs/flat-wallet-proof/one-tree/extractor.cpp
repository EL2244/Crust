// extractor.cpp: the extractor of Corollary 3 for one tree. extractor circuit shape log view slots
// log: the columns that the prover hashed (LOG of prover_test). view: the verifier's challenges and the prover's messages (VIEW of verifier_test). slots: written if a fraction is read
extern "C"{
#include "field.h"
}
#include "layout.h"
#include "extractor.h"
int main(int c, char **a) {
  f_init(); consts(); load(a[1], a[2]); long n; const u64 *log = (u64 *)map_file(a[3], &n); if (n < 8L * MW * npts) return puts("short log"), 2;
  const F *e = (F *)map_file(a[4], &n), ze = e[0], *cx = e + 1, *an = cx + mb, *tn = an + 128, *pz0 = tn + 128, *de = pz0 + MU * (rp + 1), *dy = de + 2 * MU, *gm = dy + MU + tq, *yj = gm + rho, *sw = yj + rho, *Ap = sw + 2 * rho, *z = Ap + RD;
  Poly pz(pz0, de); pz[MU * rp + 2] = F1;
  Test T = {NS, K1, MU, {}, ze, claim_weights(NS, RD, mb, ze, cx, an, tn, &pz[0], de, Ap), from_cantor(dy, MU, cantor_polys(MU))};
  for (int j = 0; j < rho; j++) T.s.push_back({sw[2 * j], sw[2 * j + 1], yj[j], NS});
  auto ap = sample_powers(T); auto column = [&](u32 x) { Poly v(NS); for (int i = 0; i < NS; i++) v[i] = sym(entry(log + (long)x * MW, i)); return v; };
  vector<u8> ok(npts);
_Pragma("omp parallel for schedule(dynamic,256)")
  for (u32 x = 0; x < npts; x++) ok[x] = fe(coord(theta(T, gm, ap, x, mb, &column(x)[0]), 0), cantor_eval(z, K2, x));
  vector<u32> E; for (u32 x = 0; x < npts; x++) if (ok[x]) E.push_back(x);
  printf("test row agrees at %zu of %d columns, a %d; ", E.size(), npts, AS);
  if (getenv("ANY")) { E.resize(npts); for (u32 x = 0; x < npts; x++) E[x] = x; } // control: a columns, agreeing or not
  if (E.size() < AS) return puts("no set E"), 1;
  Poly x; vector<Poly> v; for (int i = 0; i < AS; i++) std::swap(E[i], E[i + rnd() % (E.size() - i)]), x.push_back(om(E[i])), v.push_back(column(E[i]));
  Fraction f = lowest_terms(T, x, v); printf("dim N(E) %d of %d, norm %d, deg p %d; ", f.m - f.rank, f.m, f.norm, deg(f.p));
  if (f.norm < 0 || f.norm > 3) return puts("no fraction of norm at most 3"), 1;
  auto A = read_array(f, MU, J_); FILE *o = fopen(a[5], "w"); int zero = 1; // lines: column << 10 | row, slot
  for (int i = 4; i < RD; i++) for (int s = 0; s < Cn / 2; s++) { F t = lm_ap(&CWI, A[i][s]); zero &= fz(t); for (int h = 0; h < 2; h++) fprintf(o, "%d %llu\n", 2 * s + h << 10 | i, (unsigned long long)t[h]); }
  fprintf(o, "%d 1\n", Cn << 10); fclose(o); puts(zero ? "slots read, all zero" : "slots read"); }
