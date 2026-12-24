// extractor.h: the extractor of Theorem 1 and the reader of Theorem 7, in plain polynomial arithmetic. Elements of F = GF(2^32) are held as elements of K.
// Needs field.h and a layout.h (CW, CWI, KA, om).
typedef vector<F> Poly; // monomial basis, constant term first
static F sym(u32 a) { return CW.t[0][a & 255] ^ CW.t[1][a >> 8 & 255] ^ CW.t[2][a >> 16 & 255] ^ CW.t[3][a >> 24]; }
static F coord(F a, int i) { F z = lm_ap(&CWI, a); return sym(((u32 *)&z)[i]); } // coordinate of beta_i; pr is coordinate 0
static u32 entry(const u64 *col, int i) { const u8 *q = (u8 *)col + i / 8 * 32 + i % 8; return q[0] | q[8] << 8 | q[16] << 16 | q[24] << 24; }
static F cantor(int e, F x) { F r = F1; for (; e; e >>= 1, x ^= fs(x)) if (e & 1) r = fm(r, x); return r; } // X_e(x)
static int deg(const Poly &a) { int d = a.size() - 1; while (d >= 0 && fz(a[d])) d--; return d; }
static F eval(const Poly &a, F x) { F r = F0; for (int i = a.size(); i--;) r = fm(r, x) ^ a[i]; return r; }
static void add_scaled(F *o, F c, const F *a, int n) { V x = _mm512_broadcast_i32x4(c); int i = 0; for (; i + 4 <= n; i += 4) VS(o + i, VL(o + i) ^ vm(x, VL(a + i))); for (; i < n; i++) o[i] ^= fm(c, a[i]); }
static Poly mul(const Poly &a, const Poly &b) { Poly o(a.size() + b.size(), F0); for (int i = 0; i < a.size(); i++) add_scaled(&o[i], a[i], &b[0], b.size()); return o; }
static Poly divide(Poly &a, const Poly &b) { // returns the quotient, leaves the remainder in a
  int n = deg(b), m = deg(a); Poly q(std::max(m - n + 1, 1), F0); F t = finv(b[n]);
  for (int i = m; i >= n; i--) if (!fz(a[i])) add_scaled(&a[i - n], q[i - n] = fm(a[i], t), &b[0], n + 1);
  a.resize(std::max(n, 1), F0); return q; }
static Poly rem(Poly a, const Poly &b) { divide(a, b); return a; }
static Poly gcd(Poly a, Poly b) { while (deg(b) >= 0) divide(a, b), a.swap(b); return a; }
static Poly inverse(Poly a, const Poly &m) { // modulo m; empty if a is not a unit
  Poly b = m, s = {F1}, t = {F0};
  while (deg(a) > 0) { Poly q = mul(divide(b, a), s); q.resize(std::max(q.size(), t.size()), F0); for (int i = 0; i < t.size(); i++) q[i] ^= t[i]; t = s; s = q; a.swap(b); }
  if (deg(a) < 0) return {};
  F c = finv(a[0]); for (F &x : s) x = fm(x, c); return rem(s, m); }
static vector<Poly> cantor_polys(int n) { // X_0 .. X_(n-1)
  vector<Poly> X(n); Poly s = {F0, F1}; X[0] = {F1};
  for (int b = 1; b < n; b *= 2) { for (int e = b; e < 2 * b && e < n; e++) X[e] = mul(s, X[e - b]), X[e].resize(e + 1); Poly t = mul(s, s); t.resize(2 * b + 1); for (int i = 0; i <= b; i++) t[i] ^= s[i]; s = t; }
  return X; }
static Poly from_cantor(const F *c, int n, const vector<Poly> &X) { Poly o(n, F0); for (int e = 0; e < n; e++) add_scaled(&o[0], c[e], &X[e][0], e + 1); return o; }
static Poly to_cantor(Poly a, int n, const vector<Poly> &X) { a.resize(n, F0); Poly o(n); for (int e = n; e--;) add_scaled(&a[0], o[e] = a[e], &X[e][0], e + 1); return o; }
// row echelon form in place, on the first n columns; returns the pivot columns
static vector<int> echelon(vector<Poly> &A, int n) { vector<int> piv; int r = 0;
  for (int c = 0; c < n && r < A.size(); c++) { int p = r; while (p < A.size() && fz(A[p][c])) p++; if (p == A.size()) continue;
    A[p].swap(A[r]); F t = finv(A[r][c]); for (F &x : A[r]) x = fm(x, t);
_Pragma("omp parallel for if(A.size()>64)")
    for (int i = 0; i < A.size(); i++) if (i != r && !fz(A[i][c])) add_scaled(&A[i][0], A[i][c], &A[r][0], A[r].size());
    piv.push_back(c); r++; }
  return piv; }
static u64 rs_ = 88172645463325252ull; static u64 rnd() { rs_ ^= rs_ << 13; rs_ ^= rs_ >> 7; rs_ ^= rs_ << 17; return rs_ * 0x2545F4914F6CDD1Dull; }

// A table as the test sees it. Row i has coefficient beta_(i mod 4) and exponent i / 4 in every sample whose range holds it.
struct Sample { F xi, a, y; int rows; };
struct Test { int w, k, kappa; vector<Sample> s; F zeta; vector<Poly> psi; Poly y; }; // the final claim: sum f_i psi_i = y modulo sigma + zeta, monomial basis
static F sample_form(const Sample &s, const F *v) { F r = F0; for (int g = (s.rows + 3) / 4; g--;) { r = fm(r, s.a); for (int i = 4 * g; i < 4 * g + 4 && i < s.rows; i++) r ^= fm(uf(KA[i % 4]), v[i]); } return r; }
struct Fraction { Poly p; vector<Poly> g; int norm, rank, m; };
// N(E) by linear algebra, for the points (x, v) of E; a random element of it in lowest terms. rank is the codimension of N(E) among the m = a - d denominators
static Fraction lowest_terms(const Test &T, const Poly &x, const vector<Poly> &v) {
  int a = x.size(), d = T.k - 1, m = a - d, n = T.s.size(), ka = T.kappa; Poly Z = {F1}, u(a), S = cantor_polys(ka + 1)[ka]; S[0] ^= T.zeta;
  for (F t : x) { Z.push_back(F0); for (int i = Z.size() - 1; i >= 0; i--) Z[i] = fm(Z[i], t) ^ (i ? Z[i - 1] : F0); }
  for (int e = 0; e < a; e++) { F t = F1; for (int f = 0; f < a; f++) if (f != e) t = fm(t, x[e] ^ x[f]); u[e] = t; } finvn(&u[0], a); // g = sum_x p(x) v(x) u(x) Z/(X + x)
  vector<Poly> c(n + ka, Poly(a)), last(n + ka, Poly(m)); // defect of the pair over p = X^t, divided by Z: sum_x c(x) x^t + last(t)
_Pragma("omp parallel for")
  for (int e = 0; e < a; e++) {
    for (int j = 0; j < n; j++) c[j][e] = fm(fm(u[e], sample_form(T.s[j], &v[e][0])), finv(x[e] ^ T.s[j].xi));
    Poly r(ka + 1, F0); for (int i = 0; i < T.w; i++) add_scaled(&r[0], v[e][i], &T.psi[i][0], ka);
    add_scaled(&r[0], fm(eval(r, x[e]), finv(eval(S, x[e]))), &S[0], ka + 1); r = divide(r, {x[e], F1}); r.resize(ka, F0); // r/(X + x) in the ring
    for (int i = 0; i < ka; i++) c[n + i][e] = fm(u[e], r[i]); }
  for (int j = 0; j < n; j++) { F t = fm(T.s[j].y, finv(eval(Z, T.s[j].xi))); for (int i = 0; i < m; i++, t = fm(t, T.s[j].xi)) last[j][i] = t; }
  Poly r = rem(mul(T.y, inverse(rem(Z, S), S)), S); for (int t = 0; t < m; t++) { r.resize(ka, F0); for (int i = 0; i < ka; i++) last[n + i][t] = r[i]; r.insert(r.begin(), F0); divide(r, S); }
  vector<Poly> A(4 * (n + ka), Poly(m)), xp(m, Poly(a + 3 & ~3, F0)); for (int t = 0; t < m; t++) for (int e = 0; e < a; e++) xp[t][e] = t ? fm(xp[t - 1][e], x[e]) : F1;
_Pragma("omp parallel for")
  for (int j = 0; j < n + ka; j++) { c[j].resize(a + 3 & ~3, F0); for (int t = 0; t < m; t++) { F z = last[j][t] ^ fdot(&c[j][0], &xp[t][0], c[j].size()); for (int i = 0; i < 4; i++) A[4 * j + i][t] = coord(z, i); } }
  vector<int> piv = echelon(A, m); Fraction f = {Poly(m), vector<Poly>(T.w, Poly(a, F0)), 0, (int)piv.size(), m}; if (f.rank == m) return f.norm = -1, f;
  for (F &t : f.p) t = sym(rnd()); for (int c : piv) f.p[c] = F0; { Poly q = f.p; for (int i = 0; i < f.rank; i++) for (int t = 0; t < m; t++) f.p[piv[i]] ^= fm(A[i][t], q[t]); }
  vector<Poly> L(a); for (int e = 0; e < a; e++) { Poly z = Z; L[e] = divide(z, {x[e], F1}); u[e] = fm(u[e], eval(f.p, x[e])); }
_Pragma("omp parallel for")
  for (int i = 0; i < T.w; i++) for (int e = 0; e < a; e++) add_scaled(&f.g[i][0], fm(u[e], v[e][i]), &L[e][0], a);
  Poly h = f.p; for (auto &g : f.g) if (deg(h) > 0) h = gcd(h, rem(g, h));
  F t = fm(f.p[deg(f.p)], finv(h[deg(h)])); for (F &z : h) z = fm(z, t); f.p = divide(f.p, h); f.norm = deg(f.p); // p monic
  for (auto &g : f.g) g = divide(g, h), f.norm = std::max(f.norm, deg(g) - d);
  return f; }
// the array of a fraction: symbol (i, c, j) is at [i][c + kappa j]; empty if the denominator is not a unit modulo M
static vector<Poly> read_array(const Fraction &f, int kappa, int J) {
  int s = deg(f.p); auto X = cantor_polys(std::max(kappa, J) + 1); Poly bar = {F1}, rho = X[J], &sg = X[kappa]; rho[0] ^= uf(KA[1]);
  if (s) { vector<Poly> B; Poly pts(s + 1), val(s + 1); // characteristic polynomial of sigma on F[X]/p, from its values at s + 1 points
    for (Poly r = rem(sg, f.p); B.size() < s; r.insert(r.begin(), F0), divide(r, f.p)) r.resize(s, F0), B.push_back(r);
    for (int e = 0; e <= s; e++) { auto A = B; F D = F1; for (int i = 0; i < s; i++) A[i][i] ^= pts[e] = om(e);
      for (int c = 0; c < s; c++) { int p = c; while (p < s && fz(A[p][c])) p++; if (p == s) { D = F0; break; } A[p].swap(A[c]); D = fm(D, A[c][c]); for (int i = c + 1; i < s; i++) add_scaled(&A[i][0], fm(A[i][c], finv(A[c][c])), &A[c][0], s); }
      val[e] = D; }
    bar.assign(s + 1, F0); for (int e = 0; e <= s; e++) { Poly l = {val[e]}; for (int i = 0; i <= s; i++) if (i != e) { F t = finv(pts[e] ^ pts[i]); l = mul(l, {fm(pts[i], t), t}); } for (int i = 0; i <= s; i++) bar[i] ^= l[i]; } }
  Poly co = {F0}; for (int i = s; i >= 0; i--) co = mul(co, sg), co[0] ^= bar[i]; { Poly r = co; co = divide(r, f.p); if (deg(r) >= 0) abort(); } // bar(sigma)/p
  Poly iv = inverse(rem(bar, rho), rho); if (iv.empty()) return {};
  vector<Poly> o(f.g.size(), Poly(kappa * J));
_Pragma("omp parallel for")
  for (int i = 0; i < f.g.size(); i++) { vector<Poly> G(kappa); // G[c](Y): the components, over bar
    for (Poly g = mul(f.g[i], co); deg(g) >= 0;) { Poly q = divide(g, sg); g = to_cantor(g, kappa, X); for (int c = 0; c < kappa; c++) G[c].push_back(g[c]); g = q; }
    for (int c = 0; c < kappa; c++) { G[c].push_back(F0); Poly r = to_cantor(rem(mul(G[c], iv), rho), J, X); for (int j = 0; j < J; j++) o[i][c + kappa * j] = r[j]; } }
  return o; }
// {de psi_i} for the rows of the first table, from the values that the verifier exports for the decoder
static vector<Poly> claim_weights(int rows, int data, int mb, F ze, const F *cx, const F *an, const F *tn, const F *pz, const F *de, const F *Ap) {
  int ka = 1 << mb; auto X = cantor_polys(ka); vector<Poly> o(rows), tb(128, Poly(ka, F1)); for (int n = 0; n < 128; n++) for (int c = 1; c < ka; c++) tb[n][c] = fm(tb[n][c & c - 1], fsn(cx[__builtin_ctz(c)], n));
_Pragma("omp parallel for")
  for (int i = 0; i < rows; i++) { Poly b(2 * ka, F0); if (i < data) for (int n = 0; n < 128; n++) add_scaled(&b[0], fm(fsn(fm(an[n], Ap[i]), n), tn[n]), &tb[n][0], ka); else memcpy(&b[0], pz + ka * (i - data), 16 * ka);
    for (int h = 1; h < ka; h *= 2) for (int c = 0; c < ka; c++) if (!(c & h)) { F t = b[c]; b[c] ^= b[c + h]; b[c + h] = t; } // to the dual basis
    fft(&b[0], mb + 1, 0); for (int c = 0; c < 2 * ka; c++) b[c] = fm(b[c], de[c]); ifft(&b[0], mb + 1, 0); for (int c = 0; c < ka; c++) b[c] ^= fm(ze, b[ka + c]);
    o[i] = from_cantor(&b[0], ka, X); }
  return o; }
// Theta(x, v) of Lemma 2(a), where T holds the final claim times gamma'
static F theta(const Test &T, const F *gam, const vector<Poly> &apow, u32 ix, int mb, const F *v) {
  int n = T.s.size(), g4 = apow[0].size(); F x = om(ix), q[n + 1], u[g4], r = F0;
  for (int g = 0; g < g4; g++) { u[g] = F0; for (int i = 4 * g; i < 4 * g + 4 && i < T.w; i++) u[g] ^= fm(uf(KA[i % 4]), v[i]); }
  for (int j = 0; j < n; j++) q[j] = x ^ T.s[j].xi; q[n] = om(ix >> mb) ^ T.zeta; finvn(q, n + 1);
  for (int j = 0; j < n; j++) r ^= fm(fm(gam[j], q[j]), fdot(&apow[j][0], u, g4) ^ T.s[j].y);
  Poly t = T.y; for (int i = 0; i < T.w; i++) add_scaled(&t[0], v[i], &T.psi[i][0], T.kappa);
  return r ^ fm(q[n], eval(t, x)); }
static vector<Poly> sample_powers(const Test &T) { vector<Poly> o; for (auto &s : T.s) { Poly a((T.w + 15) / 16 * 4, F0); F t = F1; for (int g = 0; 4 * g < s.rows; g++, t = fm(t, s.a)) a[g] = t; o.push_back(a); } return o; }
static F cantor_eval(const F *c, int n, u32 ix) { Poly t(c, c + n); for (int b = 0; n > 1; b++, n = (n + 1) / 2) { F s = om(ix >> b); for (int i = 0; 2 * i < n; i++) t[i] = 2 * i + 1 < n ? t[2 * i] ^ fm(s, t[2 * i + 1]) : t[2 * i]; } return t[0]; }
static void *map_file(const char *p, long *n) { FILE *f = fopen(p, "rb"); if (!f) exit(printf("no %s\n", p)); fseek(f, 0, 2); *n = ftell(f); void *q = mmap(0, *n, PROT_READ, MAP_SHARED, fileno(f), 0); fclose(f); return q; }
