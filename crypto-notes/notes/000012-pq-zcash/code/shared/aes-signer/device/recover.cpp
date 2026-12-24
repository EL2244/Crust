// The reference signer as a library for wallet_faults.py: the honest reply, the secrets behind it, and interpolation of opened columns.
// The include path chooses the suite. -DFIRST_FORM: 64-bit symbols (suites C, P and K). -DHIDDEN: format 89.
#ifdef HIDDEN
#include "hidden_outer.h"
#else
#include "relation.h"
#endif
#ifdef FIRST_FORM
using Sym = K;
#else
using Sym = u16;
#endif
struct Request { D seed, net, index, bid, m, req, noise; };   // the first 224 bytes of the device's input
struct Statement { K pub[10]; L mu[4]; };
static Rel S, R;
static Par P;
static D gid;
static int degree;   // of the rows that are opened

// The reference code logs its intermediate values as "name": "hex".
struct Log {
  char *text = 0; size_t size = 0;
  Log() { LOG = open_memstream(&text, &size); }
  ~Log() { free(text); }
  void close() { fclose(LOG); LOG = 0; }
  void get(const char *name, void *out) {
    const char *p = strstr(text, ("\"" + std::string(name) + "\": \"").c_str()) + strlen(name) + 5;
    auto digit = [](char c) { return c < 'a' ? c - '0' : c - 'a' + 10; };
    for (u8 *o = (u8 *)out; *p != '"'; p += 2) *o++ = digit(p[0]) << 4 | digit(p[1]);
  }
};
#ifdef FIRST_FORM
static vector<Sym> point(int p) { return basis(P, p); }
static Sym times(Sym a, Sym b) { return km(a, b); }
static Sym inverse(Sym a) { return kinv(a); }
static int stride() { return P.d + 1; }
#else
static vector<Sym> point(int p) { auto x = basis(p); x.resize(degree + 1); return x; }
static Sym times(Sym a, Sym b) { return sm(a, b); }
static Sym inverse(Sym a) { return sinv(a); }
static int stride() { return P.D1; }
#endif

extern "C" {
// sizes: signature bytes, positions, opened columns, bytes a column, degree, wire bytes
void setup(const int *set, int n, const D *net, int *sizes) {
  fields(); S = R = relS(); memcpy(&P.fmt, set, n * sizeof(int));
#ifdef HIDDEN
  R = relP5();
#endif
  P.init(R); gid = P.gid(R, *net);
#ifdef FIRST_FORM
  degree = P.d;
#else
  degree = P.d0;
#endif
  int s[] = {P.len, P.N, P.l, P.rows * (int)sizeof(Sym), degree, R.nw};
  memcpy(sizes, s, sizeof s);
}
// keys: z, z', packed public key
void keys(const Request *q, u8 *out) {
  u8 pk[32]; keygen(S, q->seed, q->net, q->index.w[0], *(D *)out, *(D *)(out + 32), pk);
  for (int i = 0; i < 4; i++) ((K *)out)[8 + i] = pack(pk + 8 * i);
}
// The honest reply, its statement, its wires and all N columns of the rows that a reply opens.
int honest(const Request *q, u8 *sig, Statement *st, u8 *wires, Sym *columns) {
  D sec[2], zc, req = q->req; u8 pub[80]; Bytes s;
  keygen(S, q->seed, q->net, q->index.w[0], sec[0], zc, pub);
#ifdef HIDDEN
  { Log log; Hid H(R, P, q->net); vector<K> u, c; D w;
    H.sign(q->seed, q->index.w[0], q->bid, q->m, q->req, D{}, D{}, q->noise, u, c, w, s);
    log.close(); log.get("rho", sec + 1); log.get("req", &req); log.get("mu", st->mu); log.get("c", st->pub);
    for (int i = 0; i < 10; i++) unpack(st->pub[i], pub + 8 * i); }
#else
  for (int i = 0; i < 4; i++) st->pub[i] = pack(pub + 8 * i);
#endif
  Log log; int ok = sign(R, P, gid, q->bid, zc, (u8 *)sec, pub, (u8 *)&q->m, req, q->noise, s, st->mu); log.close();
  vector<Sym> c(P.nr * stride()); log.get("coef", &c[0]); log.get("wires", wires); memcpy(sig, &s[0], s.size());
  for (int p = 0; p < P.N; p++) column(P, &c[0], p, P.rows, columns + p * P.rows);
  return ok;
}
int accepts(const Statement *st, const u8 *m, const u8 *sig) { return verify(R, P, gid, st->pub, m, Bytes(sig, sig + P.len), st->mu); }
// The positions that a verifier reads from a reply, valid or not; returns the offset of the first column, or 0.
int positions(const Statement *st, const u8 *m, u8 *sig, int *J) {
  D sid; FMT = P.fmt; auto m0 = stmt(R, gid, st->pub, m, sid, st->mu);
  Tr T; T.p = sig; T.end = sig + P.len; T.io(&T.st, 32); Out O;
#ifdef FIRST_FORM
  core(R, P, T, m0, 0, 0, 0, O, st->pub, st->mu);
#else
  core(R, P, T, m0, 0, 0, 0, 0, O, st->pub, st->mu);
#endif
  if ((int)O.J.size() < P.l) return 0;
  std::copy(O.J.begin(), O.J.end(), J); return T.p - sig;
}
// Solves for the rows from degree + 1 - (z1 - z0) columns, with the coefficients z0..z1-1 taken as zero, and writes the wires that they hold.
int interpolate(const int *J, const Sym *columns, int z0, int z1, u8 *wires) {
  int n = degree + 1 - (z1 - z0); vector<vector<Sym>> A;
  for (int i = 0; i < n; i++) {
    auto x = point(J[i]); x.erase(x.begin() + z0, x.begin() + z1);
    x.insert(x.end(), columns + i * P.rows, columns + (i + 1) * P.rows); A.push_back(x);
  }
  for (int c = 0; c < n; c++) {
    int p = c; while (p < n && !A[p][c]) p++;
    if (p == n) return 0;
    A[p].swap(A[c]); Sym t = inverse(A[c][c]); for (auto &x : A[c]) x = times(x, t);
    for (int r = 0; r < n; r++) if (r != c && A[r][c]) { Sym q = A[r][c]; for (size_t j = c; j < A[r].size(); j++) A[r][j] ^= times(q, A[c][j]); }
  }
#ifdef FIRST_FORM
  for (int s = 0; s < R.nw / 8; s++) unpack(A[n - P.k + s % P.k][n + (P.w0 + s) / P.k], wires + 8 * s);
#else
  for (int u = 0; u < P.ne; u++) {
    L x = L0; for (int i = 0; i < n; i++) x += P.nz_[u % P.m][i < z0 ? i : i + z1 - z0] * sk(A[i][n + u / P.m]);
    unpack(x.a, wires + 16 * u); unpack(x.b, wires + 16 * u + 8);
  }
#endif
  return 1;
}
}
