// One prover and verifier for the deep pin and for Ligero with polynomial challenges, on a BLAKE2s preimage.
//   prover run  pin  nu H L eta D k1 k2 t q last [seed]     prove, verify, print sizes and times
//   prover run  poly nu H L eta D k e q last [seed]
//   prover test ...same, then a cap on grinding bits        honest, false and altered proofs
//   prover hash                                             digests of fixed inputs, to compare with other implementations
// last is the grinding of the last round in hundredths of a bit.
#include <sys/resource.h>
#include "pin.h"
#include "poly.h"
static std::string hex(const void* p, int n) { std::string s; char b[3]; for (int i = 0; i < n; i++) snprintf(b, 3, "%02x", ((const u8*)p)[i]), s += b; return s; }
static Bits message(const Relation& R, u64 seed) { Bits w(R.W); Digest k = derive("message" + std::to_string(seed)); vec<u8> m = last_node(k, (const u8*)"", 0).xof(64 * R.nb);
  for (size_t b = 0; b < R.nb; b++) for (int i = 0; i < 16; i++) { u32 x; memcpy(&x, &m[64 * b + 4 * i], 4); w.put(b * R.WIT + 32 * i, x); } return w; }
template <class A> int go(const Params& P, bool test, u64 seed) { double t = cpu(); A a(P); double setup = cpu() - t;
  Bits w = message(a.R, seed); Digest st = a.R.run(w, true); Stats s; vec<u8> pf = a.prove(st, w, s);
  rusage ru; getrusage(RUSAGE_SELF, &ru); t = cpu(); bool ok = a.verify(st, pf); double tv = cpu() - t;
  bool two = P.pin && 32 + 40 * P.g.size() > 1024; size_t leaf = Encoder::leaf_bytes(P.r);
  printf("%s nu %d r %d blocks %zu accept %d bytes %zu siblings %d bits %zu formula %zu\n", P.pin ? "pin" : "poly", P.nu, P.r, a.R.nb, ok, pf.size(), s.sib, s.bits, P.formula_bits(s.sib));
  if (!test) { double per = s.last / s.tries, mean = exp2(P.g.back().centi / 100.0);
    printf("time setup %.2f tree %.2f other %.2f ns_per_nonce %.2f calls_per_nonce %d grind_mean %.2f prove_mean %.2f prove_run %.2f verify %.3f prover_MB %ld leaf_bytes %zu\n", setup, s.tree,
           s.total - s.tree - s.last, per * 1e9, 1 + two, per * mean, s.total - s.last + per * mean, s.total, tv, ru.ru_maxrss / 1024, leaf); return !ok; }
  int bad = !ok || s.bits != P.formula_bits(s.sib), n = 0, acc = 0;
  for (size_t i = 0; i < pf.size() * 8; i += 37) { vec<u8> x = pf; x[i / 8] ^= 1 << (i & 7); n++; acc += a.verify(st, x); }
  for (int d : {-1, 1}) { vec<u8> x = pf; x.resize(pf.size() + d, 0); n++; acc += a.verify(st, x); }
  printf("  altered proofs %d accepted %d\n", n, acc); bad += acc; n = acc = 0;
  for (int i = 0; i < 12; i++) { Bits x = w; Digest s2 = st; Stats u;  // a wrong message bit, AND output or digest bit
    if (i < 8) x.put(i < 4 ? 61 * i + 5 : 512 + 1931 * i, 1); else s2[i - 8] ^= 1u << i;
    vec<u8> p2 = a.prove(s2, x, u); n++; acc += a.verify(s2, p2); }
  { Digest s2 = st; s2[0] ^= 1; n++; acc += a.verify(s2, pf); }
  printf("  false witnesses or statements %d accepted %d\n", n, acc); bad += acc; n = acc = 0;
  for (int i = 0; i < 3; i++) { Bits x = w; Stats u; size_t free = a.R.W - a.R.nb * a.R.WIT; if (free) x.put(a.R.W - 1 - i * (free / 3), 1); vec<u8> p2 = a.prove(st, x, u); n++; acc += a.verify(st, p2); }
  printf("  other padding bits %d accepted %d\n", n, acc); bad += n - acc; n = acc = 0;
  for (int i = P.g.size() - 1; i >= 0; i--) if (P.g[i].centi && (i < 3 || i + 5 > (int)P.g.size())) {  // the first and last rounds that grind
    Stats u; unground = i; vec<u8> p2 = a.prove(st, w, u); unground = -1; n++; acc += p2.empty() || a.verify(st, p2); }
  for (size_t i = s.bits; i < pf.size() * 8; i++) { vec<u8> x = pf; x[i / 8] ^= 1 << (i & 7); n++; acc += a.verify(st, x); }
  if (P.pin) { BitR in(pf); BitW x; u32 first = in.get(P.H); in.get(P.H); x.put(first, P.H), x.put(first, P.H);
    while (in.n < s.bits) x.put(in.get(1), 1);
    n++; acc += a.verify(st, x.b); }
  printf("  skipped grinding, set filler bits, repeated positions %d accepted %d\n", n, acc); bad += acc;
  { Bits x = w; x.put(5, 1); Stats u; vec<u8> p2 = a.prove(st, x, u); size_t o = (P.pin ? P.q * P.H : 256) + P.nonce_bits() - P.g.back().bits(); n = acc = 0;
    for (int g = 1; g <= 400; g++) { size_t i = o + __builtin_ctz(g); p2[i / 8] ^= 1 << (i & 7); n++; acc += a.verify(st, p2); }  // a Gray code
    printf("  a false witness under other last nonces %d accepted %d\n", n, acc); bad += acc; }
  BitR cut(vec<u8>(1)); cut.get(4), cut.get(9); bad += cut.done();  // a read past the end
  K sub = fl->T; for (int i = 1, m = P.D % 2 ? 1 : P.D / 2; i < P.D / m; i++) sub += fl->frob(fl->T, i * m * P.L);  // a trace to a subfield
  bool deg = fl->full_degree(fl->T) && !fl->full_degree(sub) && !fl->full_degree(fl->emb(5));
  printf("  degree test %d\n", deg); return bad + !deg; }
int main(int c, char** v) { std::string cmd = c > 1 ? v[1] : "";
  if (cmd == "hash") { vec<u8> in(16 * 4224, 0); Digest k = derive("key"); printf("key %s\n", hex(k.data(), 32).c_str());
    for (int n : {0, 1, 63, 64, 65, 921, 1024, 1025, 2048, 2049, 2797, 4096}) { for (int l = 0; l < 16; l++) for (int i = 0; i < 4224; i++) in[l * 4224 + i] = i < n ? (i + l) % 251 : 0;
      V kv[8], o[8]; for (int a = 0; a < 8; a++) kv[a] = B32(k[a]); Digest d = hash(k, &in[5 * 4224], n), e = d;
      if (n) { hash16(kv, in.data(), 4224, n, o); for (int a = 0; a < 8; a++) e[a] = ((u32*)&o[a])[5]; }
      vec<u8> x = last_node(k, &in[5 * 4224], n).xof(2000); printf("blake3 %d %s %d %s\n", n, hex(d.data(), 32).c_str(), d == e, hex(&x[1960], 40).c_str()); }
    for (int nb : {1, 2, 7}) { Relation R(20, nb * Relation::WIT); Bits w(R.W); for (int i = 0; i < 64 * nb; i++) w.put(i / 64 * R.WIT + i % 64 * 8, i % 251);
      Digest d = R.run(w, true); printf("blake2s %d %s\n", 64 * nb, hex(d.data(), 32).c_str()); }
    return 0; }
  if (c < 12 + (c > 2 && std::string(v[2]) == "pin")) return fprintf(stderr, "see the head of main.cpp\n"), 2;
  Params P{}; P.pin = std::string(v[2]) == "pin"; int i = 3; auto n = [&] { return atoi(v[i++]); };
  P.nu = n(); P.H = n(); P.L = n(); P.eta = n(); P.D = n(); P.k1 = n(); if (P.pin) P.k2 = n(), P.t = n(); else P.k2 = 1, P.e = n();
  P.q = n(); P.last = n(); bool test = cmd == "test"; int x = i < c ? n() : 0; P.cap = test ? 100 * x : 6400; P.finish();
  fl = new Fields(P.L, P.D); planes_init();
  return P.pin ? go<DeepPin>(P, test, test ? 1 : x) : go<PolyTest>(P, test, test ? 1 : x); }
