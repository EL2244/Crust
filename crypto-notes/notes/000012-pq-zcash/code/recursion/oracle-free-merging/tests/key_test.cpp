// key_test.cpp: the approval proof on an honest witness and on planted faults.
#include <random>
#include <set>
#include "../src/key_proof.h"
int main() { leaf_kernels_init(); static KeyProof y; static RowProver p(y); std::mt19937_64 g(1); u8 sk[128], alpha[64], rk[64], seed[32] = {1}, fresh[32] = {2}; int failures = 0;
  for (auto& b : sk) b = g(); for (auto& b : alpha) b = g();
  const char* name[] = {"honest", "another port", "a bit of a lane", "a bit of an output", "capacity of call 1", "tag of call 1", "capacity of call 2", "tag of call 2", "a key with no known preimage"};
  for (int fault = 0; fault < 9 + 64 + 25; fault++) { Rows w(y.s); y.lay(w, sk, alpha, rk); int lane = fault < 9 ? 20 : 16 + fault % 9, call = fault < 9 ? fault / 2 - 2 : fault & 1;
    if (fault == 1) rk[5] ^= 1; if (fault == 2) w.at(7, 9)[1] ^= 4; if (fault == 3) w.at(KeyProof::OUTPUT, 6)[2] ^= 1;
    if (fault > 3) { State s = {}; memcpy(s.lane, sk, 128);      // true runs of the permutation, on inputs of the wrong form
      for (int c = 0; c < 2; c++) { s.lane[16] = KeyProof::PADS[c];
        if (fault == 8) s.lane[9] ^= c; else if (fault >= 73) s.lane[8 + fault % 8] ^= (u64)c << g() % 64; else if (c == call) s.lane[fault < 9 && fault & 1 ? 16 : lane] ^= 1ULL << (fault < 9 ? 1 : fault - 9);
        for (int r = 0; r < 12; r++) { u64 b[25]; keccak_linear(s.lane, b); y.put(w, 12 * c + r, b); keccak_chi(b, s.lane); s.lane[0] ^= RCi(r); }
        y.put(w, KeyProof::OUTPUT + c, s.lane); memcpy(rk, s.lane, 64); s = {}; memcpy(s.lane, alpha, 64); memcpy(s.lane + 8, rk, 64); } }
    static LeafRecord r, v; LeafBody b, c; r.x.assign(DIGEST, 7); bool ok = p.prove(w, rk, seed, fresh, r, b); v.x = r.x; memcpy(v.d, r.d, sizeof r.d); ok &= y.derive(v); y.expand(v);
    Bytes wire = leaf_wire(v, b, false); leaf_unwire(v, wire.data(), rk, c); int e = leaf_check(v, c, 0); failures += !ok || !e != !fault;
    if (fault < 9) printf("%s: body %zu bytes, %s\n", name[fault], wire.size(), e ? "refused" : "accepted"); }
  // any bit of the port
  for (int i = 0; i < 512; i += 37) { Rows w(y.s); y.lay(w, sk, alpha, rk); rk[i / 8] ^= 1 << i % 8; static LeafRecord r; LeafBody b; r.x.assign(DIGEST, 7); p.prove(w, rk, seed, fresh, r, b); failures += leaf_check(r, b, 0) != BAD_V0; }
  // the domain, and the prover's randomness: equal inputs give equal bytes, and any other seed, fresh string or statement gives other columns
  for (int u = 0; u < 16; u++) failures += y.basis[u] != WB[1 << u] || TRACE[y.basis[u]] != (u == 15) || (u ? b16(y.basis[u], y.basis[u]) ^ y.basis[u] ^ y.basis[u - 1] : y.basis[u] ^ 1);
  std::set<int> points; for (int n = 0; n < y.s.columns; n++) points.insert(y.point(n)), failures += (y.point(n) & 0x8880) != 0x8000;
  failures += (int)points.size() != y.s.columns;
  Bytes top[5]; for (int k = 0; k < 5; k++) { Rows w(y.s); y.lay(w, sk, alpha, rk); static LeafRecord r; LeafBody b; r.x.assign(DIGEST, 7 + (k == 4)); seed[1] = k == 2; fresh[1] = k == 3; p.prove(w, rk, seed, fresh, r, b); top[k] = b.top;
    if (k) failures += (k == 1) != !memcmp(&top[0][64], &top[k][64], 64); }
  printf(failures ? "FAILED\n" : "all passed\n"); return failures;
}
