// Writes leaves FIRST to LAST-1 into the folder leaves/: statement, two digests, encoded body.
#include "leaf_prover.h"
#include <sys/stat.h>
int main(int ac, char** av) {
  setup_matrices(), setup_leaf(), setup_relation();
  mkdir("leaves", 0755);
  static Witness w;
  static LeafRecord r;
  LeafBody b;
  for (u32 i = atoi(av[1]); i < (u32)atoi(av[2]); i++) {
    Oracle g(D_TEST);
    g.add("leaf", 4).add(&i, 4);
    u8 x[XBYTES], seed[32], fresh[32];
    random_witness(g, w, x), g.get(seed, 32), g.get(fresh, 32);
    Bytes enc;
    LeafStats st;
    prove_leaf(w, x, seed, fresh, r, b, enc, st);
    FILE* f = fopen(("leaves/" + std::to_string(i)).c_str(), "wb");
    fwrite(r.x, 1, XBYTES, f), fwrite(r.d, 1, 2 * DG, f), fwrite(enc.data(), 1, enc.size(), f);
    fclose(f);
  }
}
