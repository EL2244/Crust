// compile format.kf out : the verifier of a batch format as a slot program whose public words are the list's digest
#include "builder.h"
#include "node_verifier.h"
#include "leaf_batch_verifier.h"
#ifdef LANE // the batch verifier with the signature lane
#include "../../../keys/either-order-signing/lane/constraints.h"
typedef sig::LaneVerifier Verifier;
#else
typedef Vk Verifier;
#endif

int main(int c, char **v) {
  static Fm f;
  dsl_init();
  vf_init();
#ifndef HOOKS
  DEL = -1;
#endif
  fm_load(&f, v[1]);
  TY.k = 'm';
  ty_of(TY.c + TY.n++, &f);
  TY.z[0] = DEL + 1;
  ty_set(&TY);
  Verifier verifier(f, f.sh);
  verifier.run();
  out(verifier.D[0]);
  out(verifier.D[1]);
  memcpy(CFD, f.fd, 32);
  finish(v[2], 9, f.rank + 1);
}
