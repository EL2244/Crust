import Nunatak.Statement.Completes
import Nunatak.Statement.Adder
import Nunatak.Statement.Widened
/-! # Two of three on a dealt carry: the statements

A threshold signer for ML-DSA-65 among three parties, with at most one corrupt, whose signatures are stock signatures.
All three parties prepare, and two sign. Every secret is a sum of three pieces, and each piece is known to two parties.

* `Statement.Round`: a uniform point modulo `8q` becomes a nonce once its top bits `g` are known, and these may be public.
* `Statement.Attempt`: after the message the two signers open linear values and test them in public.
* `Statement.Online` and `Statement.Strong`: the online game, ordinary and strong, reduces for every hash to the
  unforgeability of the stock signer with `t` given and to decision MLWE at the masks' distribution.
* `Statement.Protocol`: the threshold game, with the parties' messages and tags and a corrupt party, over an ideal
  preprocessing. It reduces to the online game.
* `Statement.Widened`: the four bounds, online game and protocol, ordinary and strong, against ML-DSA-65's own MLWE
  instance (`Unforgeable65` and `StrongUnforgeable65`, each also in the namespace `Protocol`).
* `Statement.Completes`: honest parties sign, if `E₁`'s test at step 3 and the public test pass and the challenge has its
  49 nonzero coefficients. A run of the game from the preprocessing on signs, closes or rejects, and signs with a chance that
  is bounded below, under a premise on the key and the hash and a premise on the matrix. With a uniform table in place of
  ExpandA, a weaker bound needs a premise on the hash alone.
* `Statement.Adder`: the adder of the preprocessing, for parties that follow it over private links. No claim ties it to
  the ideal preprocessing. -/
