import Glaze.Statement.Comb
import Glaze.Statement.Latent
import Glaze.Statement.Forced
import Glaze.Statement.KeyCheck
import Glaze.Statement.Attempt
import Glaze.Statement.Larger
import Glaze.Statement.Verifiers
import Glaze.Statement.Chain
import Glaze.Statement.CombTable
import Glaze.Statement.Joined

/-! # Glaze: local nonces under one joint test

Glaze is a threshold signer for the stock ML-DSA-65 verifier with local nonces, in which only the accept decision is
joint. Each party has a *score*, the log-ratio of Gaussian rejection for its own response. The group opens the sum of
the scores plus a secret exponential variable `E`, and accepts if the sum lies in a public window. Since a sum of `T`
scores spreads as `√T` times one score, the exponent of the count of attempts falls from `T^{3/2}` to `T` (a
heuristic count of ideas/test-hidden/glaze.md, not stated here). A cheater who
claims a huge score would switch the test off for the honest party, so each score must be an honest draw; three lemmas
make that cheap.

* **The comb** (`Statement/Comb`): the exponential `E` is a multiple of `ln 2` from a chain of fair bits plus an entry of a
  public table at a secret index. After the honest party's normal dither its density is `C e^{-x}` up to a ripple
  bounded by a Fourier sum (`CombLaw`, `Comb`).
* **The padded latent** (`Statement/Latent`): the nonce is built from a small standard normal latent vector, and the
  score is an inner product with a key vector padded to a public length `B`. The score then has one law for every key,
  and differs from the true log-ratio by an independent normal term (`LatentLaw`), which is the comb's dither once
  the key check bounds the shift (`DitherLink`). The latent is a forced direction
  times a chi radius, which is standard normal (`Polar`, `SphereInvariant`, `LatentForced`).
* **The forced radius** (`Statement/Forced`): a coin's Haar rotation and index shift leave a cheater only the choice of
  its radius within a thin interval, and the mean of any convex increasing function of the cheaters' largest total is
  largest when each committed direction has the greatest length allowed (`ForcedDirection`, `ForcedScore`, `Relation`, `ExcessMean`, `TopRadius`, `Cheaters`).

Further files carry these lemmas towards the theorem and its variants.

* **The comb in use** (`Statement/CombTable`): the level and the ripple of the table of 128 integers (`CombFigures`).
* **The key check** (`Statement/KeyCheck`): a test on the spectrum of a party's rest, which reads no challenge, gives the
  premises of the padded latent for every admissible challenge (`KeyCheck`, `CheckedDither`).
* **One attempt** (`Statement/Attempt`): given the opened sum, the honest nonces are close to a distribution under which
  the responses read no key (`Release`, `Ratio`, `OneAttempt`), and what the true exponential lacks has a mean mass with a bound that
  the cheaters cannot raise (`Lack`, `LackConvex`, `MeanLack`). `Statement/Joined` joins these with the key check and the
  comb in use (`CheckedRelease`, `CombConvex`).
* **More signers** (`Statement/Larger`): the honest rests of a set of any size from `T` on sum to the hidden piece plus a
  known value (`LargerRests`).
* **Fewer verifiers** (`Statement/Verifiers`): `f` verifiers for each proof suffice against `f` cheaters (`Ring`,
  `RingExact`, `Masked`, `TrueTotal`, `TrueTotalChance`, `ManyPools`, `CheatersTotal`, `ProvedTotal`), and a signer that checks
  all proofs holds a true total by itself (`OneView`).
* **The chain of games** (`Statement/Chain`): the hops, as named premises on abstract games, add up to the theorem's
  bound (`Moment`, `Product`, `Chain`, `ChainSampled`, `Loss`, `SmallTerms`, `NoAdvantage`).

Each file says where its model departs from proofs/glaze.md. **No Lean file named above models the protocol, its adversary or a reduction,
so nothing here bounds a forger's chance by itself.** The game with parties is in the folder `Game`, with the pool, the engine,
Lemma P and the reductions. In the files above these enter as premises: the engine and the pool
(Lemmas L, U, F, C and 6), the check of views and links (Lemma 4 (a), (c)), the proof system (Lemma P), single use and the
reading of the log (Lemmas 7 and 8), smoothing on the lattice (Lemmas 2 (d) and 5 (b)), the cut of the radius, the
rounding of the rotation (Lemma R), the pick loop and heavy draws (Lemma 9 (c), (d)), the samplers (Lemma 11), the step
from the grid, the two reductions, and that the games of proofs/glaze.md have the forms that `Statement/Chain` gives them. The sizes
of `Z` and of the grid's factor are premises here too. -/
