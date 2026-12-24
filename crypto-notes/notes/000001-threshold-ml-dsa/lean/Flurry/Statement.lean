import Flurry.Statement.Figures
import Flurry.Statement.OneSample
import Flurry.Statement.Quantum
import Flurry.Statement.GridGame
import Flurry.Statement.Samplers
import Flurry.Statement.OneTargetGrid
/-! # Flurry: short-lived shared keys, signed by any `T` of `N`

A set of makers adds short pieces to a fresh ML-DSA-65 key and shares each piece by a polynomial. Signers add Gaussian
nonces, open the whole commitment, and answer under masks that cancel in the sum. Nothing is rejected, so each signature
leaks a little, and a budget that the processes hold in memory bounds the leak.

The order of reading:
- `Sharing`, `Budget`: the dealing of pieces, and the budget rules with the budget lemma.
- `Game`: the parties' steps and the game with ideal pair keys and vouches.
- `Setup`: the full game, with a KEM and identity signatures, and the claim `Setup.Unforgeable`.
- `Rows`, `Figures`: the parameters of the specification, and the bound in numbers.
- `Vectors`, `Leak`, `OneSample`: two games on vectors (deferred nonces, adaptive hints) with their reductions to ML-DSA-65's MLWE.
  Wide nonces are deferred statistically.
- `Simulator`, `Ideal`, `Strong`: the simulator, the reductions and the terms of the bound.
- `Quantum`: the reductions as quantum programs around a quantum adversary.
- `Grid`, `GridGame`: the solver for a key as a program that draws integers, with a term for the precision.
- `Samplers`: the simulator's own draws from samplers of finite precision.
- `OneTarget`, `OneTargetGrid`: a second bound, which guesses no key and pays SelfTargetMSIS once.
- `Calls` (read by `Flurry.MainCalls`): the reductions' calls, and the step to the published form of SelfTargetMSIS.

The proof stops at collisions, forged tags and repeated draws, hides pair keys and openings, replaces shares and masks by
uniform values, sets `H` at each session's point, defers nonces, and then guesses the forged key among the `U` opened
offers. That key's hidden piece goes to the leak machine, and the key itself becomes the target of SelfTargetMSIS.
Corruption is static.

Words. A *maker* adds a *piece* to a key, and its *offer* commits to the piece. A *token* commits to a nonce. An *opening* is
the seed of a commitment. A *request* names a key, a message and a signer set; a signer *binds* it at Reveal, and it is
*complete* once all its honest signers have. The *load* of a challenge `c` at a root `ζ` is `|c(ζ)|²`, the *budget* bounds the
loads of a key, and the *reserve* is the charge of the *peak* load. A *vouch* is a maker's signature on the key. -/
