import LowerBounds.Copies.Statement.Budget
import LowerBounds.Copies.Statement.Weighted
import LowerBounds.Copies.Statement.Filtered
import LowerBounds.Copies.Statement.Oracle
import LowerBounds.Copies.Statement.Twin
import LowerBounds.Copies.Statement.Count
import LowerBounds.Copies.Statement.Rules
import LowerBounds.Copies.Statement.Forms
import LowerBounds.Copies.Statement.Robust
import LowerBounds.Copies.Statement.Sizes
import LowerBounds.Copies.Statement.Guess
import LowerBounds.Copies.Statement.Paths
import LowerBounds.Copies.Statement.PathsAsked
import LowerBounds.Copies.Statement.Burned
import LowerBounds.Copies.Statement.Packing
import LowerBounds.Copies.Statement.Secret
import LowerBounds.Copies.Statement.Collapse
/-! # Counting and copies

* `Net`: processes, a network attacker, worlds that do not hear each other, and the merging lemma.
* `Budget`: honest processes that never meet share one leakage budget, at any time and across copies.
* `Weighted`: the same for sessions of different sizes, each with its weight.
* `Filtered`: the same for parties that refuse some challenges by a public test.
* `Oracle`: the same bounds when the challenges come from one random oracle that all processes query.
* `Nonce`: two challenges on one nonce give the key.
* `Twin`: two worlds that can both finish one prepared nonce give the key.
* `Count`: what the tie between prepared nonces and quorums costs, as a game.
* `Robust`: sessions of several rounds under ROAST's rule, and prepared nonces across restarts.
* `Rules`: marks, windows, whole pieces and majorities.
* `Forms`: the number of roots of a difference of challenges, and a linear bound on the count.
* `Sizes`: rules that read only the sizes of sessions, and means over uniform sets.
* `Guess`: a guessed coalition forces the tie, and an engine for an honest majority needs one.
* `Paths`, `PathsAsked`: certificate paths, and the fresh signature that a fixed key must give after a cold start.
* `Burned`: the blocks of preprocessing that cheaters and the network spoil.
* `Packing`: how many values fit on a polynomial beside silent parties.
* `Secret`: rules that keep their quorums secret.
* `Collapse`: the live parties form a signer of their own. -/
