import Pingo.Statement.Refusals
import Pingo.Statement.ContentsWritten
import Pingo.Statement.Contents
import Pingo.Statement.Written
import Pingo.Statement.EngineRun
import Pingo.Statement.CompletesExact
import Pingo.Statement.Looped
import Pingo.Statement.Whole
import Pingo.Statement.Sized
import Pingo.Statement.Continuous
import Pingo.Statement.Engine
import Pingo.Statement.Completes
import Pingo.Statement.Numbers
import Pingo.Statement.Stock
import Pingo.Statement.Programs
import Pingo.Statement.Solvers

/-! # Pingo: local scores, checked on shares

Pingo is a threshold signer for the stock ML-DSA-65 verifier under an honest majority. As in Glaze, each active signer draws its
own nonce and has a score, and one joint test on the sum of the scores and a secret coin decides whether the responses are
released. A check on values that are shared from seeds, with no proof system, confines the score of each signer to a range that
a toss fixes. A lock on the responses opens only if the check passes.

**The parts**, each a folder with its own statement and theorems.
* `Seeds`: values from seeds, the toss, the lock and the masks of responses.
* `Relation` and `Squares`: the 37 equations, their soundness over the integers, and the entries of an honest signer.
* `Folding`: the equations as one check value, with coins from a hash.
* `Masks`: integer masks and their price in Rényi divergence.
* `Coin` and `Scores`: the coin, the window and the lack, and the bounds on one attempt.
* `Engine`: the computation of the masked coins.
* `Bound`: the terms and figures of the theorem of `proofs/pingo.md`.
* `Ramp`, `Rate` and `Programs` build on the game below: keys on ramps and coverings with the key check in integers, the chance
  that a deal passes it, and the draws in fixed point. `Calls` joins them for any number of calls.

**The game.** `Statement/Protocol` holds the nine steps as a scheme of the common threshold game, and `Statement/Exact` the exact
draws. `Statement/Inner` and `Statement/Wire` hold the reduction to the game on attempts of `JointTest`, and
`Statement/Claim` the claims on forgery. `Stock` and `Ramp` write dealers out, `Continuous` holds MLWE with continuous errors, and `Engine` and `Whole` put the engine in
place of the ideal coins. `Numbers` and `Sized` give figures, `Looped` and `Written` write the tilted draw as a loop, `Contents` counts
at complete contents, `Drawn` and `Programs` pass from exact draws to the integer programs, `Solvers` counts calls, and `Completes` follows an honest run.
Each file says what is ideal and what is a premise.

**The strongest forms.** There are `N` parties, at most `f` of them corrupt. A pool has `T ≥ 2 f + 1` signers, `T'` of them active in a block.
At the caps of `Statement/Sized` (`2¹²⁸` calls, where `proofs/pingo.md` allows `2¹⁸⁰`, `2⁷²` attempts and `2⁶⁴` blocks among them), forgery against the
protocol with its engine has a chance of at most `2^{-90.8} + 2⁻¹²² + 2^{0.688} R max(y, 2⁻¹⁹²)` under exact draws, and of at most
`2^{-91.6} + 2⁻¹²² + 2^{0.588} R max(y, 2⁻¹⁹²)` at the caps for `T - f` honest signers. Here `y` sums the advantages of the written solvers
(`Contents.StockLoopedSized`, `Ramp.CoverLooped`), times `1 + 2⁻²⁰⁰` or `1 + 2⁻¹⁴` on a ramp (`Contents.RampLooped`, `Contents.ContinuousLooped`).
`Rate.RampRated` and `Rate.StockRated` put numbers in place of `R`. With the integer programs for the draws of an attempt, the parts
`2^{-90.8}` and `2^{0.688}` grow to `2^{-90.756}` and `2^{0.732}`, and the others to `2^{-91.556}` and `2^{0.632}` (`Programs.OnRamp`, `OnStock`, `OnCover`).
With `R` in it the loss is at most 0.91 bit on a ramp and 1.165 bit on the stock row (`Programs.RatedRamp`, `Rate.StockPrograms`,
`Rate.ProgramBits`, and `Rate.RangedPrograms` with the test of range). `proofs/pingo.md` prints 0.34 to 0.59 bit by row, with the samplers and
without `R`. `Calls.Ranged` and `Calls.Stock` go furthest: they give the figures with the programs for any number of calls, with the terms in the calls written out.

**Limits of the claims on forgery.**
* The model has static corruption, classical calls of random oracles, a uniform matrix, one key from a dealer, ideal seeds and
  exact draws. In `Statement/Drawn`, `Statement/Programs`, `Programs/Statement`, `Rate/Statement/Programs` and `Calls` the draws of an attempt come
  from the integer programs, and those of key, masks, locks and bits stay exact. Key generation is not part of the model, and its
  terms are not in the bound. The dealer deals until the key check holds in real arithmetic, or in integers where a claim names
  that test. Restored state, timing, robustness and blame are not treated. Nothing is claimed above `f` corrupt parties: `T'` stores
  give the key, fewer do so on some rows, and `f + 1` open coins, masks and scores.
* The counts are read on the adversary's moves, refused ones too, and attempts count once for each list of step 2 that a signer is
  handed. Lists alone can pass the cap of `2⁷²`, and the figures then say nothing (`Witness/Split`).
* In `Statement/Claim` the coins are ideal, and the strings under twist, the dealer and what it hands out are parameters.
  `Statement/Sized` and `Statement/Written` fix them and add the engine. The lemma on computed rotations is proved for the printed
  program and enters through `Z` and `t`. The map from streams to the words that the program keeps is not claimed.
* Some forms differ from the specification, and no claim carries a bound across. Beside those that `Statement/Protocol` and
  `Statement/Engine` list, a cover is added modulo 256 in each byte and not by exclusive or, a commitment and its pads are
  separate points of the hash, so calls count otherwise, and cells under a view are named by the keeper and not by its slot.
* `Middle` ends in the game on attempts, and the decision problem of `Unforgeable` names no known problem. Both are steps. The ten
  rows on a ramp end in MLWE with a rounded secret or continuous errors at widths near 7.2 and 1.475. This is not ML-DSA-65's instance,
  and its distinguisher reads real numbers exactly. Stock pieces, which are sized for the stock row 5 of 5 alone, and the two coverings
  (`Ramp.CoverLooped`, with no bound on `R`) end in ML-DSA-65's MLWE. The keys of `proofs/pingo.md` on the three small families need
  listed active sets, while here the premises on a deal ask for each set of `T'` parties, so these keys have no claim.
* SelfTargetMSIS has the form with two calls of the hash (`World.stmsis65`). The step to the published form with one oracle
  (`Common.Ladder`) costs about `2⁻¹²⁸` at `2¹²⁸` calls, and its term is above `2⁻¹⁹²` at the count for `2⁷²` attempts (`PublishedPrice`). It is not in the bound.
* There are two notions. `Statement/Claim`, `Stock`, `Ramp`, `Continuous`, `Numbers`, `Engine`, `Whole`, `Sized`, `Looped`, `Written`, `Drawn` and
  `Statement/Programs`, with `Ramp/Statement/Table` and `Cover`, excuse a message once all honest members of
  one signer set have approved it, and a request that a party ignores (another form, or a set that is no signer set) counts as
  approved too. `Statement/Contents`, `Statement/ContentsWritten`, `Programs/Statement`, `Rate`, `Calls` and `Ramp/Statement/Written` hold the notion of
  `proofs/pingo.md`, which excuses a message only if these
  members bound one block to one content for it, up to collisions of digests and with the bounds of the claims that they restate.
  The excuse comes at Reveal, so the lock is not claimed for such a message. No claim bounds the number of signatures on an excused
  message. Messages have the pure format, so a signature on a pre-hashed message is no win.
* A draw from a named distribution counts as one step of the reduction. Among these are the majorant of the masks, the honest
  total, discrete Gaussians, the pieces of a deal, uniform tables, which stand for cells that are drawn when they are first read,
  and the tilted draw, for which `Statement/Looped` writes a loop with a cap. The solver of `proofs/pingo.md` makes an ordinary draw in its
  place, or one of at most 64 heavy draws. A look-up in a table counts as one step, and a loop over all numbers as a loop over
  those in use. The claims count calls of FIPS 204's hash only (`Statement/Solvers`), and not the tables that stand for the protocol's hashes. Moves on the ideal resources are not counted, and no figure prices the
  work of the solvers, which reaches `2⁸⁹` matrices in the loop, as a mean at the listed depth, and `2^{38.4}` known bits for one start.
  Read per unit of work, `y` is then far above `2⁻¹⁹²` (`Statement/Numbers`).
* The factor `R` is one over the chance that one deal passes the key check. No claim of these files bounds it, and their witnesses
  show only that single small deals pass. The folder `Rate` bounds it for the program Shape, by 1.039 to 1.131 on the ten rows on a ramp
  and by 1.35 on the stock row.
  In `proofs/pingo.md` the letter `R` counts key generations.
* Strings that are all void meet the premises of `Statement/Claim`, and then nobody signs. The printed strings are void with
  chance at most `2⁻¹⁸⁰`. `Statement/Completes`, `CompletesExact`, `Refusals` and `EngineRun` say why an honest run stops and bound some of
  the reasons. In the game on attempts `Witness.window_rate` bounds the chance that one honest attempt with exact draws misses the window. No claim gives the rate of a run.
  Witnesses show that proper families sign with a chance above zero, on ideal coins and, on a ramp under the dealers of the claims, with the engine and the programs
  (`Witness/Signs/All`), on a path so rare that a guess meets it too.
* The bit `cannot prove` of the game on attempts is not used. A failed honest proof is priced in `Middle`, from the facts on the
  draws in `Statement/Drawn`. -/
