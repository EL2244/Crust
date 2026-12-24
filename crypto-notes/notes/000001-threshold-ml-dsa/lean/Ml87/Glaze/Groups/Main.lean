import Ml87.Glaze.Groups.Proof.Argument.Lemma
import Ml87.Glaze.Groups.Proof.Argument.Main
import Ml87.Glaze.Groups.Proof.Board
import Ml87.Glaze.Groups.Proof.Check.Main
import Ml87.Glaze.Groups.Proof.Draws.Join
import Ml87.Glaze.Groups.Proof.Draws.Main
import Ml87.Glaze.Groups.Proof.Draws.Whole
import Ml87.Glaze.Groups.Proof.Early.Main
import Ml87.Glaze.Groups.Proof.Engine.Fits
import Ml87.Glaze.Groups.Proof.Engine.Gives
import Ml87.Glaze.Groups.Proof.Engine.HonestMain
import Ml87.Glaze.Groups.Proof.Engine.Layout
import Ml87.Glaze.Groups.Proof.Engine.Main
import Ml87.Glaze.Groups.Proof.Engine.Room
import Ml87.Glaze.Groups.Proof.Figures.Main
import Ml87.Glaze.Groups.Proof.Fixed.Main
import Ml87.Glaze.Groups.Proof.Heavy.Control
import Ml87.Glaze.Groups.Proof.Heavy.Main
import Ml87.Glaze.Groups.Proof.Honest.Main
import Ml87.Glaze.Groups.Proof.Key.Ends
import Ml87.Glaze.Groups.Proof.Key.Guess
import Ml87.Glaze.Groups.Proof.Key.Parts
import Ml87.Glaze.Groups.Proof.Names.Main
import Ml87.Glaze.Groups.Proof.Names.Seeds
import Ml87.Glaze.Groups.Proof.Pool.Main
import Ml87.Glaze.Groups.Proof.Premises.Main
import Ml87.Glaze.Groups.Proof.Relation.Main
import Ml87.Glaze.Groups.Proof.Ripple.Main
import Ml87.Glaze.Groups.Proof.Runs.Accepts
import Ml87.Glaze.Groups.Proof.Runs.Controls
import Ml87.Glaze.Groups.Proof.Runs.Driven
import Ml87.Glaze.Groups.Proof.Runs.Lax
import Ml87.Glaze.Groups.Proof.Runs.Main
import Ml87.Glaze.Groups.Proof.Runs.Near
import Ml87.Glaze.Groups.Proof.Runs.OnEngine
import Ml87.Glaze.Groups.Proof.Runs.Replies
import Ml87.Glaze.Groups.Proof.Trials.Main
import Ml87.Glaze.Groups.Proof.Whole.Main
import Ml87.Glaze.Groups.Proof.Whole.OnEngine
import Ml87.Glaze.Groups.Proof.Whole.OnWire
import Ml87.Glaze.Groups.Proof.Whole.Refused
import Ml87.Glaze.Groups.Proof.Whole.Tame
import Ml87.Glaze.Groups.Proof.Whole.ToBoard
import Ml87.Glaze.Groups.Proof.Wire.HonestMain
import Ml87.Glaze.Groups.Proof.Wire.Main
import Ml87.Glaze.Groups.Proof.Wire.Top
import Ml87.Glaze.Groups.Statement
/-! # Glaze, joined, on small groups: the theorems

Theorem H of proofs/glaze-groups.md for the dealer of specs/glaze-groups.md, in variants, with Lemmas H1 to H3. The rows are 140 to 149, and with the same check ahead 151, 153 and 161 to 167. `Wire.secure` and `Wire.withCode` have the
pools on the engine's real messages, and `Engine.secure`, `Engine.closed`, `Engine.inNumbers` and `Engine.withCode` on its ideal channels. The claims with samplers or code are Corollary A1 as Theorem H carries it. `overSession`, `closed` and
`inNumbers` have an ideal session, which the engine's theorem does not realize. The forms under `Refused`, `Wire.strictWithCode` and `swapsDrawn` read a stricter win. In the others, one command to move the key, to one honest party with nobody
corrupt, makes the key count as lost, though the party refuses it. `Statement.lean` names the files that hold what is proper to this folder. The others are
copies of `Ml87/Glaze/Joined` with its namespaces, so no module may import both a copy and its source.

**Model.** A trusted dealer, static corruption of fewer than `T` parties, a classical adversary, random oracles on typed inputs, steps that run whole on the latest state. The win is a signature on a message that no honest party
approved, and one approval, for any set, excuses a message. The cap on attempts counts requests, refused ones too. The ends are SelfTargetMSIS of ML-DSA-87 with two calls of the hash and MLWE with continuous errors on both sides, at the
deviations 0.7 and 0.45, or 1 and 0.663 on row 149. This is an assumption of its own, with no ending at integer errors. The model reads at most 256 bytes in SampleInBall, and the term of about `q 2⁻³³¹` for a verifier that reads on is in no bound.
The claims on the engine also end at five instances of ring-LWE and module-LWE, and those on real messages at a PRF under many keys and at collisions of a hash. The last term reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them, and no claim shows that the network of this reduction is in the form that `Centred/Game/OnCalls` asks. No security level is claimed: "at ML-DSA-87" names the verifier and the format alone.

**The bounds do not reach category 5.** The secret of MLWE is the part of the key that `T - 1` parties lack, given all known values, and it is narrower than a key of ML-DSA-87 (1.41 on both parts). At any key the argument costs
`Q/2^192.5` for `Q` calls, each attempt `2^-157.8`, and each run of the engine `2^-130.7`. The factor on the lattice terms is read from `2⁻¹⁹²` up, which is not the floor of a bound.

**Still ideal.** The dealer's Gaussian draws and the masks are exact in all claims, so the price `2^-71.5` of the key's draws is in no bound. A party keeps its copies as values and forms each rest by the one sum of the specification, on
unbounded integers, so Keys, Load, Drawn, tags, the walk over all sets, the own key, the digest over a party's seeds, verdicts and the places of rejected draws are outside. The private draws of honest parties are exact, but in the claims with samplers or code, where the words of programs are uniform. Under `Engine` the
channels, echoes, tosses and reference string with the escrow matrices are ideal. Under `Wire` digests, tags, commitments and tosses are real, while nonces, coins, the reference string and the keys of honest pairs stay ideal, so the write of
Lemma F is in no game and no game reads `guess`. There a call of the engine's oracle `G` counts as a move, and a member passes if the first honest member passed. Under both, openings have no pads and the adversary names the pad of the key step.
The hedge and restarts are outside. The network names each pool.

**Figures against proofs/glaze-groups.md.** `Z - 1` is at most `0.305 · 2⁻⁷²` (there: up to 0.260), a failed honest proof `2⁻¹⁶¹` (there: `2^-165.1`), and the
factor `2^0.528 R`, or `2^1.108 R` with the programs of the code, beside `(1 + 2⁻¹⁴) e^Λ` (there: under 0.49 bit
in all). Seeds cost `R (q + d 2^(N + 2))/2²⁵⁶ + (1 - 1/R)^d` for `d` deals (there: `R Q_h 2⁻²⁴⁶`). At the caps the attempts cost `2^-85.8`. The count `Q` is `q
+ 2²³ (qM + 1) + 2²¹ Qa` for `q` oracle calls, `qM` other moves and `Qa` attempts. The order is 5,975, the
loop has `2²⁴ - 2` rounds, the count of tests is `9 Qa`, and the engine has `32 N + 2 r (a + 3)` advantages for `r` runs and `a` honest parties.
**The rate `R`** is free here. Some finite rate is shown, and the 0.03 bit of that file is an estimate. The term `(1
- 1/R)^d` needs `d ≥ 12` at `R = 1.021` to fall under `2⁻⁶⁴`.

**Work** is not counted, but for the solver's calls of the hash. Beside pick loop, extraction, heavy draws and real messages, the solver makes one deal of up to
`2^24.9` copies and `2^36.8` draws, rounds up to `2^22.7` real values, and
answers a call on fresh bytes with up to 53,155 seeds. The yardstick `2¹⁹²` is where the bounds read `max (2⁻¹⁹², x)`. No claim says what a solver can do in so many steps, or which term leads. At `2⁷²` attempts in the priced pools of the rows 140 to 149 the engine has `2^60.5` to `2^62.6` runs and `2^65.5` to `2^68.5` advantages, each for a solver that runs the adversary and draws a key that passes
the check on all sets. Pools of one block need up to `2^74.6` runs, past the cap of `Engine.inNumbers`. On the yardstick these advantages have content only under `2^123.5` to `2^126.5` steps of the adversary, and on real messages under `2^121.3` to `2^123.5` steps or `2^88.5` to `2^90.7` calls of `G`. The length of tags is free.

**No claim covers** key generation (Corollary H1), the dealer of Theorem G5 (b), the tossed proof, the form modulo `q`, the modes spared and late, pools of
finished coins and row 152, adaptive or quantum adversaries, strong unforgeability, a rate of signing
(signing is shown with a positive chance, on a constant hash, by an attempt that the shares of another key pass too), a bound on `R`, an honest run with programs, a control
that wins on the engine, counts of tries and second draws, a tie to the crate beyond its printed variances, weights and derived numbers, or the step from typed
inputs to bytes. -/
namespace Ml87.Glaze.Groups

theorem windows : _root_.Glaze.Game.Joined.Groups.Windows := _root_.Glaze.Game.Joined.Groups.windows
theorem classes : _root_.Glaze.Game.Joined.Groups.Classes := _root_.Glaze.Game.Joined.Groups.classes
theorem budgets : _root_.Glaze.Game.Joined.Groups.Budgets := _root_.Glaze.Game.Joined.Groups.budgets
theorem vectors : _root_.Glaze.Game.Joined.Groups.Vectors := _root_.Glaze.Game.Joined.Groups.vectors
theorem splits : _root_.Glaze.Game.Joined.Groups.Splits := _root_.Glaze.Game.Joined.Groups.splits
theorem hides : _root_.Glaze.Game.Joined.Groups.Hides := _root_.Glaze.Game.Joined.Groups.hides
theorem parts : _root_.Glaze.Game.Joined.Groups.Parts := _root_.Glaze.Game.Joined.Groups.parts
theorem guess : _root_.Glaze.Game.Joined.Groups.Guess := _root_.Glaze.Game.Joined.Groups.guess
theorem embeds : _root_.Glaze.Game.Joined.Groups.Embeds := _root_.Glaze.Game.Joined.Groups.embeds
theorem meets : _root_.Glaze.Game.Joined.Meets := _root_.Glaze.Game.Joined.meets
theorem toKeyOnly : _root_.Glaze.Game.Joined.ToKeyOnly := _root_.Glaze.Game.Joined.toKeyOnly
theorem forgerCounts : _root_.Glaze.Game.Joined.ForgerCounts := _root_.Glaze.Game.Joined.forgerCounts
theorem ends : _root_.Glaze.Game.Joined.Ends := _root_.Glaze.Game.Joined.ends
theorem realizes : _root_.Glaze.Game.Joined.Realizes := _root_.Glaze.Game.Joined.realizes
theorem ideally : _root_.Glaze.Game.Joined.Ideally := _root_.Glaze.Game.Joined.ideally
theorem recastCounts : _root_.Glaze.Game.Joined.RecastCounts := _root_.Glaze.Game.Joined.recastCounts
theorem lifts : _root_.Glaze.Game.Joined.Lifts := _root_.Glaze.Game.Joined.lifts
theorem lemmaA3 : _root_.Glaze.Game.Joined.LemmaA3 := _root_.Glaze.Game.Joined.lemmaA3
theorem argues : _root_.Glaze.Game.Joined.Argues := _root_.Glaze.Game.Joined.argues
theorem earlyOrder : _root_.Glaze.Game.Joined.EarlyOrder := _root_.Glaze.Game.Joined.earlyOrder
theorem derived : _root_.Glaze.Game.Joined.Derived := _root_.Glaze.Game.Joined.derived
theorem figured : _root_.Glaze.Game.Joined.Figured := _root_.Glaze.Game.Joined.figured
theorem specFigured : _root_.Glaze.Game.Joined.SpecFigured := _root_.Glaze.Game.Joined.specFigured
theorem rippled : _root_.Glaze.Game.Joined.Rippled := _root_.Glaze.Game.Joined.Rip.rippled
theorem keyFree : _root_.Glaze.Game.Joined.KeyFree := _root_.Glaze.Game.Joined.keyfree
theorem programmed : _root_.Glaze.Game.Joined.Programmed := _root_.Glaze.Game.Joined.programmed
theorem checkSound : _root_.Glaze.Game.Joined.CheckSound := _root_.Glaze.Game.Joined.checkSound
theorem checkShort : _root_.Glaze.Game.Joined.CheckShort := _root_.Glaze.Game.Joined.checkShort
theorem listSound : _root_.Glaze.Game.Joined.ListSound := _root_.Glaze.Game.Joined.listSound
theorem testsMet : _root_.Glaze.Game.Joined.TestsMet := _root_.Glaze.Game.Joined.testsMet
theorem tableFits : _root_.Glaze.Game.Joined.TableFits := _root_.Glaze.Game.Joined.tableFits
theorem rowsMeet : _root_.Glaze.Game.Joined.RowsMeet := _root_.Glaze.Game.Joined.rowsMeet
theorem checkDecides : _root_.Glaze.Game.Joined.CheckDecides := _root_.Glaze.Game.Joined.checkDecides
theorem Heavy.accepts : _root_.Glaze.Game.Joined.Heavy.Accepts := _root_.Glaze.Game.Joined.Heavy.accepts
theorem Heavy.serves : _root_.Glaze.Game.Joined.Heavy.Serves := _root_.Glaze.Game.Joined.Heavy.serves
theorem Heavy.tolerates : _root_.Glaze.Game.Joined.Heavy.Tolerates := _root_.Glaze.Game.Joined.Heavy.tolerates
theorem Heavy.specifies : _root_.Glaze.Game.Joined.Heavy.Specifies := _root_.Glaze.Game.Joined.Heavy.specifies
theorem Heavy.plainFails : _root_.Glaze.Game.Joined.Heavy.PlainFails := _root_.Glaze.Game.Joined.Heavy.plainFails
theorem names : _root_.Glaze.Game.Joined.Names := _root_.Glaze.Game.Joined.names
theorem seeds : _root_.Glaze.Game.Joined.Seeds := _root_.Glaze.Game.Joined.seeds
theorem loads : _root_.Glaze.Game.Joined.Loads := _root_.Glaze.Game.Joined.loads
theorem sameCaps : _root_.Glaze.Game.Joined.SameCaps := _root_.Glaze.Game.Joined.sameCaps
theorem toBoard : _root_.Glaze.Game.Joined.ToBoard := _root_.Glaze.Game.Joined.toBoard
theorem boarded : _root_.Glaze.Game.Joined.Boarded := _root_.Glaze.Game.Joined.overBoard
theorem defers : _root_.Glaze.Game.Joined.Defers := _root_.Glaze.Game.Joined.defers
theorem early : _root_.Glaze.Game.Joined.Early := _root_.Glaze.Game.Joined.early_late
theorem overSession : _root_.Glaze.Game.Joined.OverSession := _root_.Glaze.Game.Joined.overSession
theorem closed : _root_.Glaze.Game.Joined.Closed := _root_.Glaze.Game.Joined.closed
theorem inNumbers : _root_.Glaze.Game.Joined.InNumbers := _root_.Glaze.Game.Joined.inNumbers
theorem Engine.fits : _root_.Glaze.Game.Joined.OnEngine.Fits := _root_.Glaze.Game.Joined.OnEngine.fits
theorem Engine.room : _root_.Glaze.Game.Joined.OnEngine.Room := _root_.Glaze.Game.Joined.OnEngine.room
theorem Engine.gives : _root_.Glaze.Game.Joined.OnEngine.Gives := _root_.Glaze.Game.Joined.OnEngine.gives
theorem Engine.ordered : _root_.Glaze.Game.Joined.OnEngine.Ordered := _root_.Glaze.Game.Joined.OnEngine.ordered
theorem Engine.toSession : _root_.Glaze.Game.Joined.OnEngine.ToSession := _root_.Glaze.Game.Joined.OnEngine.toSession
theorem Engine.secure : _root_.Glaze.Game.Joined.OnEngine.Secure := _root_.Glaze.Game.Joined.OnEngine.secure
theorem Engine.closed : _root_.Glaze.Game.Joined.OnEngine.Closed := _root_.Glaze.Game.Joined.OnEngine.closed
theorem Engine.inNumbers : _root_.Glaze.Game.Joined.OnEngine.InNumbers := _root_.Glaze.Game.Joined.OnEngine.inNumbers
theorem Refused.swaps : _root_.Glaze.Game.Joined.Refused.Swaps := _root_.Glaze.Game.Joined.Refused.swaps
theorem Refused.closed : _root_.Glaze.Game.Joined.Refused.Closed := _root_.Glaze.Game.Joined.Refused.closed
theorem Refused.inNumbers : _root_.Glaze.Game.Joined.Refused.InNumbers := _root_.Glaze.Game.Joined.Refused.inNumbers
theorem Refused.engineClosed : _root_.Glaze.Game.Joined.Refused.EngineClosed := _root_.Glaze.Game.Joined.Refused.engineClosed
theorem Refused.engineInNumbers : _root_.Glaze.Game.Joined.Refused.EngineInNumbers := _root_.Glaze.Game.Joined.Refused.engineInNumbers
theorem correct : _root_.Glaze.Game.Joined.Correct := _root_.Glaze.Game.Joined.correct
theorem runs : _root_.Glaze.Game.Joined.Runs := _root_.Glaze.Game.Joined.runs
theorem signsUnder : _root_.Glaze.Game.Joined.SignsUnder := _root_.Glaze.Game.Joined.signsUnder
theorem correctOnBoard : _root_.Glaze.Game.Joined.Correct₂ := _root_.Glaze.Game.Joined.correct₂
theorem runsOnBoard : _root_.Glaze.Game.Joined.Runs₂ := _root_.Glaze.Game.Joined.runs₂
theorem accepts : _root_.Glaze.Game.Joined.Accepts := _root_.Glaze.Game.Joined.accepts
theorem anyReplies : _root_.Glaze.Game.Joined.AnyReplies := _root_.Glaze.Game.Joined.anyReplies
theorem runsArgued : _root_.Glaze.Game.Joined.Runs₃ := _root_.Glaze.Game.Joined.runs₃
theorem signsArgued : _root_.Glaze.Game.Joined.Signs₃ := _root_.Glaze.Game.Joined.signs₃
theorem signsNamed : _root_.Glaze.Game.Joined.SignsNamed := _root_.Glaze.Game.Joined.signsNamed
theorem signsDealt : _root_.Glaze.Game.Joined.SignsDealt := _root_.Glaze.Game.Joined.signsDealt
theorem recovers : _root_.Glaze.Game.Joined.Recovers := _root_.Glaze.Game.Joined.recovers
theorem thresholdAlone : _root_.Glaze.Game.Joined.ThresholdAlone := _root_.Glaze.Game.Joined.thresholdAlone
theorem laxForged : _root_.Glaze.Game.Joined.LaxForged := _root_.Glaze.Game.Joined.laxForged
theorem laxForgedArgued : _root_.Glaze.Game.Joined.LaxForged₃ := _root_.Glaze.Game.Joined.laxForged₃
theorem twiceShows : _root_.Glaze.Game.Joined.TwiceShows := _root_.Glaze.Game.Joined.twiceShows
theorem ringExact : _root_.Glaze.Game.Joined.RingExact := _root_.Glaze.Game.Joined.ringExact
theorem fewerPass : _root_.Glaze.Game.Joined.FewerPass := _root_.Glaze.Game.Joined.fewerPass
theorem ringCatches : _root_.Glaze.Game.Joined.RingCatches := _root_.Glaze.Game.Joined.ringCatches
theorem falseTotal : _root_.Glaze.Game.Joined.FalseTotal := _root_.Glaze.Game.Joined.falseTotal
theorem falseCaught : _root_.Glaze.Game.Joined.FalseCaught := _root_.Glaze.Game.Joined.falseCaught
theorem freeMask : _root_.Glaze.Game.Joined.FreeMask := _root_.Glaze.Game.Joined.freeMask
theorem twoLeavesShow : _root_.Glaze.Game.Joined.TwoLeavesShow := _root_.Glaze.Game.Joined.twoLeavesShow
theorem redrawn : _root_.Glaze.Game.Joined.Redrawn := _root_.Glaze.Game.Joined.redraws
theorem copies : _root_.Glaze.Game.Joined.Copies := _root_.Glaze.Game.Joined.copies
theorem redrawnCounts : _root_.Glaze.Game.Joined.RedrawnCounts := _root_.Glaze.Game.Joined.redrawnCounts
theorem priced : _root_.Glaze.Game.Joined.Priced := _root_.Glaze.Game.Joined.priced
theorem programsMeet : _root_.Glaze.Game.Joined.ProgramsMeet := _root_.Glaze.Game.Joined.programsMeet
theorem seriesSharp : _root_.Glaze.Game.Joined.SeriesSharp := _root_.Glaze.Game.Joined.seriesSharp
theorem sampled : _root_.Glaze.Game.Joined.Sampled := _root_.Glaze.Game.Joined.sampledBoard
theorem withSamplers : _root_.Glaze.Game.Joined.WithSamplers := _root_.Glaze.Game.Joined.withSamplers
theorem withCode : _root_.Glaze.Game.Joined.WithCode := _root_.Glaze.Game.Joined.withCode
theorem swapsDrawn : _root_.Glaze.Game.Joined.SwapsDrawn := _root_.Glaze.Game.Joined.swapsDrawn
theorem Engine.withSamplers : _root_.Glaze.Game.Joined.OnEngine.WithSamplers := _root_.Glaze.Game.Joined.OnEngine.withSamplers
theorem Engine.withCode : _root_.Glaze.Game.Joined.OnEngine.WithCode := _root_.Glaze.Game.Joined.OnEngine.withCode
theorem signsDriven : _root_.Glaze.Game.Joined.SignsDriven := _root_.Glaze.Game.Joined.signsDriven
theorem Engine.plays : _root_.Glaze.Game.Joined.OnEngine.Plays := _root_.Glaze.Game.Joined.OnEngine.plays
theorem Engine.signs : _root_.Glaze.Game.Joined.OnEngine.Signs := _root_.Glaze.Game.Joined.engineSigns
theorem earlyPlays : _root_.Glaze.Game.Joined.EarlyPlays := _root_.Glaze.Game.Joined.earlyPlays
theorem Wire.toSession : _root_.Glaze.Game.Joined.OnEngine.Wire.ToSession := _root_.Glaze.Game.Joined.OnEngine.Wire.toSession
theorem Wire.ordered : _root_.Glaze.Game.Joined.OnEngine.Wire.Ordered := _root_.Glaze.Game.Joined.OnEngine.Wire.ordered
theorem Wire.secure : _root_.Glaze.Game.Joined.OnEngine.Wire.Secure := _root_.Glaze.Game.Joined.OnEngine.Wire.secure
theorem Wire.withCode : _root_.Glaze.Game.Joined.OnEngine.Wire.WithCode := _root_.Glaze.Game.Joined.OnEngine.Wire.withCode
theorem Wire.strictWithCode : _root_.Glaze.Game.Joined.OnEngine.Wire.StrictWithCode := _root_.Glaze.Game.Joined.OnEngine.Wire.strictWithCode
theorem Wire.small : _root_.Glaze.Game.Joined.OnEngine.Wire.Small := _root_.Glaze.Game.Joined.OnEngine.Wire.small
theorem Wire.playable : _root_.Glaze.Game.Joined.OnEngine.Wire.Playable := _root_.Glaze.Game.Joined.OnEngine.Wire.Honest.playable
theorem Wire.signs : _root_.Glaze.Game.Joined.OnEngine.Wire.Signs := _root_.Glaze.Game.Joined.OnEngine.Wire.Honest.signs

end Ml87.Glaze.Groups
