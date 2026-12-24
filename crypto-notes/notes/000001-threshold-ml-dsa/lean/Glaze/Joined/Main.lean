import Glaze.Joined.Proof.Argument.Lemma
import Glaze.Joined.Proof.Argument.Main
import Glaze.Joined.Proof.Board
import Glaze.Joined.Proof.Check.Main
import Glaze.Joined.Proof.Core.Main
import Glaze.Joined.Proof.Draws.Join
import Glaze.Joined.Proof.Draws.Main
import Glaze.Joined.Proof.Draws.Whole
import Glaze.Joined.Proof.Early.Main
import Glaze.Joined.Proof.Ends.Main
import Glaze.Joined.Proof.Engine.Fits
import Glaze.Joined.Proof.Engine.Gives
import Glaze.Joined.Proof.Engine.HonestMain
import Glaze.Joined.Proof.Engine.Layout
import Glaze.Joined.Proof.Engine.Main
import Glaze.Joined.Proof.Engine.Room
import Glaze.Joined.Proof.Figures.Main
import Glaze.Joined.Proof.Fixed.Main
import Glaze.Joined.Proof.Heavy.Control
import Glaze.Joined.Proof.Heavy.Main
import Glaze.Joined.Proof.Honest.Main
import Glaze.Joined.Proof.Names.Main
import Glaze.Joined.Proof.Names.Seeds
import Glaze.Joined.Proof.Pool.Main
import Glaze.Joined.Proof.Premises.Main
import Glaze.Joined.Proof.Relation.Main
import Glaze.Joined.Proof.Ripple.Main
import Glaze.Joined.Proof.Runs.Accepts
import Glaze.Joined.Proof.Runs.Controls
import Glaze.Joined.Proof.Runs.Driven
import Glaze.Joined.Proof.Runs.Lax
import Glaze.Joined.Proof.Runs.Main
import Glaze.Joined.Proof.Runs.Near
import Glaze.Joined.Proof.Runs.OnEngine
import Glaze.Joined.Proof.Runs.Replies
import Glaze.Joined.Proof.Trials.Main
import Glaze.Joined.Proof.Whole.Main
import Glaze.Joined.Proof.Whole.OnEngine
import Glaze.Joined.Proof.Whole.OnWire
import Glaze.Joined.Proof.Whole.Refused
import Glaze.Joined.Proof.Whole.Tame
import Glaze.Joined.Proof.Whole.ToBoard
import Glaze.Joined.Proof.Wire.HonestMain
import Glaze.Joined.Proof.Wire.Main
import Glaze.Joined.Proof.Wire.Top
import Glaze.Joined.Statement
/-! # The joined form of Glaze on ML-DSA-65: the theorems

Theorem A of proofs/glaze-joined.md for specs/glaze-joined.md, on the rows 211 to 214, in variants. `Wire.secure` and `Wire.withCode` have the pools on the engine's real messages, and `Engine.secure`, `Engine.closed`,
`Engine.inNumbers` and `Engine.withCode` on its ideal channels. The claims with samplers or code are Corollary A1. `overSession`, `closed` and
`inNumbers` have an ideal session, which the engine's theorem does not realize. The forms under `Refused`, `Wire.strictWithCode` and `swapsDrawn` read a stricter win. In the others, one command to move the key, to one honest party with nobody corrupt,
makes the key count as lost, though the party refuses it. `Statement.lean` gives the map of the layers.

**Model.** A trusted dealer, static corruption of fewer than `T` parties, a classical adversary, random oracles on typed inputs, steps that run whole on the latest state. The win is a signature on a message that no
honest party approved, and one approval, for any set, excuses a message. The cap on attempts counts requests, refused ones too. The ends are SelfTargetMSIS of ML-DSA-65 with two calls of the hash and MLWE on a grid near the
deviations 7.2 and 1.475, which is an assumption of its own and not ML-DSA-65's instance. The claims on the engine also end at five instances of ring-LWE and module-LWE, and those on real messages
at a PRF under many keys and at collisions of a hash. The last term reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them, and no claim shows that the network of this reduction is in the form that `Centred/Game/OnCalls` asks. No security level is claimed.

**Still ideal.** The private draws of honest parties are exact, but in the claims with samplers or code (Corollary A1), where the words of programs are uniform. No draw has a seed. The dealer's Gaussian draws and the masks stay exact in all claims. At `T < N` each row is taken with unrounded variances and with those of the specified deal (`Witness/Dealt`). Under `Engine` the channels, echoes, tosses and
reference string with the escrow matrices are ideal. Under `Wire` digests, tags, commitments and tosses are real, while nonces, coins, the reference string and the keys of honest pairs stay ideal, so the terms of
lemma A6 for pair keys and for the seed of the matrices are in no claim. There a call of the engine's oracle `G` counts as a move, which weighs `2²³` in the total of calls, and a member passes if the first honest member passed, so no other member tests the last tags. Under both, openings have no pads and the adversary names the pad of the key step, so the step to
real pads under the PRF is in no claim. The hedge, restarts and the own keys are outside. The network names each pool.

**Figures against proofs/glaze-joined.md.** `Z - 1` is at most `0.3 · 2⁻⁷²` (there: 0.273), a failed honest proof `2⁻¹⁶³` (there: `2⁻¹⁶⁵`), and the factor
`2^0.521 R`, or `2^0.671 R` with the programs of the code (there: under 0.49 bit). At the caps the attempts cost
`2^-87.8` (there: `2^-89.6`). The count `Q` is `q + 2²³ (qM + 1) + 2²¹ Qa` for `q` oracle calls, `qM` other moves and `Qa` attempts. In the forms in numbers on
the engine, its advantages stand under its factor, with tails under `2⁻⁷⁰`. The order is 5,975. The loop has `2²⁴ - 2` rounds and needs no measured share. The
count of tests is `Qa` (there: `h Qa / K`). The engine has `32 N + 2 r (h + 3)` advantages.
**The rate `R`** is free. Some finite rate is shown, and the 0.03 bit of that file is an estimate. The term `(1 - 1/R)^d` needs `d ≥ 12` at `R = 1.021` to fall under `2⁻⁶⁴`.

**Work** is not counted, but for the solver's calls of the hash. For each attempt the solver runs the pick loop, about 213 runs of the steering in the mean at
the cap of Lemma A9 there on the share of admissible challenges, and up to `2²⁴ - 2`, each over `2¹⁴` offsets. It extracts
for each party, member and block, and answers a call under a seed of the deal with up to `2^41.5` steps, which passes `2¹⁹²` from about `2¹⁵⁰` calls on. It may make `2³⁴ Qa` calls whatever the adversary makes. Two
draws of the heavy sampler have no program. The cut is a free function that the solver runs, and outside the closed forms so are rules, heavy draws and shape. At `2⁷²` attempts in full pools the engine has `2^59.2` to `2^61.1`
runs and `2^63.9` to `2^66.9` advantages, each for a solver that runs the adversary and draws a key that passes. Pools of one block need up to `2^71.7` runs, past the cap of `Engine.inNumbers`. The yardstick of `2¹⁹²` steps
matches the floor `2⁻¹⁹²` under the lattice advantages and names no level, and the printed bounds have higher floors (`Q/2^192.5`, `Qa/2^159.8`, and `2^-130.7` for each run of the engine). On it the engine's
advantages have content only under `2¹²⁵` to `2¹²⁸` steps of the adversary, at or under the cap of `Engine.inNumbers`. On real messages the engine has `8,192 + 262 r` advantages, `2^67.3` to `2^69.1` in full pools, a call of `G` makes each solver draw a toss of `2^32.8` entries, and the PRF serves up to
`2^61.8` to `2^65.6` keys, where Lemma F of proofs/glaze.md has one channel key for each honest pair. There the engine's terms have content only under `2¹²³` to
`2¹²⁵` steps or `2⁹⁰` to `2⁹²` calls of `G`, while the cap `2¹⁸⁰` admits `2¹⁵⁷` such calls. The length of tags is free: at a total of
`2¹²⁸` guesses cost `2⁻¹³⁶` with tags of 256 bits and `2⁻⁸` with 128 bits, and at `2¹⁸⁰` they cost `2⁻⁸⁴` with 256 bits. From which count on a term leads the others depends on the cost of the problems, which no claim gives.

**No claim covers** key generation (Corollary A2), adaptive or quantum adversaries, strong unforgeability, a rate of signing (signing is shown with a positive chance, on a constant hash, by an attempt that the shares of another key pass too, at exact draws, and on the engine along one path with one pool, nobody corrupt and tosses of weight zero), an honest run with programs, counts of tries and of second draws (which the build opens and no game here shows), a tie of the programs as a whole to the crate (they are copied by hand, and ties/Refine/GlazeJoined joins starting values, score, the values of a key and the exponent and power of the coin alone), a control that wins on the engine, a bound on `R`, the step from typed inputs to bytes, or the printed last sum of the table of the test. -/
namespace Glaze.Joined

theorem forges : Game.Joined.Forges := _root_.Glaze.Game.Joined.forges
theorem forgerCalls : Game.Joined.ForgerCalls := _root_.Glaze.Game.Joined.forgerCalls
theorem failsAtPick : Game.Joined.FailsAtPick := _root_.Glaze.Game.Joined.failsAtPick
theorem meets : Game.Joined.Meets := _root_.Glaze.Game.Joined.meets
theorem exactCovers : Game.Joined.ExactCovers := _root_.Glaze.Game.Joined.exactCovers
theorem toKeyOnly : Game.Joined.ToKeyOnly := _root_.Glaze.Game.Joined.toKeyOnly
theorem forgerCounts : Game.Joined.ForgerCounts := _root_.Glaze.Game.Joined.forgerCounts
theorem ends : Game.Joined.Ends := _root_.Glaze.Game.Joined.ends
theorem realizes : Game.Joined.Realizes := _root_.Glaze.Game.Joined.realizes
theorem testSound : Game.Joined.TestSound := _root_.Glaze.Game.Joined.testSound
theorem oneFraction : Game.Joined.OneFraction := _root_.Glaze.Game.Joined.oneFraction
theorem seventhPasses : Game.Joined.SeventhPasses := _root_.Glaze.Game.Joined.seventhPasses
theorem oneTrial : Game.Joined.OneTrial := _root_.Glaze.Game.Joined.oneTrial
theorem maskSpread : Game.Joined.MaskSpread := _root_.Glaze.Game.Joined.maskSpread
theorem trialFigures : Game.Joined.TrialFigures := _root_.Glaze.Game.Joined.trialFigures
theorem ideally : Game.Joined.Ideally := _root_.Glaze.Game.Joined.ideally
theorem recastCounts : Game.Joined.RecastCounts := _root_.Glaze.Game.Joined.recastCounts
theorem ranges : Game.Joined.Ranges := _root_.Glaze.Game.Joined.ranges
theorem lifts : Game.Joined.Lifts := _root_.Glaze.Game.Joined.lifts
theorem keyLifts : Game.Joined.KeyLifts := _root_.Glaze.Game.Joined.keyLifts
theorem lemmaA3 : Game.Joined.LemmaA3 := _root_.Glaze.Game.Joined.lemmaA3
theorem argues : Game.Joined.Argues := _root_.Glaze.Game.Joined.argues
theorem earlyOrder : Game.Joined.EarlyOrder := _root_.Glaze.Game.Joined.earlyOrder
theorem nearHaarTamed : Game.Joined.NearHaarTamed := _root_.Glaze.Game.Joined.nearHaarTamed
theorem derived : Game.Joined.Derived := _root_.Glaze.Game.Joined.derived
theorem figured : Game.Joined.Figured := _root_.Glaze.Game.Joined.figured
theorem specFigured : Game.Joined.SpecFigured := _root_.Glaze.Game.Joined.specFigured
theorem reading : Game.Joined.Reading := _root_.Glaze.Game.Joined.readingHolds
theorem rippled : Game.Joined.Rippled := _root_.Glaze.Game.Joined.Rip.rippled
theorem keyFree : Game.Joined.KeyFree := _root_.Glaze.Game.Joined.keyfree
theorem shortComb : Game.Joined.ShortComb := _root_.Glaze.Game.Joined.shortcomb
theorem programmed : Game.Joined.Programmed := _root_.Glaze.Game.Joined.programmed
theorem checkSound : Game.Joined.CheckSound := _root_.Glaze.Game.Joined.checkSound
theorem checkShort : Game.Joined.CheckShort := _root_.Glaze.Game.Joined.checkShort
theorem listSound : Game.Joined.ListSound := _root_.Glaze.Game.Joined.listSound
theorem testsMet : Game.Joined.TestsMet := _root_.Glaze.Game.Joined.testsMet
theorem tableFits : Game.Joined.TableFits := _root_.Glaze.Game.Joined.tableFits
theorem rowsMeet : Game.Joined.RowsMeet := _root_.Glaze.Game.Joined.rowsMeet
theorem checkDecides : Game.Joined.CheckDecides := _root_.Glaze.Game.Joined.checkDecides
theorem Heavy.accepts : Game.Joined.Heavy.Accepts := _root_.Glaze.Game.Joined.Heavy.accepts
theorem Heavy.serves : Game.Joined.Heavy.Serves := _root_.Glaze.Game.Joined.Heavy.serves
theorem Heavy.tolerates : Game.Joined.Heavy.Tolerates := _root_.Glaze.Game.Joined.Heavy.tolerates
theorem Heavy.specifies : Game.Joined.Heavy.Specifies := _root_.Glaze.Game.Joined.Heavy.specifies
theorem Heavy.plainFails : Game.Joined.Heavy.PlainFails := _root_.Glaze.Game.Joined.Heavy.plainFails
theorem names : Game.Joined.Names := _root_.Glaze.Game.Joined.names
theorem seeds : Game.Joined.Seeds := _root_.Glaze.Game.Joined.seeds
theorem sameCaps : Game.Joined.SameCaps := _root_.Glaze.Game.Joined.sameCaps
theorem toBoard : Game.Joined.ToBoard := _root_.Glaze.Game.Joined.toBoard
theorem boarded : Game.Joined.Boarded := _root_.Glaze.Game.Joined.overBoard
theorem defers : Game.Joined.Defers := _root_.Glaze.Game.Joined.defers
theorem early : Game.Joined.Early := _root_.Glaze.Game.Joined.early_late
theorem overSession : Game.Joined.OverSession := _root_.Glaze.Game.Joined.overSession
theorem closed : Game.Joined.Closed := _root_.Glaze.Game.Joined.closed
theorem inNumbers : Game.Joined.InNumbers := _root_.Glaze.Game.Joined.inNumbers
theorem Engine.fits : Game.Joined.OnEngine.Fits := _root_.Glaze.Game.Joined.OnEngine.fits
theorem Engine.room : Game.Joined.OnEngine.Room := _root_.Glaze.Game.Joined.OnEngine.room
theorem Engine.gives : Game.Joined.OnEngine.Gives := _root_.Glaze.Game.Joined.OnEngine.gives
theorem Engine.ordered : Game.Joined.OnEngine.Ordered := _root_.Glaze.Game.Joined.OnEngine.ordered
theorem Engine.small : Game.Joined.OnEngine.Small := _root_.Glaze.Game.Joined.OnEngine.small
theorem Engine.toSession : Game.Joined.OnEngine.ToSession := _root_.Glaze.Game.Joined.OnEngine.toSession
theorem Engine.secure : Game.Joined.OnEngine.Secure := _root_.Glaze.Game.Joined.OnEngine.secure
theorem Engine.closed : Game.Joined.OnEngine.Closed := _root_.Glaze.Game.Joined.OnEngine.closed
theorem Engine.inNumbers : Game.Joined.OnEngine.InNumbers := _root_.Glaze.Game.Joined.OnEngine.inNumbers
theorem Refused.swaps : Game.Joined.Refused.Swaps := _root_.Glaze.Game.Joined.Refused.swaps
theorem Refused.closed : Game.Joined.Refused.Closed := _root_.Glaze.Game.Joined.Refused.closed
theorem Refused.inNumbers : Game.Joined.Refused.InNumbers := _root_.Glaze.Game.Joined.Refused.inNumbers
theorem Refused.engineClosed : Game.Joined.Refused.EngineClosed := _root_.Glaze.Game.Joined.Refused.engineClosed
theorem Refused.engineInNumbers : Game.Joined.Refused.EngineInNumbers := _root_.Glaze.Game.Joined.Refused.engineInNumbers
theorem correct : Game.Joined.Correct := _root_.Glaze.Game.Joined.correct
theorem runs : Game.Joined.Runs := _root_.Glaze.Game.Joined.runs
theorem signsUnder : Game.Joined.SignsUnder := _root_.Glaze.Game.Joined.signsUnder
theorem correctOnBoard : Game.Joined.Correct₂ := _root_.Glaze.Game.Joined.correct₂
theorem runsOnBoard : Game.Joined.Runs₂ := _root_.Glaze.Game.Joined.runs₂
theorem accepts : Game.Joined.Accepts := _root_.Glaze.Game.Joined.accepts
theorem anyReplies : Game.Joined.AnyReplies := _root_.Glaze.Game.Joined.anyReplies
theorem runsArgued : Game.Joined.Runs₃ := _root_.Glaze.Game.Joined.runs₃
theorem signsArgued : Game.Joined.Signs₃ := _root_.Glaze.Game.Joined.signs₃
theorem signsNamed : Game.Joined.SignsNamed := _root_.Glaze.Game.Joined.signsNamed
theorem signsDealt : Game.Joined.SignsDealt := _root_.Glaze.Game.Joined.signsDealt
theorem thresholdAlone : Game.Joined.ThresholdAlone := _root_.Glaze.Game.Joined.thresholdAlone
theorem laxForged : Game.Joined.LaxForged := _root_.Glaze.Game.Joined.laxForged
theorem laxForgedArgued : Game.Joined.LaxForged₃ := _root_.Glaze.Game.Joined.laxForged₃
theorem twiceShows : Game.Joined.TwiceShows := _root_.Glaze.Game.Joined.twiceShows
theorem residueShows : Game.Joined.ResidueShows := _root_.Glaze.Game.Joined.residueShows
theorem ringExact : Game.Joined.RingExact := _root_.Glaze.Game.Joined.ringExact
theorem fewerPass : Game.Joined.FewerPass := _root_.Glaze.Game.Joined.fewerPass
theorem ringCatches : Game.Joined.RingCatches := _root_.Glaze.Game.Joined.ringCatches
theorem falseTotal : Game.Joined.FalseTotal := _root_.Glaze.Game.Joined.falseTotal
theorem falseCaught : Game.Joined.FalseCaught := _root_.Glaze.Game.Joined.falseCaught
theorem freeMask : Game.Joined.FreeMask := _root_.Glaze.Game.Joined.freeMask
theorem twoLeavesShow : Game.Joined.TwoLeavesShow := _root_.Glaze.Game.Joined.twoLeavesShow
theorem redrawn : Game.Joined.Redrawn := _root_.Glaze.Game.Joined.redraws
theorem copies : Game.Joined.Copies := _root_.Glaze.Game.Joined.copies
theorem redrawnCounts : Game.Joined.RedrawnCounts := _root_.Glaze.Game.Joined.redrawnCounts
theorem zeroMaskFar : Game.Joined.ZeroMaskFar := _root_.Glaze.Game.Joined.zeroMaskFar
theorem priced : Game.Joined.Priced := _root_.Glaze.Game.Joined.priced
theorem testPriced : Game.Joined.TestPriced := _root_.Glaze.Game.Joined.testPriced
theorem programsMeet : Game.Joined.ProgramsMeet := _root_.Glaze.Game.Joined.programsMeet
theorem seriesSharp : Game.Joined.SeriesSharp := _root_.Glaze.Game.Joined.seriesSharp
theorem testMeets : Game.Joined.TestMeets := _root_.Glaze.Game.Joined.testMeets
theorem sampled : Game.Joined.Sampled := _root_.Glaze.Game.Joined.sampledBoard
theorem samplerFigures : Game.Joined.SamplerFigures := _root_.Glaze.Game.Joined.samplerFigures
theorem withSamplers : Game.Joined.WithSamplers := _root_.Glaze.Game.Joined.withSamplers
theorem withCode : Game.Joined.WithCode := _root_.Glaze.Game.Joined.withCode
theorem swapsDrawn : Game.Joined.SwapsDrawn := _root_.Glaze.Game.Joined.swapsDrawn
theorem Engine.withSamplers : Game.Joined.OnEngine.WithSamplers := _root_.Glaze.Game.Joined.OnEngine.withSamplers
theorem Engine.withCode : Game.Joined.OnEngine.WithCode := _root_.Glaze.Game.Joined.OnEngine.withCode
theorem signsDriven : Game.Joined.SignsDriven := _root_.Glaze.Game.Joined.signsDriven
theorem Engine.plays : Game.Joined.OnEngine.Plays := _root_.Glaze.Game.Joined.OnEngine.plays
theorem Engine.signs : Game.Joined.OnEngine.Signs := _root_.Glaze.Game.Joined.engineSigns
theorem earlyPlays : Game.Joined.EarlyPlays := _root_.Glaze.Game.Joined.earlyPlays
theorem Wire.toSession : Game.Joined.OnEngine.Wire.ToSession := _root_.Glaze.Game.Joined.OnEngine.Wire.toSession
theorem Wire.ordered : Game.Joined.OnEngine.Wire.Ordered := _root_.Glaze.Game.Joined.OnEngine.Wire.ordered
theorem Wire.secure : Game.Joined.OnEngine.Wire.Secure := _root_.Glaze.Game.Joined.OnEngine.Wire.secure
theorem Wire.withCode : Game.Joined.OnEngine.Wire.WithCode := _root_.Glaze.Game.Joined.OnEngine.Wire.withCode
theorem Wire.strictWithCode : Game.Joined.OnEngine.Wire.StrictWithCode := _root_.Glaze.Game.Joined.OnEngine.Wire.strictWithCode
theorem Wire.small : Game.Joined.OnEngine.Wire.Small := _root_.Glaze.Game.Joined.OnEngine.Wire.small
theorem Wire.playable : Game.Joined.OnEngine.Wire.Playable := _root_.Glaze.Game.Joined.OnEngine.Wire.Honest.playable
theorem Wire.signs : Game.Joined.OnEngine.Wire.Signs := _root_.Glaze.Game.Joined.OnEngine.Wire.Honest.signs

end Glaze.Joined
