import Ml87.Glaze.Joined.Proof.Argument.Lemma
import Ml87.Glaze.Joined.Proof.Argument.Main
import Ml87.Glaze.Joined.Proof.Board
import Ml87.Glaze.Joined.Proof.Check.Main
import Ml87.Glaze.Joined.Proof.Core.Main
import Ml87.Glaze.Joined.Proof.Draws.Join
import Ml87.Glaze.Joined.Proof.Draws.Main
import Ml87.Glaze.Joined.Proof.Draws.Whole
import Ml87.Glaze.Joined.Proof.Early.Main
import Ml87.Glaze.Joined.Proof.Grid.Main
import Ml87.Glaze.Joined.Proof.Engine.Fits
import Ml87.Glaze.Joined.Proof.Engine.Gives
import Ml87.Glaze.Joined.Proof.Engine.HonestMain
import Ml87.Glaze.Joined.Proof.Engine.Layout
import Ml87.Glaze.Joined.Proof.Engine.Main
import Ml87.Glaze.Joined.Proof.Engine.Room
import Ml87.Glaze.Joined.Proof.Figures.Main
import Ml87.Glaze.Joined.Proof.Fixed.Main
import Ml87.Glaze.Joined.Proof.Heavy.Control
import Ml87.Glaze.Joined.Proof.Heavy.Main
import Ml87.Glaze.Joined.Proof.Honest.Main
import Ml87.Glaze.Joined.Proof.Names.Main
import Ml87.Glaze.Joined.Proof.Names.Seeds
import Ml87.Glaze.Joined.Proof.Pool.Main
import Ml87.Glaze.Joined.Proof.Premises.Main
import Ml87.Glaze.Joined.Proof.Relation.Main
import Ml87.Glaze.Joined.Proof.Ripple.Main
import Ml87.Glaze.Joined.Proof.Runs.Accepts
import Ml87.Glaze.Joined.Proof.Runs.Controls
import Ml87.Glaze.Joined.Proof.Runs.Driven
import Ml87.Glaze.Joined.Proof.Runs.Lax
import Ml87.Glaze.Joined.Proof.Runs.Main
import Ml87.Glaze.Joined.Proof.Runs.Near
import Ml87.Glaze.Joined.Proof.Runs.OnEngine
import Ml87.Glaze.Joined.Proof.Runs.Replies
import Ml87.Glaze.Joined.Proof.Trials.Main
import Ml87.Glaze.Joined.Proof.Whole.Main
import Ml87.Glaze.Joined.Proof.Whole.OnEngine
import Ml87.Glaze.Joined.Proof.Whole.OnWire
import Ml87.Glaze.Joined.Proof.Whole.Refused
import Ml87.Glaze.Joined.Proof.Whole.Tame
import Ml87.Glaze.Joined.Proof.Whole.ToBoard
import Ml87.Glaze.Joined.Proof.Wire.HonestMain
import Ml87.Glaze.Joined.Proof.Wire.Main
import Ml87.Glaze.Joined.Proof.Wire.Top
import Ml87.Glaze.Joined.Statement
/-! # The joined form of Glaze on ML-DSA-87: the theorems

Theorem A of proofs/glaze-joined.md for specs/glaze-joined.md, on the rows 201 to 207, and Corollary A3 on the rows 221, 222, 223 and 225, in variants. `Wire.secure` and `Wire.withCode` have the pools on the engine's real messages, and `Engine.secure`, `Engine.closed`,
`Engine.inNumbers` and `Engine.withCode` on its ideal channels. The claims with samplers or code are Corollary A1. `overSession`, `closed` and
`inNumbers` have an ideal session, which the engine's theorem does not realize. The forms under `Refused`, `Wire.strictWithCode` and `swapsDrawn` read a stricter win. In the others, one command to move the key, to one honest party with nobody corrupt,
makes the key count as lost, though the party refuses it. `Statement.lean` gives the map of the layers. The folder is a copy of `Glaze/Joined` with its namespaces, so no module may import both a copy and its source.

**Model.** A trusted dealer, static corruption of fewer than `T` parties, a classical adversary, random oracles on typed inputs, steps that run whole on the latest state. The win is a signature on a message that no
honest party approved, and one approval, for any set, excuses a message. The cap on attempts counts requests, refused ones too. The ends are SelfTargetMSIS of ML-DSA-87 with two calls of the hash and MLWE at the
deviations 1 and 0.663 if `T = N`, on a grid near them if `T < N`, or on a grid near 0.7 and 0.45 for the narrower key. These forms of MLWE are assumptions of their own. The step to the grid stands
inside the ends, at 0.02 bit, or at half a bit on the narrower key (`gridCost`). The model reads at most 256 bytes in SampleInBall, and the term of about `q 2⁻³³¹` for a verifier that reads on is in no bound. The claims on the engine also end at five instances of ring-LWE and module-LWE, and those on real messages
at a PRF under many keys and at collisions of a hash. The last term reads whole replies of the model, so it is 1 for a digest that skips unused fields and a network that fills them, and no claim shows that the network of this reduction is in the form that `Centred/Game/OnCalls` asks. No security level is claimed: "at ML-DSA-87" names the verifier and the format alone.

**The bounds do not reach category 5.** The secret of MLWE is the part of the key that `T - 1` parties lack, given all estimates, and it is narrower than a key of ML-DSA-87 (1.41 on both parts). At any key the
argument costs `Q/2^192.5` for `Q` calls, each attempt `2^-157.8`, and each run of the engine `2^-130.7`. The factor on the lattice terms is read from `2⁻¹⁹²` up, which is not the floor of a bound.

**Still ideal.** The private draws of honest parties are exact, but in the claims with samplers or code (Corollary A1), where the words of programs are uniform. No draw has a seed. The dealer's Gaussian draws and the masks stay exact in all claims. At `T < N` each row is taken with unrounded variances and with those of the specified deal (`Witness/Dealt`). Under `Engine` the channels, echoes, tosses and
reference string with the escrow matrices are ideal. Under `Wire` digests, tags, commitments and tosses are real, while nonces, coins, the reference string and the keys of honest pairs stay ideal, so the terms of
lemma A6 for pair keys and for the seed of the matrices are in no claim. There a call of the engine's oracle `G` counts as a move, which weighs `2²³` in the total of calls, and a member passes if the first honest member passed, so no other member tests the last tags. Under both, openings have no pads and the adversary names the pad of the key step, so the step to
real pads under the PRF is in no claim. The hedge, restarts and the own keys are outside. The network names each pool.

**Figures against proofs/glaze-joined.md.** `Z - 1` is at most `0.305 · 2⁻⁷²` (there: 0.274), a failed honest proof `2⁻¹⁶¹` (there: `2⁻¹⁶⁵`), and the factor
`2^0.528 R`, or `2^1.108 R` with the programs of the code (there: under 0.49 bit, or 0.96 on the narrower key, with the step to the grid,
which is not in these factors). The programs cost more than at ML-DSA-65 because each test is priced at its cap, and 25 parties test blocks of three attempts on row 225. With the step, the loss beside `log₂ R` at
`2⁻¹⁹²` is 0.55 bit on the rows 201 to 205 and 1.03 bits on the narrower key, or 1.13 and 1.61 bits with the programs. At the caps the attempts cost
`2^-85.8` (there: `2^-89.6`). The count `Q` is `q + 2²³ (qM + 1) + 2²¹ Qa` for `q` oracle calls, `qM` other moves and `Qa` attempts. In the forms in numbers on
the engine, its advantages stand under its factor, with tails under `2⁻⁷⁰`. The order is 5,975. The loop has `2²⁴ - 2` rounds and needs no measured share. The
count of tests is `9 Qa` (there: `h Qa / K`). An input of a challenge that is not fresh costs `2⁻⁶⁹⁰⁰` (there: `2⁻⁷⁰⁰⁰`). The engine has `32 N + 2 r (h + 3)`
advantages.
**The rate `R`** is free. Some finite rate is shown, and the 0.03 bit of that file is an estimate. The term `(1 - 1/R)^d` needs `d ≥ 12` at `R = 1.021` to fall under `2⁻⁶⁴`.

**Work** is not counted, but for the solver's calls of the hash. For each attempt the solver runs the pick loop, about 213 runs of the steering in the mean at
the cap of proofs/glaze-joined.md on the share of admissible challenges, and up to `2²⁴ - 2`, each over `2¹⁴` offsets. It extracts
for each party, member and block, and answers a call under a seed of the deal with up to `2^41.9` steps, which passes `2¹⁹²` from about `2¹⁵⁰` calls on. It may make `2³⁴ Qa` calls whatever the adversary makes. Two
draws of the heavy sampler have no program. The cut is a free function that the solver runs, and outside the closed forms so are rules, heavy draws and shape. At `2⁷²` attempts in the priced pools the engine has `2^60.1` to `2^62.6`
runs and `2^64.3` to `2^68.5` advantages, each for a solver that runs the adversary and draws a key that passes. Pools of one block need up to `2^75.1` runs, past the cap of `Engine.inNumbers`. The yardstick of `2¹⁹²` steps
matches the floor `2⁻¹⁹²` under the lattice advantages and names no level, and the printed bounds have higher floors (`Q/2^192.5`, `Qa/2^157.8`, and `2^-130.7` for each run of the engine). On it the engine's
advantages have content only under `2^123.5` to `2^127.7` steps of the adversary, under the cap of `Engine.inNumbers`. On real messages the engine has `8,192 + 262 r` advantages, `2^68.1` to `2^70.7` in the priced pools, a call of `G` makes each solver draw a toss of `2^32.8` entries, and the PRF serves up to
`2^62.3` to `2^67.2` keys. There the engine's terms have content only under `2^121.3` to `2^123.9` steps or `2^88.5` to `2^91.1` calls of `G`, while the cap
`2¹⁸⁰` admits about `2¹⁵⁷` such calls. The length of tags is free: at a total of
`2¹²⁸` guesses cost `2⁻¹³⁶` with tags of 256 bits and `2⁻⁸` with 128 bits, and at `2¹⁸⁰` they cost `2⁻⁸⁴` with 256 bits. From which count on a term leads the others depends on the cost of the problems, which no claim gives.

**No claim covers** key generation (Corollary A2), the count of lemma F, the end at continuous errors, adaptive or quantum adversaries, strong unforgeability, a rate of signing (signing is shown with a positive chance, on a constant hash, by an attempt that the shares of another key pass too, at exact draws, and on the engine along one path with one pool, nobody corrupt and tosses of weight zero), an honest run with programs, a witness on the seeded dealer that excludes the key zero, counts of tries and of second draws (which the build opens and no game here shows), a tie of the programs to the crate (they are copied by hand), a control that wins on the engine, a bound on `R`, the step from typed inputs to bytes, or the printed last sum of the table of the test. -/
namespace Ml87.Glaze.Joined

theorem forges : _root_.Glaze.Game.Joined.Forges := _root_.Glaze.Game.Joined.forges
theorem forgerCalls : _root_.Glaze.Game.Joined.ForgerCalls := _root_.Glaze.Game.Joined.forgerCalls
theorem failsAtPick : _root_.Glaze.Game.Joined.FailsAtPick := _root_.Glaze.Game.Joined.failsAtPick
theorem meets : _root_.Glaze.Game.Joined.Meets := _root_.Glaze.Game.Joined.meets
theorem exactCovers : _root_.Glaze.Game.Joined.ExactCovers := _root_.Glaze.Game.Joined.exactCovers
theorem toKeyOnly : _root_.Glaze.Game.Joined.ToKeyOnly := _root_.Glaze.Game.Joined.toKeyOnly
theorem forgerCounts : _root_.Glaze.Game.Joined.ForgerCounts := _root_.Glaze.Game.Joined.forgerCounts
theorem ends : _root_.Glaze.Game.Joined.Ends := _root_.Glaze.Game.Joined.ends
theorem budget : _root_.Glaze.Game.Joined.Budget := _root_.Glaze.Game.Joined.budget
theorem keeps : _root_.Glaze.Game.Joined.Keeps := _root_.Glaze.Game.Joined.keeps_trials
theorem gridCost : _root_.Glaze.Game.Joined.GridCost := _root_.Glaze.Game.Joined.gridCost
theorem realizes : _root_.Glaze.Game.Joined.Realizes := _root_.Glaze.Game.Joined.realizes
theorem testSound : _root_.Glaze.Game.Joined.TestSound := _root_.Glaze.Game.Joined.testSound
theorem oneFraction : _root_.Glaze.Game.Joined.OneFraction := _root_.Glaze.Game.Joined.oneFraction
theorem seventhPasses : _root_.Glaze.Game.Joined.SeventhPasses := _root_.Glaze.Game.Joined.seventhPasses
theorem oneTrial : _root_.Glaze.Game.Joined.OneTrial := _root_.Glaze.Game.Joined.oneTrial
theorem maskSpread : _root_.Glaze.Game.Joined.MaskSpread := _root_.Glaze.Game.Joined.maskSpread
theorem trialFigures : _root_.Glaze.Game.Joined.TrialFigures := _root_.Glaze.Game.Joined.trialFigures
theorem ideally : _root_.Glaze.Game.Joined.Ideally := _root_.Glaze.Game.Joined.ideally
theorem recastCounts : _root_.Glaze.Game.Joined.RecastCounts := _root_.Glaze.Game.Joined.recastCounts
theorem ranges : _root_.Glaze.Game.Joined.Ranges := _root_.Glaze.Game.Joined.ranges
theorem lifts : _root_.Glaze.Game.Joined.Lifts := _root_.Glaze.Game.Joined.lifts
theorem keyLifts : _root_.Glaze.Game.Joined.KeyLifts := _root_.Glaze.Game.Joined.keyLifts
theorem lemmaA3 : _root_.Glaze.Game.Joined.LemmaA3 := _root_.Glaze.Game.Joined.lemmaA3
theorem argues : _root_.Glaze.Game.Joined.Argues := _root_.Glaze.Game.Joined.argues
theorem earlyOrder : _root_.Glaze.Game.Joined.EarlyOrder := _root_.Glaze.Game.Joined.earlyOrder
theorem nearHaarTamed : _root_.Glaze.Game.Joined.NearHaarTamed := _root_.Glaze.Game.Joined.nearHaarTamed
theorem derived : _root_.Glaze.Game.Joined.Derived := _root_.Glaze.Game.Joined.derived
theorem figured : _root_.Glaze.Game.Joined.Figured := _root_.Glaze.Game.Joined.figured
theorem specFigured : _root_.Glaze.Game.Joined.SpecFigured := _root_.Glaze.Game.Joined.specFigured
theorem reading : _root_.Glaze.Game.Joined.Reading := _root_.Glaze.Game.Joined.readingHolds
theorem rippled : _root_.Glaze.Game.Joined.Rippled := _root_.Glaze.Game.Joined.Rip.rippled
theorem keyFree : _root_.Glaze.Game.Joined.KeyFree := _root_.Glaze.Game.Joined.keyfree
theorem shortComb : _root_.Glaze.Game.Joined.ShortComb := _root_.Glaze.Game.Joined.shortcomb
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
theorem Engine.small : _root_.Glaze.Game.Joined.OnEngine.Small := _root_.Glaze.Game.Joined.OnEngine.small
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
theorem thresholdAlone : _root_.Glaze.Game.Joined.ThresholdAlone := _root_.Glaze.Game.Joined.thresholdAlone
theorem laxForged : _root_.Glaze.Game.Joined.LaxForged := _root_.Glaze.Game.Joined.laxForged
theorem laxForgedArgued : _root_.Glaze.Game.Joined.LaxForged₃ := _root_.Glaze.Game.Joined.laxForged₃
theorem twiceShows : _root_.Glaze.Game.Joined.TwiceShows := _root_.Glaze.Game.Joined.twiceShows
theorem residueShows : _root_.Glaze.Game.Joined.ResidueShows := _root_.Glaze.Game.Joined.residueShows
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
theorem zeroMaskFar : _root_.Glaze.Game.Joined.ZeroMaskFar := _root_.Glaze.Game.Joined.zeroMaskFar
theorem priced : _root_.Glaze.Game.Joined.Priced := _root_.Glaze.Game.Joined.priced
theorem testPriced : _root_.Glaze.Game.Joined.TestPriced := _root_.Glaze.Game.Joined.testPriced
theorem programsMeet : _root_.Glaze.Game.Joined.ProgramsMeet := _root_.Glaze.Game.Joined.programsMeet
theorem seriesSharp : _root_.Glaze.Game.Joined.SeriesSharp := _root_.Glaze.Game.Joined.seriesSharp
theorem testMeets : _root_.Glaze.Game.Joined.TestMeets := _root_.Glaze.Game.Joined.testMeets
theorem sampled : _root_.Glaze.Game.Joined.Sampled := _root_.Glaze.Game.Joined.sampledBoard
theorem samplerFigures : _root_.Glaze.Game.Joined.SamplerFigures := _root_.Glaze.Game.Joined.samplerFigures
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

end Ml87.Glaze.Joined
