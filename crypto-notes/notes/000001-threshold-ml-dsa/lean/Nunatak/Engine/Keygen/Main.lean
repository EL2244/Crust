import Nunatak.Engine.Keygen.Proof.Completes
import Nunatak.Engine.Keygen.Proof.Control
import Nunatak.Engine.Keygen.Proof.Top
import Nunatak.Engine.Keygen.Proof.Hybrids
import Nunatak.Engine.Keygen.Proof.Sound
import Nunatak.Engine.Keygen.Proof.Coupling
import Nunatak.Engine.Keygen.Proof.Wire.Top
import Nunatak.Engine.Keygen.Proof.Wire.Read
import Nunatak.Engine.Keygen.Proof.Passive
import Nunatak.Engine.Keygen.Proof.Bind.Pair
import Nunatak.Engine.Keygen.Proof.Bind.Counts
import Nunatak.Engine.Keygen.Proof.Bind.Top
import Nunatak.Engine.Keygen.Proof.Bind.Order
import Nunatak.Engine.Keygen.Witness.Bind
import Nunatak.Engine.Keygen.Witness.Order
import Nunatak.Engine.Keygen.Proof.Signed.Rare
import Nunatak.Engine.Keygen.Proof.Signed.Order
import Nunatak.Engine.Keygen.Proof.Signed.Matched
import Nunatak.Engine.Keygen.Witness.Field
import Nunatak.Engine.Keygen.Witness.Ideal
import Nunatak.Engine.Keygen.Witness.Opening
import Nunatak.Engine.Keygen.Witness.Signed.Forger
import Nunatak.Engine.Keygen.Witness.Signed.Heads
import Nunatak.Engine.Keygen.Witness.Wire
import Nunatak.Engine.Keygen.Witness.WireCode
/-! # Key generation with no trusted party: the theorems

The simulation (`Simulates`): with the honest pair's records from random functions, the game is the ideal key generation
up to `slack`. The realization (`Realizes`): the real game is the ideal one up to ML-KEM's failures, one IND-CCA term per
run, two PRF terms under many keys, and `slack`. Completion (`Completes`) and the control in the real game (`ControlWins`):
parties that follow the protocol agree on a key. The links as bytes (`Wire.Links`, `Wire.Counts`, `Wire.Realizes`,
`Wire.RealizesRead`): pads and
tags under the pair keys realize the ideal link, up to one PRF term for the MAC and one guessed tag for each delivery. The
binding of a run (`Bind.Gated`, `Bind.Binds`, `Bind.Birthday`, `Bind.OnePair`, `Bind.Counts`, `Bind.Reduces`, `Bind.Realizes`): with
broadcasts that are not bound to their run, the check of a digest in round 2 reduces each pair of instances to one run of
the byte game, up to a collision of the digest. The pairing holds in both directions and in time (`Bind.SameGame`, `Bind.Mutual`,
`Bind.Recent`, `Bind.Replays`, `Bind.Matched`, `Bind.ReducesLater`), and a collision is one of the hash (`Bind.Finds`). The terms for ML-KEM are terms of IND-CPA (`Passive`), and the ideal game
completes for the control (`Witness.IdealCompletes`). Signed broadcasts (`Signed.Gated`, `Signed.Strips`, `Signed.Forges`,
`Signed.Binds`, `Signed.Birthday`, `Signed.Counts`, `Signed.Near`, `Signed.Reduces`, `Signed.Realizes`, and in time
`Signed.SameGame`, `Signed.Recent`, `Signed.Replays`, `Signed.Matched`): with a real signature on each broadcast of round 1, the
binding holds up to one term of EUF-CMA for each honest key. -/
namespace Nunatak.Engine.Keygen

theorem simulation : Simulates := simulates_of sound coupling
theorem realization : Realizes := realizes_of hybrids simulation
theorem completion : Completes := completes
theorem controlCompletes : ControlWins := controlWins
theorem wireLinks : Wire.Links := Wire.links
theorem wireCounts : Wire.Counts := Wire.counts
theorem wireRealization : Wire.Realizes := Wire.realizes_of simulation
theorem wireRealizationRead : Wire.RealizesRead := Wire.read_of wireRealization
theorem passiveSuffices : Passive := passive
theorem cpaSuffices : Cpa := cpa_of passiveSuffices
theorem idealCompletes : Witness.IdealCompletes := Witness.idealCompletes_of realization
theorem bindGated : Bind.Gated := Bind.gated
theorem bindBinds : Bind.Binds := Bind.binds
theorem bindBirthday : Bind.Birthday := Bind.birthday
theorem bindOnePair : Bind.OnePair := Bind.one_pair
theorem bindCounts : Bind.Counts := Bind.counts
theorem bindReduction : Bind.Reduces := Bind.reduces_of bindOnePair
theorem bindRealization : Bind.Realizes := Bind.realizes_of bindOnePair bindCounts wireRealizationRead
theorem bindSameGame : Bind.SameGame := Bind.same_game
theorem bindMutual : Bind.Mutual := Bind.both_ways
theorem bindRecent : Bind.Recent := Bind.recent
theorem bindReplays : Bind.Replays := Bind.replays
theorem bindMatched : Bind.Matched := Bind.matched
theorem bindReductionLater : Bind.ReducesLater := Bind.reduces_later bindReduction
theorem bindFinds : Bind.Finds := Bind.finds
theorem signedGated : Signed.Gated := Signed.gated
theorem signedStrips : Signed.Strips := Signed.strips
theorem signedForges : Signed.Forges := Signed.forges
theorem signedBinds : Signed.Binds := Signed.binds
theorem signedBirthday : Signed.Birthday := Signed.birthday
theorem signedCounts : Signed.Counts := Signed.counts
theorem signedNear : Signed.Near := Signed.near
theorem signedReduction : Signed.Reduces := Signed.reduces_of bindOnePair
theorem signedRealization : Signed.Realizes := Signed.realizes_of bindRealization
theorem signedSameGame : Signed.SameGame := Signed.same_game
theorem signedRecent : Signed.Recent := Signed.recent
theorem signedReplays : Signed.Replays := Signed.replays
theorem signedMatched : Signed.Matched := Signed.matched

end Nunatak.Engine.Keygen
