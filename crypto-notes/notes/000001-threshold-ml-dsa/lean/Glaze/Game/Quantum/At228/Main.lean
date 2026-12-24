import Glaze.Game.Quantum.At228.Argument.Main
import Glaze.Game.Quantum.At228.Fixed.Main
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Argues
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Blinded
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Board
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Chain
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Measure
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Plant
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Probes
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Routed
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Salted
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Sizes
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Stores
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Toil
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Born
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Join
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Limits
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Sampled
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Seeds
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.Solvers
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Calls
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Frugal
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Secure
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Sizes
import Glaze.Game.Quantum.At228.Quantum.Proof.OnNetwork.Calls
import Glaze.Game.Quantum.At228.Quantum.Proof.OnNetwork.Secure
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.Calls
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.Lifted
import Glaze.Game.Quantum.At228.Quantum.Proof.Wire.Sizes
import Glaze.Game.Quantum.AllOracles.Main
import Glaze.Game.Quantum.Joined.Main
import Glaze.Game.Quantum.OnNetwork.Main
import Glaze.Game.Quantum.Pool.Main
import Glaze.Game.Quantum.Sessions.Main
/-! # Glaze with its argument at the parameters for 228 bits: the theorems

The specification gives the argument two sets of parameters. `Glaze/Game` and `Glaze/Game/Quantum` treat the set for 192 bits, and this folder treats the set for 228 bits.

| | 192 bits | 228 bits |
|---|---|---|
| repetitions, points, opened positions | 5, 6, 27 | 6, 7, 32 |
| polynomials of the degree test | 20 | 22 |
| columns, of which sent | 224, 221 | 236, 236 |
| degree of a column, of `M₁` and of `M₂` | 21, 173, 57 | 22, 182, 59 |
| rows of a layer, entries and degree of a row | 22, 56, 82 | 23, 59, 90 |
| bytes of a salt and of a digest | 24, 48 | 32, 64 |
| errors of degree test, combinations, points and positions, as the quantum terms round them | `2⁻²⁰⁶`, `2⁻²¹⁹`, `2⁻²¹⁷`, `2⁻¹⁹⁸` | `2⁻²⁴²`, `2⁻²⁶³`, `2⁻²⁵²`, `2⁻²²⁹` |
| classical loss for `Q` calls | `Q/2^191.9 + 2 Q²/2³⁸⁴` | `Q/2^229.2 + 2 Q²/2⁵¹²` |

The relation, the 8,192 points, the twelve bits of work and all counts of calls are the same. A declaration that reads one of these numbers stands here again under the same
name, in the namespace `At228`. All others are those of the first set: protocol, pool, sessions, engine, dealer, samplers and the end problems. So all that the first set
lists as ideal stays ideal, and gates, time and memory are not counted. On real messages the engine's oracle `G` is called classically in `secure`. `allSecure` states a form
for calls in superposition, whose solvers at the end draw `2⁵²²` bits for one commitment. `ShortAnswers/Main` restates it at solvers with short answers for commitments, where a toss
stays whole, about `2³³` entries. On the engine's own network its channels and tosses are ideal (`netSecure`).

**Figures.** At `2¹²⁸` queries in `2⁶⁴` layers the terms that are no advantages sum to `2^-32.6` (`sizes`, `netSizes`, `allSizes`), beside a cross term. The last challenge of the argument gives `2^-32.7` of this, salts
`2⁻⁶²`, digests `2⁻¹¹⁷` and the measurements of the database `2⁻¹⁴⁰`. The exact errors are `2^-242.7`, `2^-263.4`, `2^-254.1` and `2^-229.26`. At `2¹²⁸` classical calls the argument costs
`2⁻¹⁰¹` (`Whole/Main`), and the small terms of the whole game sum to `2⁻⁶⁵` (`Closed/Numbers`). The other classical theorems are in the files `Main` of the subfolders.

**Limits.**
* The quantum bound is void from `d q = 2²²⁵` on (`2¹¹³` queries at full depth), and from `2¹⁶⁸` calls on (`joinedVoid`). At `2¹²⁸` queries in `2⁹⁶` layers the last challenge costs `2^-0.7`.
* The key-only term is not bounded here, and neither is the mass that the sampler of heavy draws misses, which stands beside it. `Summed/Main` adds that mass to the sum at `2⁻²⁷²`,
  for classical calls of `G` and for the engine's own network, and `ShortCounts/Main` does so for calls of `G` in superposition.
  By the estimate `d q 2⁻²²⁵` for a generic search the key-only term leads, and the bound reads `2^-31.1` at `R = 1.55`, against `2⁻³³` for a stock key.
* SelfTargetMSIS has two calls of `H`. The step to the published form with one oracle loses `2⁻³²` at `q = 2¹¹⁶`, is void from `2¹²⁷` on, and takes a solver with no private oracle.
* The eight rows with `T < N` end at grid MLWE, which is no published problem. On real messages some `2⁷²` advantages of the engine stand beside the sum.
* The runs that sign have exact draws, outside the samplers of `secure`, `netSecure` and `allSecure`. The controls that win these games have no deal.
* The solvers hold databases. At the caps on moves their cost passes the estimates for the end problems at each `q`, unless memory that is read in superposition is cheap.
* No claim at this set pays for the seed of a block, which has 32 bytes. Against queries in superposition this term is near `2⁻⁶²`, by estimate.
* These claims of the first set have no form here: private values from streams (`Streams`), calls for one part (`Parted`), key generation (`Generated`, `Wired`), the ends at integer
  MLWE (`Integer`), the joins with rates of keys, with the loop for heavy draws alone and with the code's series, and the rates of signing. With no `Parted`, a solver draws about `2³³` entries
  for a call of `G`, so the lattice terms have content only at fewer calls of `G` than the cap. -/
namespace Glaze.Game.At228
theorem lemmaP : Quantum.LemmaP := Quantum.Argument.lemmaP_of Quantum.Argument.routed Quantum.Argument.salted Quantum.Argument.blinded Quantum.Argument.planted
  Quantum.Argument.toiled Quantum.Argument.measured Quantum.Argument.agreed Quantum.Argument.boarded
theorem argues : Quantum.Argues := Quantum.Argument.argues_of lemmaP
theorem measures : Quantum.Measures := Quantum.Argument.measures
theorem stores : Quantum.Stores := Quantum.Argument.stores
theorem argumentSizes : Quantum.ArgumentSizes := Quantum.Argument.argumentSizes
theorem void : Quantum.Void := Quantum.Argument.voids
theorem wholeSolvers : Quantum.WholeSolvers := Quantum.Whole.wholeSolvers
theorem wholeNamed : Quantum.WholeNamed := Quantum.Whole.wholeNamed
theorem solverBorn : Quantum.SolverBorn := Quantum.Whole.solverBorn
theorem wholeVoid : Quantum.WholeVoid := Quantum.Whole.wholeVoid
theorem wholeMet : Quantum.WholeMet := Quantum.Whole.wholeMet
theorem seeds : Quantum.Seeds := Quantum.Whole.seeds
theorem sampled : Quantum.Sampled := Quantum.Whole.sampled
theorem engineCalls : Quantum.EngineCalls := Quantum.Joining.engineCalls_of Quantum.Joining.frugal
theorem sizes : Quantum.JoinedSizes := Quantum.Joining.joinedSizes
theorem joinedVoid : Quantum.JoinedVoid := Quantum.Joining.joinedVoid
theorem unforgeable : Quantum.Unforgeable := Quantum.Whole.unforgeable_of argues Game.Quantum.realizes Game.Quantum.toKeyOnly Game.Quantum.toLattices
theorem secure : Quantum.Secure := Quantum.Joining.secure_of Game.Quantum.toCoins unforgeable seeds sampled
theorem joinedAssembled : Quantum.JoinedAssembled := Quantum.Joining.assembled_of secure wholeNamed
theorem secureInFigures : Quantum.SecureInFigures := Quantum.Joining.secureInFigures_of secure
theorem netCalls : Quantum.NetCalls := Quantum.Netting.calls_of Quantum.Joining.frugal
theorem netSecure : Quantum.NetSecure := Quantum.Netting.secure_of Game.Quantum.netToCoins unforgeable seeds sampled
theorem netAssembled : Quantum.NetAssembled := Quantum.Netting.assembled_of netSecure wholeNamed
theorem netSizes : Quantum.NetSizes := Quantum.Netting.sizes
theorem netInFigures : Quantum.NetInFigures := Quantum.Netting.inFigures_of netSecure
theorem allCalls : Quantum.Tossing.AllCalls := Quantum.Tossing.allCalls_of Quantum.Joining.frugal
theorem allSecure : Quantum.Tossing.AllSecure := Quantum.Tossing.allSecure_of Game.Quantum.allToCoins unforgeable seeds sampled
theorem allAssembled : Quantum.Tossing.AllAssembled := Quantum.Tossing.allAssembled_of allSecure wholeNamed Game.Quantum.allPlayed
theorem allSizes : Quantum.Tossing.AllSizes := Quantum.Tossing.allSizes_of Game.Quantum.tossesSized
theorem allInFigures : Quantum.Tossing.AllInFigures := Quantum.Tossing.allInFigures_of allSizes allSecure
end Glaze.Game.At228
