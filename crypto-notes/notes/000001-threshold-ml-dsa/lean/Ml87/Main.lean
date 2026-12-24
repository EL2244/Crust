import Ml87.Statement
import Ml87.ShortLived.Main
import Ml87.Nilas.Main
import Ml87.Nilas.Witness.Host
import Ml87.Nilas.Witness.Vouches
import Ml87.Nilas.Witness.Few
import Ml87.Nilas.Witness.Leak
import Ml87.Nilas.Witness.Count
import Ml87.Nilas.Witness.Sent
import Ml87.Nilas.Witness.Refused
import Ml87.ShortLived.Witness.Quantum
import Ml87.ShortLived.Witness.Many
import Ml87.ShortLived.Witness.Answered
import Ml87.Fips204.Proof.Model
/-! # Nilas at ML-DSA-87

All files of this folder but this one, `Ml87.Statement`, `Ml87.Far`, `Ml87.Pins` and `Ml87.Steady` are copies, apart from the folder `Glaze` (for which `Ml87.Glaze.Main` speaks), which also holds
files of its own. Each copies the module that its first comment names, keeps
its namespaces, drops what these tops do not use, and changes constants. So no module may import both a copy and its source.

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| matrix; `η`; `τ`; `β`; `ω`; bytes of `c~` | 6 by 5; 4; 49; 196; 55; 48 | 8 by 7; 2; 60; 120; 75; 64 |
| bounds of SelfTargetMSIS; first bound of MSIS | 724,481; 1,048,182 | 769,537; 1,048,334 |
| a charge's slack; largest charge; a key retires under | 25; 2,402; 450 | 31; 3,602; 550 |
| modulus of the deconvolution; least posterior width | 9; 6 | 5; 4 |
| posterior widths at the rows; widths of MLWE-G | (26, 7.5); (25.9, 7.2) | (6.5, 4.2); (6.1, 3.3) |
| rows; context of vouches | the tables of `specs/nilas.md` | its appendix; `nilas-87/vouch` |

These numbers stay. Openings have 48 bytes at both sets, so the terms for hidden openings keep `2^384`. The sets share `q`, `γ₁`,
`γ₂` and `d`. The shift of a planted key keeps its bound 4,089. The bounds `16/2^1000` on the mass of a point, `2^-15357` on equal
keys and `2^-190` on planting hold here too and are not tightened.

**Limits.** Those of the sources hold, the rows take identity keys of ML-DSA-87, and these limits come on top.

* **The figures at the rows and category 5.** This category is about `2^254` classical calls, or `2^200` quantum calls at a depth of `2^64`, at the note's prices of a call. Apart from those for one signer, the classical figures of this file take at most `2^128` calls.
  `Ml87.Far` has Theorem A, with and without leaks, and Theorem B without leaks for `N` classical calls from `2^64` to `2^256` and `2^40` Offers. There `N^2/2^510 + N/2^330` is about 1/4 at `N = 2^254`,
  and Theorem B adds `n N^2/2^498`, which passes 1 near `N = 2^247` for 25 identity keys. The quantum figures do not reach category 5. In them the term `N^3/2^506` does not fall with the depth and passes 1 at `N = 2^168.7`, and `U (d + 1) N/2^359` passes 1 near `N = 2^160` at full
  depth and `2^40` Offers. Theorem B keeps `R n/2^149` whatever the adversary does.
  By estimate, a search among the `2^257` challenges puts each term for SelfTargetMSIS or an identity key near `N/2^258`, or `d N/2^257` for quantum calls. So Theorem A at `2^40` Offers is void from about `2^218` classical calls, and no form reaches `2^254` with 25 identity keys. The general bounds take any count of calls: the small terms of `bound` pass 1 from about `2^255` calls, and those of `boundQuantum` from about `2^169`, or
  `2^165` at full depth and `2^40` Offers.
* **SampleInBall.** The games' verifier reads at most 256 bytes, and `agrees` speaks of such inputs alone. A uniform answer needs
  more with a chance under `2^-331` (`Fips204.Main.ballExact` with `Fips204.Main.rare`). A verifier that reads on owes a term for the
  search for such an input, which no claim here holds. It is `N/2^331` for `N` classical calls, as large as the `2^-203` of
  the rows at `2^128` calls, and about `d N/2^329` for quantum calls in `d` layers. The folders `ReadsOn` add it to `atRows`, `signerAtRows` and their quantum forms.
* **MLWE-G.** Its widths are chosen here, as the widest to one decimal that the posterior widths admit. No claim ties it to
  ML-DSA-87's own MLWE: at these widths `Ladder.Gaussians` costs a factor of 2.13 a key, against 1.01 at ML-DSA-65 (computed).
  Theorem B makes up for the count of Offers only if this problem is harder than the stock one by that count. An estimate, which
  is no proof and stands in Table 14 of `security/margins.md`, puts it 44 to 54 bits above in four models of cost, against 40 bits for
  `2^40` Offers. This holds under the linear rule of `security/margins.md` alone: under its root rule the count costs 80 bits, which
  is 26 to 36 more than the reserve.
* **Claims with no form at this set.** The steps from ideal draws to the standard's key generation, signer and ExpandA
  (`Fips204.Main.derived`, `derivedBack`, `fromLattices`, their quantum forms, `Fips204.Streams`, `Ladder.EmbedMatrix`), so `euf87` is forgery
  against the signer on ideal draws and a uniform matrix, and nothing here joins it to Sign on bytes. The step from SelfTargetMSIS with
  two calls of `H` to its published form is `Ml87.Glaze.oneOracle`, and no bound of this file is joined to it. Counts of steps and finite precision (`Cost`). Vote keys as identity
  keys (`Nilas.sideBound` and its forms). The common game for threshold signatures (`Nilas.Shared`). The witnesses and controls
  that are not listed below or in `Ml87.Far`, `Ml87.Pins` and `Ml87.Steady`. The tie to the code (`ties/Refine/Nilas`). -/
namespace Ml87
open Common
theorem constants : Constants :=
  ⟨⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ _ _ => ⟨fun _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ => rfl, by decide +kernel, by decide, by decide, 4089, rfl, by decide +kernel, by decide +kernel⟩
theorem signer : ShortLived.Bound := ShortLived.bound
theorem signerRules : ShortLived.BoundRules := ShortLived.boundRules
theorem signerQuantum : ShortLived.BoundQuantum := ShortLived.boundQuantum
theorem signerSolvers : ShortLived.Solvers := ShortLived.solvers
theorem signerAtRows : ShortLived.AtRows := ShortLived.atRows
theorem signerAtRowsQuantum : ShortLived.AtRowsQuantum := ShortLived.atRowsQuantum
theorem rowsFit : ShortLived.RowsFit := ShortLived.rowsFit
theorem chargeBounds : ShortLived.ChargeBounds := ShortLived.chargeBounds'
theorem rowsSplit : ShortLived.Many.RowsSplit := ShortLived.rowsSplit
theorem Many.bound : ShortLived.Many.Bound := ShortLived.Many.bound
theorem Many.boundRules : ShortLived.Many.BoundRules := ShortLived.Many.boundRules
theorem Many.boundQuantum : ShortLived.Many.BoundQuantum := ShortLived.Many.boundQuantum
theorem Many.atRows : ShortLived.Many.AtRows := ShortLived.Many.atRows
theorem Many.atRowsQuantum : ShortLived.Many.AtRowsQuantum := ShortLived.Many.atRowsQuantum
theorem Many.solvers : ShortLived.Many.Solvers := ShortLived.Many.solvers
theorem Answered.bound : ShortLived.Answered.Bound := ShortLived.Answered.bound
theorem Answered.covers : ShortLived.Answered.Covers := ShortLived.Answered.covers
theorem Answered.boundRules : ShortLived.Answered.BoundRules := ShortLived.Answered.boundRules
theorem Answered.boundQuantum : ShortLived.Answered.BoundQuantum := ShortLived.Answered.boundQuantum
theorem Answered.solvers : ShortLived.Answered.Solvers := ShortLived.Answered.solvers
theorem plantedSize : Common.Ladder.PlantedSize := Common.Ladder.plantedSize
theorem agrees : Fips204.Agrees := Fips204.agrees
theorem bound : Nilas.Bound := Nilas.bound
theorem covers : Nilas.Covers := Nilas.covers
theorem boundRules : Nilas.BoundRules := Nilas.boundRules
theorem boundQuantum : Nilas.BoundQuantum := Nilas.boundQuantum
theorem atRows : Nilas.AtRows := Nilas.atRows
theorem atRowsQuantum : Nilas.AtRowsQuantum := Nilas.atRowsQuantum
theorem solvers : Nilas.Solvers := Nilas.solvers
theorem singleUse : Nilas.SingleUse := Nilas.singleUse
theorem correct : Nilas.Correct := Nilas.correct
theorem fairBlame : Nilas.FairBlame := Nilas.fairBlame
theorem coordinatorFits : Nilas.CoordinatorFits := Nilas.coordinatorFits
theorem U.bound : Nilas.U.Bound := Nilas.U.bound
theorem U.boundRules : Nilas.U.BoundRules := Nilas.U.boundRules
theorem U.boundQuantum : Nilas.U.BoundQuantum := Nilas.U.boundQuantum
theorem U.atRows : Nilas.U.AtRows := Nilas.U.atRows
theorem U.atRowsQuantum : Nilas.U.AtRowsQuantum := Nilas.U.atRowsQuantum
theorem U.solvers : Nilas.U.Solvers := Nilas.U.solvers
theorem U.ranked128 : Nilas.U.Ranked128 := Nilas.U.ranked128
theorem U.boundFew : Nilas.U.BoundFew := Nilas.U.boundFew
theorem U.atRowsFew : Nilas.U.AtRowsFew := Nilas.U.atRowsFew
theorem U.atRowsFewQuantum : Nilas.U.AtRowsFewQuantum := Nilas.U.atRowsFewQuantum
section Few
open Nilas Nilas.U Nilas.U.Dropped
variable (P : Params) (I : SigScheme Bytes fun _ => Out) (R : ℕ)
theorem U.coversFew (n) (𝒜 : Adversary P I) :
    (lazy Point.law (Few.verifiedFew P I R n 𝒜) (fun _ => none) True).toReal ≤ chanceFew P I R n 𝒜 :=
  Nilas.U.Few.coversFew P I R n 𝒜
theorem U.boundQuantumFew [Inhabited I.Sig] (W σ0 eS μ n qS V w qI q d h)
    (A : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)) (f : (Nilas.signer P).Fit W eS μ)
    (s : ShortLived.Many.Splits (Nilas.signer P) W σ0) (b : Bounded I qI) (mv : Nilas.Moves P I A.shadow qS V w)
    (c : A.Caps Move.isOracle 1 q d h) :
    chanceFew P I R n A.shadow ≤ U.rulesSide P I V W σ0 eS μ n R qS w qI (few R A.shadow) (Rules.quantum q d h) :=
  Nilas.U.Few.boundQuantumFew P I R W σ0 eS μ n qS V w qI q d h A f s b mv c
theorem U.fewQ_keeps (A : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)) :
    (fewQ P I R A).S = A.S ∧ (fewQ P I R A).shadow = few R A.shadow ∧
    (∀ enc q d h, A.Usual Move.isOracle enc q d h → (fewQ P I R A).Usual Move.isOracle enc q d h) ∧
    ∀ N, Sends Move.isOracle A.shadow N → Sends Move.isOracle (fewQ P I R A).shadow N :=
  Nilas.U.Few.fewQ_keeps P I R A
end Few
theorem Leak.bound : Nilas.Leak.Bound := Nilas.Leak.bound
theorem Leak.covers : Nilas.Leak.Covers := Nilas.Leak.covers
theorem Leak.boundRules : Nilas.Leak.BoundRules := Nilas.Leak.boundRules
theorem Leak.boundQuantum : Nilas.Leak.BoundQuantum := Nilas.Leak.boundQuantum
theorem Leak.atRows : Nilas.Leak.AtRows := Nilas.Leak.atRows
theorem Leak.atRowsQuantum : Nilas.Leak.AtRowsQuantum := Nilas.Leak.atRowsQuantum
theorem Leak.solvers : Nilas.Leak.Solvers := Nilas.Leak.solvers
theorem Leak.gathers : Nilas.Leak.Gathers := Nilas.Leak.gathers
theorem Leak.boundU : Nilas.Leak.BoundU := Nilas.Leak.boundU
theorem Leak.boundRulesU : Nilas.Leak.BoundRulesU := Nilas.Leak.boundRulesU
theorem Leak.boundQuantumU : Nilas.Leak.BoundQuantumU := Nilas.Leak.boundQuantumU
theorem Leak.solversU : Nilas.Leak.SolversU := Nilas.Leak.solversU
theorem Leak.atRowsU : Nilas.Leak.AtRowsU := Nilas.Leak.atRowsU
theorem Late.covers : Nilas.Late.Covers := Nilas.Late.covers
theorem Count.bound : Nilas.Count.Bound := Nilas.Count.bound
theorem Count.covers : Nilas.Count.Covers := Nilas.Count.covers
theorem Count.noLeak : Nilas.Count.NoLeak := Nilas.Count.noLeak
theorem Count.boundRules : Nilas.Count.BoundRules := Nilas.Count.boundRules
theorem Count.boundQuantum : Nilas.Count.BoundQuantum := Nilas.Count.boundQuantum
theorem Count.atRows : Nilas.Count.AtRows := Nilas.Count.atRows
theorem Count.atRowsQuantum : Nilas.Count.AtRowsQuantum := Nilas.Count.atRowsQuantum
theorem Count.solvers : Nilas.Count.Solvers := Nilas.Count.solvers
theorem Count.digests : Nilas.Count.Digests := Nilas.Count.digests
theorem Count.joins : Nilas.Count.Joins := Nilas.Count.joins
theorem Sent.bound : Nilas.Sent.Bound := Nilas.Sent.bound
theorem Sent.covers : Nilas.Sent.Covers := Nilas.Sent.covers
theorem Sent.wider : Nilas.Sent.Wider := Nilas.Sent.wider
theorem Sent.pointwise : Nilas.Sent.Pointwise := Nilas.Sent.pointwise
theorem Sent.noLeak : Nilas.Sent.NoLeak := Nilas.Sent.noLeak
theorem Sent.boundRules : Nilas.Sent.BoundRules := Nilas.Sent.boundRules
theorem Sent.boundQuantum : Nilas.Sent.BoundQuantum := Nilas.Sent.boundQuantum
theorem Sent.atRows : Nilas.Sent.AtRows := Nilas.Sent.atRows
theorem Sent.atRowsQuantum : Nilas.Sent.AtRowsQuantum := Nilas.Sent.atRowsQuantum
/-! ## Witnesses and controls -/
theorem vouchesAreNeeded : Nilas.Witness.VouchesAreNeeded := Nilas.Witness.vouchesAreNeeded
theorem hostRun : Nilas.HostRun := Nilas.hostRun
theorem winsOnDistinctKeys : Nilas.Witness.WinsOnDistinctKeys := Nilas.Witness.winsOnDistinctKeys
theorem Sent.played : Nilas.Sent.Witness.Played := Nilas.Sent.Witness.played
theorem probes : ShortLived.Witness.Probes := ShortLived.Witness.probes
theorem notingFails : ShortLived.Witness.NotingFails := ShortLived.Witness.notingFails
theorem tableBinds : ShortLived.Witness.TableBinds := ShortLived.Witness.tableBinds
theorem oneAmongMany : ShortLived.Witness.OneAmongMany := ShortLived.Witness.oneAmongMany
theorem leftIsOpen : ShortLived.Witness.LeftIsOpen := ShortLived.Witness.leftIsOpen
open Nilas Nilas.Witness
theorem honestRunAtRows : ∀ w ∈ ShortLived.rows, ∀ (O : Oracles Unit w.b) (a : Rho × Mat) (Bd : Bounds) (op op' : ℕ → Seed)
    (salt salt' : Salt) (M : Bytes), WholeRun (rowParams w 2) lax O a Bd ⟨2, 3, 0, [(), (), ()]⟩ [1, 3] id op op' salt salt'
      ⟨0, 0, []⟩ [] M fun _ _ => () :=
  Nilas.honestRunAtRows
theorem ownDigestNeeded (P : Params) {IK : Type} (O : Oracles IK P.b) (a : Rho × Mat) (h : Dig) (t : Vec 8 Fq) (hT : P.T = 2)
    (r : Run IK P.b) (hh : r.h = h) (hn : r.L.n = 2) (hi : r.i = 1) (ho : r.opened = none) (hk : r.key = none) :
    let x := laxRequests P O h t
    ∃ r₁ m, Gives O (openLax P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 r) (.ok r.op, r₁) ∧
      Gives O (finish P a x.2.2.2.2.2 r₁) (.ok m, { r₁ with key := some t }) :=
  Nilas.ownDigestNeeded P O a h t hT r hh hn hi ho hk
theorem ownDigestRefuses (P : Params) {IK : Type} (O : Oracles IK P.b) (h : Dig) (t : Vec 8 Fq) (r : Run IK P.b)
    (hi : r.i = 1) (ho : r.opened = none) (hs : SignerSet P.T r.L [1, 2] r.i ∧ (laxRequests P O h t).2.1.length = P.T)
    (hd : (O (.share h 1 0)).1 ≠ r.cm) :
    let x := laxRequests P O h t
    Gives O («open» P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 r) (.error .ownCommitment, r) :=
  Nilas.ownDigestRefuses P O h t r hi ho hs hd
variable (P : Params) (h2 : 2 ≤ P.T) (h128 : P.T ≤ 128)
include h2 h128
theorem U.fewWon : U.chanceFew P loose 1 1 (forger' P) = 1 := Nilas.U.Few.fewWon P h2 h128
theorem U.fewLost : chance P lax 1 (forger P) = 1 ∧ U.chanceFew P lax 1 1 (forger P) = 0 := Nilas.U.Few.fewLost P h2 h128
theorem Leak.canBeWon : Leak.chance P lax 1 (Leak.quiet P lax (forger P)) = 1 := Nilas.Leak.Witness.canBeWon P h2 h128
theorem Count.canBeWon : Count.chance P lax 1 (Leak.quiet P lax (forger P)) = 1 := Nilas.Count.Witness.canBeWon P h2 h128
theorem Sent.canBeWon : 1 ≤ Sent.chance P lax 1 (Leak.quiet P lax (forger P)) := Nilas.Sent.Witness.canBeWon P h2 h128
end Ml87
