import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Glaze.Game.Quantum.At228.Statement.InNumbers
import Glaze.Game.Quantum.Statement.Joined

/-! # Glaze on the engine, with seeds and samplers, against calls in superposition, with the engine's oracle `G` classical, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/Joined`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here.

* At `2¹²⁸` queries in `2⁶⁴` layers the terms that are no advantages sum to `2^-32.6`, and the last challenge of the argument leads them (`JoinedSizes`).
* This figure stands on SelfTargetMSIS with two calls of `H`. The step to the published form with one oracle loses `2⁻³²` at `q = 2¹¹⁶`, is void from `2¹²⁷` on, costs more than
  the argument in `2⁶⁴` layers, and takes a solver with no private oracle. A proof for a stock key pays the same step.
* By the estimate `x = d q 2⁻²²⁵` for a generic search and at `R = 1.55`, the key-only term leads. The fourth bound of `InFigures` then reads `2^-31.1`, against `2⁻³³` for a stock key,
  and the third reads `2^-30.2`. The sum of this term and the argument's passes 1 near `d q = 2²²³`.
* The bound is void from `d q = 2²²⁵` on, and at each depth from `2¹⁶⁸` calls of either kind on (`JoinedVoid`). The first is `2¹¹³` queries at full depth.
* These sums leave out the cross term with `keyRoot` and its part `2^0.56 R Qa spill`, for the mass that the sampler of heavy draws misses. `Sized` leaves it free, and `2⁻⁷²` voids the
  figures. The written sampler has `spill = 2⁻²⁷²`, where `Quantum/Statement/Summed` of this folder adds this term to the sum.
* The figures are no level of security. The key-only term is not bounded here, each root term multiplies its root, and `G` is called classically.
* The eight rows with `T < N` end at grid MLWE, which is no published problem. The run that signs on real messages has exact draws, outside the samplers of `Secure`.
* The terms of the engine sum some `2⁷²` advantages at the cap, so `2^-32.6` shows only if their mean is under `2⁻¹⁰⁵`.
* `d` counts layers of oracle calls alone. At `q = 2¹²⁸` the two databases of the solvers cost about `2²⁵⁶` steps. By estimate Glaze's MLWE costs about 193 bits and SelfTargetMSIS about 199. At the caps on moves the count
  `s l + s²` passes these estimates at each `q`, since `s` holds the reduction's own reads. So the ends have content only if memory that is read in superposition is cheap. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above layout rest rules setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (desk limits)
end Glaze.Game.At228.OnWire
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (EachSolver Networked Sized both byBorn hardnessBy holding' keyRoot liftedLaw seedPlain seedRoot wireGame)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Networked
export Glaze.Game.Quantum.Networked (Counts)
end Glaze.Game.At228.Quantum.Networked
noncomputable section
namespace Glaze.Game.At228.Quantum
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided (EngineWire.Desk EngineWire.Tables EngineWire.Parties EngineWire.Named EngineWire.Handle EngineWire.Input EngineWire.Name EngineWire.Move
  EngineWire.Move.Reply EngineWire.below EngineWire.toPrf EngineWire.toHash EngineWire.Tosses.State)
open MoulinUnaided.EngineWire (Suite naming wire compiling constants Bounded)
open MoulinUnaided.Engine.Shared (forTrapdoor solving forCk forRk forUk forSk)
open OnWire (limits desk)

variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R)) {Z : Type} (V : Z → Type)
variable {M Φ V} (𝒜 : Networked M Φ V) (ν : (z : Z) → PMF (V z))
variable (M Φ) (r : ℕ)
variable {M Φ}
variable (M Φ)

/-! ## The whole game -/
section Whole
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {Φ : Suite (setup Γ C R)} {V : Z → Type}
  (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- The adversary over ideal coins, an ideal dealer and exact draws, and the distributions of its oracles. -/
def Networked.bared := recast (unseeded C (𝒜.lifted ν r))
def baredLaw := both (liftedLaw (M := All.model D oneKey k n Qr) (Φ := Φ) ν r) (Ora₄.law (ρ := Γ.ρ))
end Whole
/-- The bound over ideal coins, for `k` deals and the bound `e` on the centres, at the advantage `x` of the key-only forger. -/
def joinedBound (Γ : Setting) (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr k : ℕ) (e : ℝ) (q d h l : ℕ) (x : ℝ) : ℝ :=
  (√(redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (wholeBound n Qr q d h (2 * l) Γ.ρ.N Γ.ρ.m x) + seedPlain n.R h k Γ.ρ.N) +
    seedRoot q d k) ^ 2
/-- A claim for all routines `P` and all adversaries within the counts, with `r` runs of the engine, `m` messages to its honest parties and `g` calls of `G`. -/
def OnAll (claim : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) (_r : ℕ) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z)) (_ : Networked (All.model P.draws oneKey k n Qr) Φ V) (_q _d _h _l _m _g : ℕ), Prop) : Prop :=
  ∀ Γ P oneKey k C R n Qr Φ r U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h l m g, C ⊆ U.1 → Networked.Counts 𝒜 q d h l → Bounded (𝒜.plays ν) m g →
    claim Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m g
/-- **Unforgeability with classical calls of `G`**, down to key-only forgery, and to SelfTargetMSIS with MLWE. The last line is the premise of `WholeSolvers`. -/
def Secure : Prop := OnAll fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m g => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (Networked.bared r 𝒜 ν) (2 * l)
  OnWire.forgery r A ≤ OnWire.total r A m g (joinedBound Γ C n Qr k e q d h l (keyOnly (shownDeal U) B)) ∧
  OnWire.forgery r A ≤ OnWire.total r A m g (joinedBound Γ C n Qr k e q d h l (hardness U B)) ∧
  (Networked.bared r 𝒜 ν).Counts q d h (2 * l)
/-- **The parts joined.** The chance of a forgery by Born's rule meets the same bounds at the advantages of the circuits that `WholeSolvers` names. All advantages are read on shadows. -/
def JoinedAssembled : Prop := OnAll fun Γ P oneKey k C R n Qr Φ r U j _ _ ν 𝒜 q d h l m g => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (wireGame Φ (rules r) ((rest C R (All.model P.draws oneKey k n Qr)).after layout))
  let run := wholeCircuit n Qr C U j (baredLaw (Φ := Φ) r ν) (Networked.bared r 𝒜 ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ OnWire.total r (𝒜.plays ν) m g (joinedBound Γ C n Qr k e q d h l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **The classical calls of the engine's solvers** are those of the adversary, the dealer, the honest steps and one verification. Calls of the PRF are not counted. -/
def EngineCalls : Prop := OnAll fun Γ _ _ k _ _ n _ Φ r _ _ _ _ ν 𝒜 q d h l _ _ => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 →
  EachSolver _ Φ r fun L a => 𝒜.Spends ν L a q d (h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (l + 1) + 2 ^ 17 * n.Qa)

/-! ## Figures -/
/-- The root of the argument's terms, and a bound on the sum of all roots but that of the key-only term. -/
def argumentRoot (n : Numbers) (N q d h l : ℕ) : ℝ :=
  1.027 * (proofRoot q d h (2 ^ 6 * l) (N * n.Qa) + √(proofPlain q d h (2 ^ 6 * l) (N * n.Qa))) ^ (1 - 1 / 16384 : ℝ)
def otherRoots (q d h : ℕ) : ℝ := let s : ℝ := q + h + 2 ^ 89
  3.28 * √(d * q) / 2 ^ 114 + 80 * s * √s / 2 ^ 256 + s / 2 ^ 197 + 3 * √q / 2 ^ 96 + 0.42 / 2 ^ 32
/-- Four bounds on `p` in the form of `Quantum.Reading`, where `s` sums the advantages against the engine and its channels, `y` is the root of the key-only term and `a` that of the argument.
The sums below leave out the cross term with `y` and the remainder `spill` inside `y`.
* The first follows the counts. Its terms that are no advantages come to `2^-65.2` with no query, and to `2^-63.1` at `2⁹⁶` and `2^-32.5` at `2¹²⁸` queries in `2⁶⁴` layers.
* The second is a split. Its figure `2^-51.4` sums squares and plain terms beside the argument. The cross term with `a` is larger, near `2⁻⁴¹` at the cap (computed).
* The third prints the sum of the terms beside `s` and `y` up to `2¹²⁸` queries in `2⁶⁴` layers, where the argument leads them.
* The fourth keeps the shape of `Secure`, where the last challenge (`10.58/2³⁶`, near `2^-32.6`) adds to the key-only term under the root. So its cross term is small. -/
def InFigures (q d h : ℕ) (p s y a : ℝ) : Prop :=
  (q ≤ 2 ^ 128 → p ≤ s + 1.0003 * (y + otherRoots q d h) ^ 2 + 1.001 / 2 ^ 66) ∧
  (q ≤ 2 ^ 128 → p ≤ s + 1.0003 * ((y + a) ^ 2 + 2 * (77 / 2 ^ 32) * (y + a)) + 2 ^ (-51.4 : ℝ)) ∧
  (q ≤ 2 ^ 128 → p ≤ s + 1.0003 * (y ^ 2 + 2 * (3.25 / 2 ^ 18) * y) + 2 ^ (-32.6 : ℝ)) ∧
  (q ≤ 2 ^ 128 → p ≤ s + 1.0003 * (√(y ^ 2 + 10.58 / 2 ^ 36) + 78 / 2 ^ 32) ^ 2 + 1.001 / 2 ^ 66)
/-- **The bound in numbers**, at 256 deals and the precision of Table 9 of proofs/glaze.md. -/
def JoinedSizes : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) n Qr r q d h l m g (x : ℝ),
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h l m g → 0 ≤ x → InFigures q d h (OnWire.total r A m g (joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x))
    (engineAdvantages r A m g) (keyRoot n x) (argumentRoot n Γ.ρ.N q d h l)
/-- **Where the bound is void**: from `d q = 2²²⁵` on, and at each depth from `2¹⁶⁸` calls of either kind on. There `Secure` holds for no reason. -/
def JoinedVoid : Prop := ∀ Γ C n Qr k e q d h l x, 2 ^ 225 ≤ d * q ∨ 2 ^ 168 ≤ q + h → 1 ≤ argumentRoot n Γ.ρ.N q d h l ∧
  (Γ.Fits n → 0 ≤ x → 1 ≤ joinedBound Γ C n Qr k e q d h l x)
/-- **Unforgeability in numbers.** `Sized` leaves dealer, rotation and heavy draws free within the figures. The setting of `Glaze/Game/Statement/Closed` meets it. Chances are those of shadows. -/
def SecureInFigures : Prop := OnAll fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m g => k = 256 → P.Meets (2⁻¹ ^ 44) →
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h l m g → let A := 𝒜.plays ν
  InFigures q d h (OnWire.forgery r A) (engineAdvantages r A m g)
    (keyRoot n (hardness U (wholeForger n Qr C U j (baredLaw (Φ := Φ) r ν) (Networked.bared r 𝒜 ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h l)

end Glaze.Game.At228.Quantum
