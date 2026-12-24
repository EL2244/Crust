import Glaze.Game.Quantum.At228.Quantum.Statement.Joined
import Glaze.Game.Quantum.Statement.OnNetwork

/-! # Glaze on the engine's own network, with seeds and samplers, against calls in superposition, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/OnNetwork`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here.

The bound is `joinedBound` of this folder, so its figures, limits and void region are those of `Quantum/Statement/Joined` here. The engine's channels, echoes, tosses and reference
string are ideal. The terms of the engine sum up to `2^69.6` advantages at the cap, so `2^-32.6` shows only if their mean is under `2⁻¹⁰²`.
That figure holds up to `2¹²⁸` queries in `2⁶⁴` layers at the caps of `NetSized`. It leaves out the cross term and the remainder `spill`, which `Quantum/Statement/Summed` of this folder adds
at `2⁻²⁷²`. The bound is void from `d q = 2²²⁵` on and from `2¹⁶⁸` calls on. The databases of the solvers cost about `2²⁵⁶` steps at `q = 2¹²⁸`, unless memory that is read in superposition
is cheap. The run that signs has exact draws, outside the game of `NetSecure`, and the control that wins has no deal. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (EachNetSolver NetSized Netted both byBorn hardnessBy holding' keyRoot netAdvantages netGame)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Netted
export Glaze.Game.Quantum.Netted (Counts)
end Glaze.Game.At228.Quantum.Netted
noncomputable section
namespace Glaze.Game.At228.Quantum
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open Finset hiding image
open Moulin.Engine (Crs forCk forRk forUk forSk)

variable {Γ : Setting} {P : Above Γ} (C : Finset (Party Γ.ρ)) (R : ℕ) (M : Model P.scheme) {Z : Type} (V : Z → Type)
variable (r : ℕ)
variable {C R M V} (𝒜 : Netted C R M V) (ν : (z : Z) → PMF (V z))

/-! ## The whole game -/
section Whole
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} (𝒜 : Netted C R (All.model D oneKey k n Qr) V)
/-- The adversary over ideal coins, an ideal dealer and exact draws, and the distributions of its oracles. -/
def Netted.bared := recast (unseeded C (𝒜.lifted r ν))
def Netted.baredLaw := both (𝒜.liftedLaw r ν) (Ora₄.law (ρ := Γ.ρ))
end Whole
/-- A claim for all routines `P` and all adversaries with `2 l` moves, at `k` deals and `r` runs of the engine. -/
def OnNetAll (claim : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (_r : ℕ) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ) (Z : Type) (V : Z → Type)
    (_ : (z : Z) → PMF (V z)) (_ : Netted C R (All.model P.draws oneKey k n Qr) V) (_q _d _h _l : ℕ), Prop) : Prop :=
  ∀ Γ P oneKey k C R n Qr r U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h l, C ⊆ U.1 → Netted.Counts 𝒜 q d h (2 * l) →
    claim Γ P oneKey k C R n Qr r U j Z V ν 𝒜 q d h l
/-- **Unforgeability on the network**, down to key-only forgery, and to SelfTargetMSIS with MLWE. The last line is the premise of `WholeSolvers`. -/
def NetSecure : Prop := OnNetAll fun Γ P _ k C _ n Qr r U j _ _ ν 𝒜 q d h l => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (Netted.baredLaw r ν 𝒜) (Netted.bared r ν 𝒜) (2 * l)
  OnEngine.forgery r A ≤ OnEngine.total r A (joinedBound Γ C n Qr k e q d h l (keyOnly (shownDeal U) B)) ∧
  OnEngine.forgery r A ≤ OnEngine.total r A (joinedBound Γ C n Qr k e q d h l (hardness U B)) ∧
  (Netted.bared r ν 𝒜).Counts q d h (2 * l)
/-- **The parts joined.** The chance of a forgery by Born's rule meets the same bounds at the advantages of the circuits that `WholeSolvers` names. All advantages are read on shadows. -/
def NetAssembled : Prop := OnNetAll fun Γ P oneKey k C R n Qr r U j _ _ ν 𝒜 q d h l => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (netGame C R (All.model P.draws oneKey k n Qr) r)
  let run := wholeCircuit n Qr C U j (Netted.baredLaw r ν 𝒜) (Netted.bared r ν 𝒜) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ OnEngine.total r (𝒜.plays ν) (joinedBound Γ C n Qr k e q d h l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **The classical calls of the engine's solvers** are those of the adversary, the dealer, the honest steps and one verification. -/
def NetCalls : Prop := OnNetAll fun Γ _ _ k C R n _ r _ _ _ _ ν 𝒜 q d h l => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 → EachNetSolver C R _ r fun L =>
  (𝒜.through ((holding' ν).comp L)).Caps (fun _ => true) 1 q d (h + k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 22 * (2 * l + 1) + 2 ^ 17 * n.Qa)

/-! ## Figures -/
/-- **The bound in numbers**, at 256 deals and the precision of Table 9 of proofs/glaze.md. -/
def NetSizes : Prop := ∀ Γ (P : Above Γ) C R (M : Model P.scheme) (A : OnEngine.Attacker C R M) n Qr r q d h l (x : ℝ), NetSized Γ n Qr r d h l → 0 ≤ x →
  InFigures q d h (OnEngine.total r A (joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h l x)) (netAdvantages r A) (keyRoot n x) (argumentRoot n Γ.ρ.N q d h l)
/-- **Unforgeability in numbers.** `NetSized` leaves dealer, rotation and heavy draws free within the figures. Chances are those of shadows. -/
def NetInFigures : Prop := OnNetAll fun Γ P _ k C _ n Qr r U j _ _ ν 𝒜 q d h l => k = 256 → P.Meets (2⁻¹ ^ 44) → NetSized Γ n Qr r d h l → let A := 𝒜.plays ν
  InFigures q d h (OnEngine.forgery r A) (netAdvantages r A)
    (keyRoot n (hardness U (wholeForger n Qr C U j (Netted.baredLaw r ν 𝒜) (Netted.bared r ν 𝒜) (2 * l)))) (argumentRoot n Γ.ρ.N q d h l)

end Glaze.Game.At228.Quantum
