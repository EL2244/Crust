import Glaze.Game.Quantum.At228.Quantum.Statement.Joined
import Glaze.Game.Quantum.Statement.Tosses
import Glaze.Game.Quantum.At228.Statement.Whole
import Glaze.Game.Quantum.Statement.AllOracles

/-! # Glaze on the engine, with `G` for commitments and tosses called in superposition, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Quantum/Statement/AllOracles`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and
its remarks on the three forms of `G`, on limits and on the costs of the solvers hold here. The bound is `joinedBound` of this folder, so its figures and limits are those of
`Quantum/Statement/Joined` here, but for the classical calls of `G`.

* The adversary over ideal coins holds `bundles`, where one answer has `2⁵²²` bits. **So the forger and the solvers in `AllSecure`, `AllAssembled` and `AllInFigures` have no price as they are
  written here.** `Quantum/Statement/ShortAnswers` of this folder restates the bounds at circuits with short answers for commitments. A toss stays whole, about `2³³` entries.
* This is still not the quantum random oracle model for the whole protocol. The reference string, the escrow matrices, channel keys, coins and the names of pools and sessions are ideal.
* Calls of `G` count in the terms of the argument. So the bound is void from `d q = 2²²⁵` on and from `2¹⁶⁸` calls on, also calls of `G` alone (`AllVoid`). The figures take under `2⁹⁶` classical
  calls, where `Quantum/Statement/Joined` takes `2¹⁸⁰` calls of `G`.
* The figure `2^-32.6` at `2¹²⁸` queries in `2⁶⁴` layers leaves out the cross term and the remainder `spill`, which has no cap in `Sized`. `Quantum/Statement/ShortCounts` adds
  it to the sum at `2⁻²⁷²`, for the circuits on points. The tosses cost at most `2⁻¹¹⁹` there.
* A call of the model's `G` returns a whole toss, so `2¹²⁸` calls move `2¹⁶¹` entries. A slot of each solver that holds the compiler reads the written commitments and tosses at no count. So the ends
  have content only if memory that is read in superposition is cheap. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above layout rest rules setup)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.OnWire
export Glaze.Game.OnWire (desk limits)
end Glaze.Game.At228.OnWire
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Networked Sized both byBorn hardnessBy holding' keyRoot)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Networked
export Glaze.Game.Quantum.Networked (plays)
end Glaze.Game.At228.Quantum.Networked
namespace Glaze.Game.At228.Quantum.Tossing
export Glaze.Game.Quantum.Tossing (AllCounts AllEach Mailed SpendsWith allAdvantages allTotal gameLayer raised raisedLaw tossLoss)
end Glaze.Game.At228.Quantum.Tossing
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest _root_.Quantum OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Crs)
open MoulinUnaided (EngineWire.Desk EngineWire.Tables EngineWire.Parties EngineWire.Named EngineWire.Move EngineWire.below EngineWire.toPrf EngineWire.toHash
  EngineWire.Tosses.State EngineWire.Tosses.Call EngineWire.Tosses.Hash EngineWire.Tosses.Hash.Ans EngineWire.Op EngineWire.Op.Ans EngineWire.Prim EngineWire.Prim.Ans
  EngineWire.Attacker)
open MoulinUnaided.EngineWire (Suite Limits naming wire compiling constants earlier planted)
open MoulinUnaided.Engine.Shared (forTrapdoor solving forCk forRk forUk forSk trapdoorTerms hidingTerms)
open OnWire (limits desk)

variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)} {Z : Type} {V : Z → Type}
variable (M Φ) (r : ℕ)
variable {M Φ} (𝒜 : Networked M Φ V) (ν : (z : Z) → PMF (V z))
variable (M Φ)

/-! ## The whole game -/
section Whole
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} {n : Numbers} {Qr : ℕ} {Φ : Suite (setup Γ C R)} {V : Z → Type}
  (𝒜 : Networked (All.model D oneKey k n Qr) Φ V) (ν : (z : Z) → PMF (V z))
/-- The adversary over ideal coins, an ideal dealer and exact draws, and the distributions of its oracles. -/
def stripped := recast (unseeded C (raised r 𝒜 ν))
def strippedLaw := both (raisedLaw (M := All.model D oneKey k n Qr) (Φ := Φ) r ν) (Ora₄.law (ρ := Γ.ρ))
end Whole
/-- A claim for all routines `P` and all adversaries within the counts, with `r` runs of the engine and `m` messages to its honest parties. -/
def OnAllOracles (claim : ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) (_r : ℕ) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ)
    (Z : Type) (V : Z → Type) (_ : (z : Z) → PMF (V z)) (_ : Networked (All.model P.draws oneKey k n Qr) Φ V) (_q _d _h _l _m : ℕ), Prop) : Prop :=
  ∀ Γ P oneKey k C R n Qr Φ r U j Z V [∀ z, Countable (V z)] ν 𝒜 q d h l m, C ⊆ U.1 → AllCounts 𝒜 q d h l → Mailed (Networked.plays 𝒜 ν) m →
    claim Γ P oneKey k C R n Qr Φ r U j Z V ν 𝒜 q d h l m
/-- **Unforgeability with all oracles in superposition**, down to key-only forgery, and to SelfTargetMSIS with MLWE. The last line is the premise of `WholeSolvers`. -/
def AllSecure : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let A := 𝒜.plays ν; let B := wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l); let h' := h + 520 * l
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (keyOnly (shownDeal U) B)) ∧
  OnWire.forgery r A ≤ allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr k e q d h' l (hardness U B)) ∧
  (stripped r 𝒜 ν).Counts q d h' (2 * l)
/-- **The parts joined.** The chance of a forgery by Born's rule meets the same bounds at the advantages of the circuits that `WholeSolvers` names. All advantages are read on shadows. -/
def AllAssembled : Prop := OnAllOracles fun Γ P oneKey k C R n Qr Φ r U j _ _ ν 𝒜 q d h l m => ∀ e, Γ.Fits n → Γ.R.Tame → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  let L := (holding' ν).comp (gameLayer Φ (rules r) ((rest C R (All.model P.draws oneKey k n Qr)).after layout))
  let run := wholeCircuit n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l)
  ∀ T : Mixture (.random (both (All.protocol P.draws oneKey k).ν L.ν)) fun _ => true,
    let Bound (x : ℝ) := byBorn T (𝒜.through L) () ≤ allTotal r (𝒜.plays ν) (.quantum q d h) m (joinedBound Γ C n Qr k e q d (h + 520 * l) l x)
    Bound (keyOnly (shownDeal U) (curry (run _ _ .pure JointTest.Quantum.lastPair))) ∧ Bound (hardnessBy U run)
/-- **The classical calls of the engine's solvers** are those of `EngineCalls`, with two for a call of the adversary and `2¹¹` more for a move. -/
def AllCalls : Prop := OnAllOracles fun Γ _ _ k _ _ n _ Φ r _ _ _ _ ν 𝒜 q d h l _ => Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 →
  AllEach _ Φ r fun L a => SpendsWith 𝒜 ν 2 L a q d (2 * h + k * 2 ^ (Γ.ρ.N + 2) + (2 ^ 22 + 2 ^ 11) * (l + 1) + 2 ^ 17 * n.Qa)

/-! ## Figures -/
/-- **The bound in numbers**, at the figures of `Sized` with `h + 520 l` classical calls. Its separate count for `G` is not used and is set to 0. The tosses cost at most `2⁻¹¹⁹` up to `2¹²⁸` queries, so the four bounds of `InFigures` stand as they are. -/
def AllSizes : Prop := (∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 64, ∀ h ≤ 2 ^ 96, ∀ m ≤ 2 ^ 72, tossLoss (.quantum q d h) m ≤ 1 / 2 ^ 119) ∧
  ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (A : OnWire.Attacker M Φ) n Qr r q d h l m (x : ℝ), let h' := h + 520 * l
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h' l m 0 → 0 ≤ x → InFigures q d h' (allTotal r A (.quantum q d h) m (joinedBound Γ C n Qr 256 (2⁻¹ ^ 44) q d h' l x))
    (allAdvantages r A) (keyRoot n x) (argumentRoot n Γ.ρ.N q d h' l)
/-- **Unforgeability in numbers.** The remainder `spill` is free, and chances are those of shadows. -/
def AllInFigures : Prop := OnAllOracles fun Γ P _ k C _ n Qr Φ r U j _ _ ν 𝒜 q d h l m => k = 256 → P.Meets (2⁻¹ ^ 44) → let h' := h + 520 * l
  Sized Γ n (Fintype.card Φ.Tag) Qr r d h' l m 0 → let A := 𝒜.plays ν
  InFigures q d h' (OnWire.forgery r A) (allAdvantages r A)
    (keyRoot n (hardness U (wholeForger n Qr C U j (strippedLaw (Φ := Φ) r ν) (stripped r 𝒜 ν) (2 * l)))) (argumentRoot n Γ.ρ.N q d h' l)

end Glaze.Game.At228.Quantum.Tossing
