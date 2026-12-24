import Graupel.Flat.Proof.Costs.Signer
import Graupel.Flat.Statement.Corollaries
/-! # Flat Graupel: the calls of the solvers for MLWE and SelfTargetMSIS -/
noncomputable section
namespace Graupel.Flat.Count
open Classical Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Sign (Caps)
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_add costs_le costs_elim costs_drawn costs_sample)
variable {Q' : Type} {R : Q' → Type} {w : Q' → ℕ} (C : Caps)
attribute [local irreducible] Whole.Costs Law.Calls

theorem keyless (G) {up : (z : Inner) → Prog Q' R z.Ans} (u : ∀ z, Weighs w (up z) 1) (r) :
    Priced (Signer.keyless C G up r) w 1 ⟨1, 0, 16, 2, 32, 0⟩ :=
  ⟨fun _ _ => costs_map (reading u ..), fun _ _ => looked u .., fun x j s => fresh C (fun _ => Rejection.idealBlock) x j s,
    fun _ _ _ => costs_drawn fun _ => costs_drawn fun _ => costs_add (m := 0) (firstPick (looked u _) _) fun _ =>
      costs_elim (costs_map (costs_sample _)) fun _ => costs_drawn fun _ => costs_map (costs_sample _),
    fun _ _ _ _ => pure, by decide, fun _ _ _ => telling (blind (looked u _) _) .., fun _ _ _ => unlocked C ..⟩
theorem pays_toKey : Pays (Signer.toKey C) (fun _ => 1) 0 (Fee.call ⟨1, 0, 16, 2, 32, 0⟩) 0 (6 * 1) := by
  have u (z) : Weighs (sided (fun _ => 1) 0) (Signer.outer z) 1 := by
    rcases z with (_ | _) | _
    exacts [costs_call _ le_rfl, costs_call _ zero_le_one, costs_call _ zero_le_one]
  refine ⟨fun _ => ?_, fun x s => ?_, fun _ s => ?_⟩ <;> dsimp only [Signer.toKey, Signer.toForger]
  · exact costs_drawn fun _ => costs_drawn fun _ => costs_drawn fun _ => pure
  · exact hosted C (fun k : Signer.Given × (Fin 128 → ℝ) => keyless C k.1 u k.2) _ x s
  · exact costs_map ((keyless C s.1.1 u s.1.2).forges ..)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} (S : Finset Party) {A : Adversary F T N} {qH M : ℕ}
  (b : Bounded F T N A qH M)
include b
theorem keySolver (a t) : Asks (Flat.keySolver F T N S A a t) (qH + 2 ^ 13 * (M + 2)) :=
  ((run (pays_toKey caps) (freshBlocks _ S b (k := 5376) (by simp [Rate.Covers, Fee.rate, Fee.up])) (a, t)).mono
    (by dsimp only; omega)).calls fun _ => le_rfl
theorem targetSolver (a t) : Asks (Flat.targetSolver F T N S A a t) (qH + 2 ^ 13 * (M + 2)) := by
  have H (y : Bytes) : Weighs (fun _ => 1) (World.rom.hash y) 1 := costs_call _ le_rfl
  refine (costs_le (run (pays_toForger caps) (freshBlocks _ S b (k := 5376) (by simp [Rate.Covers, Fee.rate, Fee.up])) _)
    (fun _ => costs_add (m := 0) (costs_add (digest H ..) fun _ => costs_add (m := 0) (H _) fun _ => pure) fun _ => pure)
    (by dsimp only; omega)).calls fun _ => le_rfl
end Graupel.Flat.Count
