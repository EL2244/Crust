import Flurry.Proof.ToPoolEval
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Tools.Mean
import Common.Oracle
import Common.Dist
import Common.Hardness
/-! # The pool with every early nonce put off is the simulator that draws its own hints -/
noncomputable section
open Common
namespace Flurry.ToPool
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} (g : (z : Bytes ⊕ Own G) → Plain G z) (A : Mat)

theorem reads_under {Q τ : Type} {R : Q → Type} (h : Kernel R τ) : Reads (under g h) fun o => g (.inr o) := fun _ _ => rfl
theorem reads_still : Reads (still g) fun o => g (.inr o) := fun _ _ => rfl
theorem hash_under {Q τ : Type} {R : Q → Type} (h : Kernel R τ) (y : Bytes) (t : τ) :
    run (under g h) (call (Sum.inl (Sum.inl y))) t = .pure (g (.inl y), t) := run_call ..
theorem hash_still (y : Bytes) (t : Unit) : run (still g) (call (Sum.inl y)) t = .pure (g (.inl y), t) := run_call ..
/-- The simulator's state is the player's, with the pool's counts. -/
def OffRel (_ : Mem G) (s : Kept G × (Slot G → ℕ)) (t : Kept G × Unit) : Prop :=
  t.1 = { s.1 with off := s.2 }
theorem off_parts (D : Kernel (Pool.Call.Reply (I := Slot G)) (Slot G → ℕ))
    (hE : ∀ i s, D (.early i) s = (unif (Vec 6 Fq)).map (·, update s i (s i + 1)))
    (hL : ∀ i s, D (.last i) s = ((G.row i.2).wide (s i + 1)).map (·, update s i 0)) :
    Parts (under g D) (still g) (sim A (pooled A)) (sim A (solo (trueKey A))) OffRel := by
  have eL := reads_under g D
  have eR := reads_still g
  refine ⟨fun _ _ _ _ _ _ r => r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro m x ⟨K, P⟩ ⟨_, u⟩ rfl
    refine ⟨_, run_readH eL x K P, (run_readH eR x _ u).trans ?_⟩
    cases x <;> rfl
  · rintro m y ⟨K, P⟩ ⟨_, u⟩ rfl
    exact ⟨_, run_readF (hash_under g _) y K P, run_readF (hash_still g) y _ u⟩
  · rintro m x d ⟨K, P⟩ ⟨_, u⟩ rfl
    exact rfl
  · rintro m grp i ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, after_sample, Option.elim, after_points eL, after_points eR, after_modify, after_pure]
    exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => hF _ _ _ rfl
  · rintro m o k ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, after_sample, Option.elim, after_ite, after_turns eL, after_turns eR, after_get,
      after_piecePads eL, after_piecePads eR, after_act, pooled, solo, ownKey, trueKey, run_map, run_bind, run_sample, run_pure,
      mean_map, mean_bind, mean_pure, after_modify, after_pure]
    refine mean_mono _ fun _ _ => ?_
    split_ifs
    · refine mean_mono _ fun _ _ => ?_
      rw [show (pure : Vec 6 Fq → PMF _) = PMF.pure from rfl, mean_pure]
      exact hF _ _ _ rfl
    · exact mean_mono _ fun _ _ => hF _ _ _ rfl
  · rintro m κ k r w v ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, Option.elim, after_base eL, after_base eR, after_byPair eL, after_byPair eR, after_modify]
    exact hF _ _ _ rfl
  · rintro m κ k r w v tag ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, Option.elim, after_base eL, after_base eR, after_byPair eL, after_byPair eR, after_modify,
      after_get, test, after_need, after_sample]
    split_ifs
    exacts [mean_mono _ fun _ _ => hF _ _ _ rfl, hF _ _ _ rfl]
  · rintro m k ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, Option.elim, after_modify, after_sample, after_pure]
    exact mean_mono _ fun _ _ => hF _ _ _ rfl
  · rintro m κ n k d a msg ct - - - - - ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, after_sample, Option.elim, after_ite, after_spins eL, after_spins eR, after_get, after_need, after_test,
      after_padsOf eL, after_padsOf eR, after_act, after_up, pooled, solo, putOff, ownHint, run_map, run_bind, run_sample, run_pure, run_call,
      under_game, hE, hL, run_readF (hash_under g _), run_readF (hash_still g),
      mean_map, mean_bind, mean_pure, after_modify, after_pure]
    refine mean_mono _ fun _ _ => ?_
    split_ifs
    · cases K.plant k.kid with
      | none => exact hF _ _ _ rfl
      | some p => exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => hF _ _ _ rfl
    · exact hF _ _ _ rfl
    · exact mean_mono _ fun _ _ => hF _ _ _ rfl
  · rintro m n k a ct w e b ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_bind, Option.elim, after_masks eL, after_masks eR, after_turns eL, after_turns eR, after_get,
      after_ite, after_sample, after_set, after_pure, after_test]
    split_ifs
    exacts [hF _ _ _ rfl, mean_mono _ fun _ _ => hF _ _ _ rfl, hF _ _ _ rfl]
  · rintro m k j x ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [sim, after_byPair eL, after_byPair eR]
    exact hF _ _ _ rfl
  · rintro m k j x tag ⟨K, P⟩ ⟨_, u⟩ rfl F F' hF
    simp only [guard, sim, after_bind, Option.elim, after_byPair eL, after_byPair eR, after_pure]
    exact hF _ _ _ rfl
end Flurry.ToPool
