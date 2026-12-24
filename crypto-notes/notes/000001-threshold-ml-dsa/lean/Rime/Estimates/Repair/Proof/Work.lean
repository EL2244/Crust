import Rime.Estimates.Proof.Work
import Rime.Estimates.Repair.Proof.Guarded.Signer
import Rime.Estimates.Repair.Proof.KeyGeneration.Plan
import Rime.Estimates.Repair.Proof.Via
open Common.Hop Rime.Estimates.Masked
noncomputable section
namespace Rime.Estimates.Repair.Masked
open Rime.Estimates.Masked
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Rest.Share (calls_then calls_elim work)
variable {ρ : Row} {W : World ρ.n}
instance countable_ans (x : (signer ρ W).P) : Countable ((signer ρ W).A x) := by cases x <;> infer_instance

section All
local notation "every" => fun _ : Ask (setting ρ W) (Masked.Point ρ W) => true
export Rime.Estimates.Masked (all_values all_offer all_share all_flag)
theorem all_step (g a room x l) : Law.Calls every (step g a room x l) (work ρ) := by
  have w : ρ.K * 2 + 24 ≤ work ρ := by unfold work; nlinarith
  have ws : ρ.n * 1 + (ρ.K * 16 + (1 + (1 + (ρ.K * 2 + 2) + (ρ.n + 1 + (ρ.K * 2 + 0))))) ≤ work ρ := by unfold work; nlinarith
  have wa : 1 + (ρ.K * 2 + 2) + (ρ.K * (1 + ρ.n * 1) + 0) ≤ work ρ := by unfold work; nlinarith
  cases x with
  | offer => rw [step]; exact calls_ite (calls_then all_offer (by omega) fun _ => calls_pure _) (calls_pure _)
  | commit u salt =>
    rw [step]
    exact calls_ite (calls_then (all_values _ _ _ _) (by omega) fun _ =>
      calls_ite (calls_then all_offer (by omega) fun _ => calls_pure _) (calls_pure _)) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [step]
    split
    · refine calls_ite (calls_then (all_values _ _ _ _) (by omega) fun _ => calls_ite ?_ (calls_pure _)) (calls_pure _)
      exact calls_then (Rest.Share.calls_digest (fun _ => calls_one _) _ _) (by omega) fun _ =>
        calls_then (calls_one _) (by omega) fun _ => calls_pure _
    · exact calls_pure _
  | sign u sd =>
    rw [step]
    split
    · refine calls_ite (Law.calls_mono ?_ ws) (calls_pure _)
      refine calls_add (calls_each fun _ => calls_ite (calls_one _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_each fun _ => Rest.Share.calls_steer (fun _ => calls_one _) ..) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_one _) fun _ => calls_add (all_values _ _ _ _) fun _ => calls_add (noise_calls ..) fun _ =>
        calls_add (calls_each fun _ => ?_) fun _ => calls_pure _
      exact calls_elim (calls_pure _) fun _ => all_flag _ _ _ _ _
    · exact calls_pure _
  | answer u want =>
    rw [step]
    split
    · refine calls_ite (Law.calls_mono ?_ wa) (calls_pure _)
      exact calls_add (all_values _ _ _ _) fun _ => calls_add (calls_each fun _ =>
        calls_elim (calls_pure _) fun _ => Law.calls_map.2 (all_share _ _ _ _ _ _)) fun _ => calls_pure _
    · exact calls_pure _
end All

export Rime.Estimates.Masked (Spares)
section Spared
variable {c : Ask (setting ρ W) (Masked.Point ρ W) → Bool} {a : Share (setting ρ W)} (h : Spares c a.i)
export Rime.Estimates.Masked (no_then no_each)
include h
export Rime.Estimates.Masked (no_H no_own no_offer no_values no_share no_flag)
theorem spared_step {e : ℕ} (hf : ∀ y, Law.Calls c (fips (ρ := ρ) (W := W) y) e) (g room x l) :
    Law.Calls c (step g a room x l) ((16 * ρ.K + 2) * e) := by
  cases x with
  | offer => rw [step]; exact calls_ite (no_then (no_offer h) fun _ => calls_pure _) (calls_pure _)
  | commit u salt =>
    rw [step]
    exact calls_ite (no_then (no_values h ..) fun _ => calls_ite (no_then (no_offer h) fun _ => calls_pure _) (calls_pure _)) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [step]
    split
    · refine calls_ite (no_then (no_values h ..) fun _ => calls_ite (calls_le (n := e + (e + 0)) (m := 0) ?_
        (fun _ => no_then (no_H h _) fun _ => calls_pure _) (by nlinarith)) (calls_pure _)) (calls_pure _)
      exact calls_add (hf _) fun _ => calls_add (hf _) fun _ => calls_pure _
    · exact calls_pure _
  | sign u sd =>
    rw [step]
    split
    · refine calls_ite (no_then (no_each fun _ => calls_ite (no_H h _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)) (calls_pure _)
      refine calls_le (n := ρ.K * (8 * e + (8 * e + 0))) (m := 0) (calls_each fun _ => ?_) (fun p => calls_ite ?_ (calls_pure _)) (by nlinarith)
      · exact calls_add (calls_each fun _ => Law.calls_map.2 (hf _)) fun _ =>
          calls_add (calls_each fun _ => Law.calls_map.2 (hf _)) fun _ => calls_pure _
      refine no_then (no_H h _) fun _ => no_then (no_values h ..) fun _ => no_then
        (noise_only _ _ _ (h.h _) (fun _ => h.own _ nofun) fun _ j _ n => h.pair j _ n nofun) fun _ =>
          no_then (no_each fun m => calls_elim (calls_pure _) fun _ => no_flag h ..) fun _ => calls_pure _
    · exact calls_pure _
  | answer u want =>
    rw [step]
    split
    · exact calls_ite (no_then (no_values h ..) fun _ => no_then (no_each fun m =>
        calls_elim (calls_pure _) fun _ => Law.calls_map.2 (no_share h ..)) fun _ => calls_pure _) (calls_pure _)
    · exact calls_pure _
end Spared
export Rime.Estimates.Masked (spares_barred)
theorem works (ρ : Row) (W : World ρ.n) : ∀ g a r x l, Law.Calls (fun _ => true) ((signer ρ W).step g a r x l) (work ρ) ∧
    Law.Calls (Keygen.Barred a.i) ((signer ρ W).step g a r x l) 0 := fun g a r x l =>
  ⟨all_step g a r x l, spared_step (e := 0) (spares_barred a.i) (fun _ => calls_call _ le_rfl) g r x l⟩
end Rime.Estimates.Repair.Masked
namespace Rime.Estimates.Repair.Strict.Masked
theorem blind (ρ : Row) (W : World ρ.n) : ∀ g i k k' E,
    (signer ρ W).step g ⟨i, k, E⟩ = (signer ρ W).step g ⟨i, k', E⟩ := fun _ _ _ _ _ => rfl
end Rime.Estimates.Repair.Strict.Masked
