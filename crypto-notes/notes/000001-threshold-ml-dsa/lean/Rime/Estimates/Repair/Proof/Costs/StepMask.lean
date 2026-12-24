import Rime.Estimates.Proof.Costs.StepBase
import Rime.Estimates.Proof.Costs.StepMask
import Rime.Estimates.Proof.Sessions.CountWorks
import Rime.Estimates.Repair.Proof.Costs.AskSpec
import Rime.Estimates.Repair.Proof.Costs.Plan
import Rime.Estimates.Repair.Proof.ShownShape
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Estimates.Repair.Masked
open Rime.Estimates.Masked
variable {ρ : Row} {W : World ρ.n}
export Rime.Estimates.Costs (Marks noise_marked)
section
variable {c : Ask (setting ρ W) (Masked.Point ρ W) → Bool} {h : ℕ} {a : ℕ → ℕ} (m : Marks c h a)
include m
export Rime.Estimates.Costs (mark_H mark_f mark_own mark_offer mark_values mark_share mark_flag)
theorem mark_step (g s room x l) : Law.Calls c (Masked.step g s room x l) (match x with
    | .offer => h | .commit .. => (ρ.K + 3) * h + ρ.K * a 2 + a 4 | .reveal .. => (ρ.K + 5) * h + ρ.K * a 2 + a 4
    | .sign .. => (18 * ρ.K + ρ.n + 4) * h + ρ.K * a 2 + a 4 + ρ.K * a 5 + ρ.n * a 9
    | .answer .. => (ρ.K + 6) * h + ρ.K * a 2 + a 4 + 4 * ρ.n * a 3) := by
  cases x with
  | offer => rw [Masked.step]; exact calls_ite (calls_add (m := 0) (mark_offer m) fun _ => calls_pure _) (calls_pure _)
  | commit u salt =>
    rw [Masked.step]
    exact calls_ite (calls_le (mark_values m ..) (fun _ => calls_ite (calls_add (m := 0) (mark_offer m) fun _ => calls_pure _) (calls_pure _))
      (le_of_eq (by ring))) (calls_pure _)
  | reveal u S cms sealed ctx M =>
    rw [Masked.step]
    split
    · exact calls_ite (calls_le (mark_values m ..) (fun _ => calls_ite (calls_add (Rest.Share.calls_digest' (mark_f m) ..) fun _ =>
        calls_add (m := 0) (mark_H m _) fun _ => calls_pure _) (calls_pure _)) (le_of_eq (by ring))) (calls_pure _)
    · exact calls_pure _
  | sign u sd =>
    rw [Masked.step]
    split
    · refine calls_ite (Law.calls_mono (n := ρ.n * h + (ρ.K * (8 * h + (8 * h + 0)) + (h + (h + (ρ.K * (h + a 2) + (a 4 + (h + 0))) +
        (h + ρ.n * a 9 + (ρ.K * (h + a 5) + 0)))))) ?_ (le_of_eq (by ring))) (calls_pure _)
      refine calls_add (calls_each fun _ => calls_ite (mark_H m _) (calls_pure _)) fun _ => calls_ite ?_ (calls_pure _)
      refine calls_add (calls_each fun _ => ?_) fun _ => calls_ite ?_ (calls_pure _)
      · exact calls_add (calls_each fun _ => Law.calls_map.2 (mark_f m _)) fun _ =>
          calls_add (calls_each fun _ => Law.calls_map.2 (mark_f m _)) fun _ => calls_pure _
      refine calls_add (mark_H m _) fun _ => calls_add (mark_values m ..) fun _ =>
        calls_add (noise_marked _ _ _ (m.tag _) (fun _ => m.own _) fun _ _ => m.pair ..) fun _ =>
          calls_add (calls_each fun _ => ?_) fun _ => calls_pure _
      exact Rest.Share.calls_elim (calls_pure _) fun _ => mark_flag m ..
    · exact calls_pure _
  | answer u want =>
    rw [Masked.step]
    split
    · split_ifs with e
      · refine calls_le (m := 4 * (h + ρ.n * a 3) + 0) (mark_values m ..) (fun _ => calls_add (Law.calls_mono
          (Shown.calls_sum (w := fun j => if want j then h + ρ.n * a 3 else 0) fun j => ?_) ?_) fun _ => calls_pure _) (le_of_eq (by ring))
        · rename_i f _ _
          cases f.c j <;> cases want j <;> first | exact Law.calls_map.2 (mark_share m ..) | trivial
        · rw [← sum_filter, sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ e.2
      · exact calls_pure _
    · exact calls_pure _
end
export Rime.Estimates.Costs (marks_all)
theorem stepsFlags : StepsFlags := fun ρ W g a room x l =>
  Law.calls_mono (mark_step marks_all g a room x l) (by cases x <;> simp only [costFlags] <;> omega)
theorem maskedSettles : MaskedSettles := fun ρ W g a room c b m r s z h w x l => by
  have u := w x l
  obtain ⟨o, other⟩ := l
  cases x with
  | offer =>
    simp only [Masked.step] at u ⊢
    split_ifs with e
    · exact settles_offer e (calls_add (m := 0) h fun _ => trivial) (leaves_then fun _ => ⟨rfl, rfl⟩)
    · exact settles_idle rfl rfl
  | commit u₀ salt =>
    simp only [Masked.step] at u ⊢
    split_ifs at u ⊢ with e
    · refine settles_busy u (leaves_then fun v => ?_) (.inr ⟨e.2.2, by omega⟩)
      split_ifs
      · exact leaves_then fun _ => (paid_token (j := r + s + z) e.2.1 e.2.2 (by omega)).1
      · exact (paid_token (j := owes r s z ⟨o, other⟩) e.2.1 e.2.2 (by omega)).2
    · exact settles_idle rfl rfl
  | reveal u₀ S cms sealed ctx M =>
    rcases other with _ | ⟨k, _ | c' | c'⟩
    · exact settles_idle rfl rfl
    · simp only [Masked.step] at u ⊢
      split_ifs at u ⊢ with e
      · have gone : Paid (G := setting ρ W) room (m + r + s + z) r (r + s + z) 0 [] := paid_drop rfl rfl (by omega)
        refine settles_busy u (leaves_then fun v => ?_) (.inl (show r ≤ r + s + z by omega))
        split_ifs
        · refine leaves_then fun mu => leaves_then fun ct => ?_
          show Paid _ _ _ _ _ _
          cases room.bind ct
          exacts [gone, paid_drop rfl rfl (show s + z + r ≤ r + s + z by omega)]
        · exact gone
      · exact settles_idle rfl rfl
    all_goals exact settles_idle rfl rfl
  | sign u₀ sd =>
    rcases other with _ | ⟨k, _ | c' | c'⟩
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · simp only [Masked.step] at u ⊢
      split_ifs at u ⊢ with e
      · have gone : Paid (G := setting ρ W) room (m + r + s + z) s (s + z) 0 [] := paid_drop rfl rfl (by omega)
        refine settles_busy u (leaves_then fun o => ?_) (.inl (show s ≤ s + z by omega))
        split_ifs
        · refine leaves_then fun p => ?_
          split_ifs
          · exact leaves_then fun _ => leaves_then fun _ => leaves_then fun _ => leaves_then fun _ =>
              paid_drop rfl rfl (show z + s ≤ s + z by omega)
          · exact gone
        · exact gone
      · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
  | answer u₀ want =>
    rcases other with _ | ⟨k, _ | c' | c'⟩
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · exact settles_idle rfl rfl
    · simp only [Masked.step] at u ⊢
      split_ifs at u ⊢ with e
      · exact settles_busy u (leaves_then fun _ => leaves_then fun _ => paid_drop rfl rfl (show 0 + z ≤ z by omega)) (.inl le_rfl)
      · exact settles_idle rfl rfl
end Rime.Estimates.Repair.Costs
