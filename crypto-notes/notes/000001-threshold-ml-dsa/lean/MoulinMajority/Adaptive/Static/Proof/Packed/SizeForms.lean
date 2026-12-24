-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.SizeForms`.
import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset
variable {G : Setup} (t : Task G)

@[simp] theorem zeroed_3 : zeroed t 3 = 22 * polysPerVector t + 764 * attemptGroups t := rfl
@[simp] theorem zeroed_4 : zeroed t 4 = 3 * polysPerVector t + 764 * attemptGroups t := rfl
@[simp] theorem zeroed_5 : zeroed t 5 = 320 * attemptGroups t := rfl
@[simp] theorem zeroed_6 : zeroed t 6 = 352 * attemptGroups t := rfl
@[simp] theorem zeroed_7 : zeroed t 7 = 373 * attemptGroups t := rfl
@[simp] theorem zeroed_8 : zeroed t 8 = 75 * attemptGroups t := rfl
@[simp] theorem zeroed_9 : zeroed t 9 = 30 * attemptGroups t := rfl
@[simp] theorem zeroed_10 : zeroed t 10 = 15 * attemptGroups t := rfl
@[simp] theorem zeroed_11 : zeroed t 11 = 2 * attemptGroups t := rfl
theorem zeroed_late {n : ℕ} (h : 12 ≤ n) : zeroed t n = 0 := by
  unfold zeroed
  rw [List.getD_eq_default]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

theorem start_succ {n : ℕ} (h : 3 ≤ n) : start t (n + 1) = start t n + zeroed t n := by
  unfold start
  rw [Finset.sum_Ico_succ_top h]
@[simp] theorem start_3 : start t 3 = 0 := by simp [start]
@[simp] theorem start_4 : start t 4 = 22 * polysPerVector t + 764 * attemptGroups t := by rw [start_succ t le_rfl]; simp
@[simp] theorem start_5 : start t 5 = 25 * polysPerVector t + 1528 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_6 : start t 6 = 25 * polysPerVector t + 1848 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_7 : start t 7 = 25 * polysPerVector t + 2200 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_8 : start t 8 = 25 * polysPerVector t + 2573 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_9 : start t 9 = 25 * polysPerVector t + 2648 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_10 : start t 10 = 25 * polysPerVector t + 2678 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_11 : start t 11 = 25 * polysPerVector t + 2693 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring
@[simp] theorem start_12 : start t 12 = 25 * polysPerVector t + 2695 * attemptGroups t := by rw [start_succ t (by norm_num)]; simp; ring

@[simp] theorem shown_3 : openedIn t 3 = 22 * polysPerVector t + 764 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_4 : openedIn t 4 = 3 * polysPerVector t + 764 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_5 : openedIn t 5 = polysPerVector t + 320 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_6 : openedIn t 6 = polysPerVector t + 352 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_7 : openedIn t 7 = 373 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_8 : openedIn t 8 = 75 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_9 : openedIn t 9 = 30 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_10 : openedIn t 10 = 15 * attemptGroups t := by simp [openedIn, ahead]
@[simp] theorem shown_11 : openedIn t 11 = 244 * attemptGroups t := by simp [openedIn, ahead]; ring

theorem place_succ (b : Bool) (n : ℕ) : place t b (n + 1) = place t b n + gives t b n := by
  unfold place; rw [Finset.sum_range_succ]
theorem gives_false (n : ℕ) : gives t false n = if n = 2 then (count t false).1 else if n = 3 then 2 * roots t
    else if 4 ≤ n ∧ n ≤ 10 then zeroed t n + (if n = 5 then polysPerVector t else 0) else 0 := by
  simp only [gives, Finset.mem_Icc, Bool.false_eq_true, ↓reduceIte]
theorem gives_true (n : ℕ) : gives t true n = if n = 2 then (count t true).1 else if n = 6 then t.slots * polysPerVector t else 0 := by
  simp only [gives, ↓reduceIte]
@[simp] theorem place_0 (b : Bool) : place t b 0 = 0 := by simp [place]
@[simp] theorem place_1 (b : Bool) : place t b 1 = 0 := by rw [place_succ]; cases b <;> simp [gives]
@[simp] theorem place_2 (b : Bool) : place t b 2 = 0 := by rw [place_succ]; cases b <;> simp [gives]
@[simp] theorem place_3 (b : Bool) : place t b 3 = (count t b).1 := by rw [place_succ]; cases b <;> simp [gives]
@[simp] theorem place_false_4 : place t false 4 = (count t false).1 + 44 * polysPerVector t + 1528 * attemptGroups t := by
  rw [place_succ, gives_false]; simp [roots]; ring
@[simp] theorem place_false_5 : place t false 5 = (count t false).1 + 47 * polysPerVector t + 2292 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_false_6 : place t false 6 = (count t false).1 + 48 * polysPerVector t + 2612 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_false_7 : place t false 7 = (count t false).1 + 48 * polysPerVector t + 2964 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_false_8 : place t false 8 = (count t false).1 + 48 * polysPerVector t + 3337 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_false_9 : place t false 9 = (count t false).1 + 48 * polysPerVector t + 3412 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_false_10 : place t false 10 = (count t false).1 + 48 * polysPerVector t + 3442 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_false_11 : place t false 11 = (count t false).1 + 48 * polysPerVector t + 3457 * attemptGroups t := by
  rw [place_succ, gives_false]; simp; ring
@[simp] theorem place_true_4 : place t true 4 = (count t true).1 := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_5 : place t true 5 = (count t true).1 := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_6 : place t true 6 = (count t true).1 := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_7 : place t true 7 = (count t true).1 + t.slots * polysPerVector t := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_8 : place t true 8 = (count t true).1 + t.slots * polysPerVector t := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_9 : place t true 9 = (count t true).1 + t.slots * polysPerVector t := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_10 : place t true 10 = (count t true).1 + t.slots * polysPerVector t := by rw [place_succ, gives_true]; simp
@[simp] theorem place_true_11 : place t true 11 = (count t true).1 + t.slots * polysPerVector t := by rw [place_succ, gives_true]; simp
theorem place_late (b : Bool) {n : ℕ} (h : 11 ≤ n) : place t b n = place t b 11 := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [place_succ, ih]
    cases b
    · rw [gives_false, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_zero]
    · rw [gives_true, if_neg (by omega), if_neg (by omega), Nat.add_zero]
theorem place_mono (b : Bool) {n n' : ℕ} (h : n ≤ n') : place t b n ≤ place t b n' := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih => rw [place_succ]; omega
end MoulinMajority.Adaptive.Packed
