import Refine.PingoHelped.Proof.Dealt.DealsSets
/-! # Finite facts on next and rank -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

def force {β : Type} (x : ℕ) (f : ℕ → β) : β := match x with | 0 => f 0 | n + 1 => f (n + 1)
theorem force_eq {β : Type} (x : ℕ) (f : ℕ → β) : force x f = f x := by cases x <;> rfl
def small : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, s => decide (s < 2 ^ 23) && force (nx s) (small n)
theorem small_iter : ∀ n s, small n s = true → ∀ j < n, nx^[j] s < 2 ^ 23
  | 0, _, _, _, h => absurd h (by simp)
  | n + 1, s, h, j, hj => by
    simp only [small, force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => exact h.1
    | succ j => exact small_iter n _ h.2 j (by omega)
theorem table_sets : ∀ k < 5, small (Nat.choose 23 k) (2 ^ k - 1) = true := by decide +kernel
def walk : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, s => s :: force (nx s) (walk n)
theorem walk_eq : ∀ n s, walk n s = (List.range n).map (nx^[·] s)
  | 0, _ => rfl
  | n + 1, s => by rw [walk, force_eq, walk_eq n, List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
def ones (J : ℕ) : ℕ := ((List.range 11).filter J.testBit).length
theorem size_eq {J : ℕ} (h : J < 2 ^ 11) : size J = ones J := by
  rw [size, members, show 64 = 11 + 53 from rfl, List.range_add, List.filter_append, List.length_append,
    List.filter_eq_nil_iff (l := List.map _ _) |>.2 fun v hv => ?_]
  · rfl
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
theorem walks' : ∀ k < 7, walk (Nat.choose 11 k) (2 ^ k - 1) = (List.range (2 ^ 11)).filter (ones · = k) := by decide +kernel
theorem walks (k : ℕ) (h : k < 7) : walk (Nat.choose 11 k) (2 ^ k - 1) = coordinates k := by
  rw [walks' k h, coordinates]
  exact List.filter_congr fun J hJ => by rw [size_eq (List.mem_range.1 hJ)]
theorem ranks : ∀ k < 7, (walk (Nat.choose 11 k) (2 ^ k - 1)).map (rk 32 · 1) = List.range (Nat.choose 11 k) := by decide +kernel
theorem size_or {J i : ℕ} (hi : i < 64) (h : J.testBit i = false) : size (J ||| 2 ^ i) = size J + 1 := by
  refine (List.Perm.length_eq (l₂ := i :: members J) ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).2 fun v => ?_))
  · exact List.nodup_cons.2 ⟨by simp [members, h], List.nodup_range.filter _⟩
  · by_cases c : v = i
    · simp [members, c, hi]
    · simp [members, c, Nat.testBit_two_pow_of_ne (Ne.symm c)]
theorem mem_coordinates {k J : ℕ} : J ∈ coordinates k ↔ J < 2 ^ 11 ∧ size J = k := by simp [coordinates]
theorem coordinates_length {k : ℕ} (h : k < 7) : (coordinates k).length = Nat.choose 11 k := by rw [← walks k h, walk_eq]; simp
theorem rank_idx {k J : ℕ} (h : k < 7) (hJ : J ∈ coordinates k) : rk 32 J 1 = (coordinates k).idxOf J := by
  have r := ranks k h
  rw [walks k h] at r
  have lt := List.idxOf_lt_length_of_mem hJ
  have := congrArg (·[(coordinates k).idxOf J]?) r
  simpa [lt, List.getElem?_range (coordinates_length h ▸ lt)] using this

end Refine.PingoHelped.Dealt
