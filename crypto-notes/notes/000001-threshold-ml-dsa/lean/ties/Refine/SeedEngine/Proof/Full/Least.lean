import Refine.SeedEngine.Statement.Runs
/-! # The block counts of a check on whole products -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Classical

/-- One turn of the rule that lowers the counts. -/
def drop1 (n : ℕ) (out : List ℕ) (i : ℕ) : List ℕ :=
  if 2 < out[i]! ∧ n < (out.set i (out[i]! - 1)).prod then out.set i (out[i]! - 1) else out
/-- The number of levels, and the count on which all start. -/
def depth (n l : ℕ) : ℕ := max (Nat.clog 8 (n + 1)) (min l (Nat.clog 2 (n + 1)))
def base (n k : ℕ) : ℕ := sInf {b | 2 ≤ b ∧ n < b ^ k}
theorem least_eq (n l : ℕ) : least n l = (List.range (depth n l)).foldl (drop1 n) (List.replicate (depth n l) (base n (depth n l))) := rfl

theorem eight_pow (n l : ℕ) : n < 8 ^ depth n l :=
  (Nat.le_pow_clog (by norm_num) (n + 1)).trans (Nat.pow_le_pow_right (by norm_num) (le_max_left ..))
theorem base_mem (n l : ℕ) : 2 ≤ base n (depth n l) ∧ n < base n (depth n l) ^ depth n l :=
  Nat.sInf_mem (s := {b | 2 ≤ b ∧ n < b ^ depth n l}) ⟨8, by norm_num, eight_pow n l⟩
theorem base_le (n l : ℕ) : base n (depth n l) ≤ 8 := Nat.sInf_le (s := {b | 2 ≤ b ∧ n < b ^ depth n l}) ⟨by norm_num, eight_pow n l⟩
/-- A count from 2 on that lies under the base is too small. -/
theorem under_base {n k b : ℕ} (h2 : 2 ≤ b) (h : b < base n k) : b ^ k ≤ n := by
  by_contra e
  exact absurd (Nat.sInf_le (s := {b | 2 ≤ b ∧ n < b ^ k}) ⟨h2, by omega⟩) (by unfold base at h; omega)
theorem clog_eight_le (m : ℕ) : Nat.clog 8 m ≤ Nat.clog 2 m := Nat.clog_anti_left (by norm_num) (by norm_num)
theorem depth_le (n l : ℕ) : depth n l ≤ Nat.clog 2 (n + 1) := max_le (clog_eight_le _) (min_le_right ..)
theorem depth_le_of {n k : ℕ} (h : n < 2 ^ k) (l : ℕ) : depth n l ≤ k := (depth_le n l).trans (Nat.clog_le_of_le_pow h)
theorem depth_zero (n : ℕ) : depth n 0 = Nat.clog 8 (n + 1) := by simp [depth]
/-- With at least the fewest levels on offer, no more than those on offer are taken. -/
theorem depth_le_levels {n l : ℕ} (h : depth n 0 ≤ l) : depth n l ≤ l := max_le (depth_zero n ▸ h) (min_le_left ..)
theorem depth_pos {n : ℕ} (h : 0 < n) (l : ℕ) : 0 < depth n l := (Nat.clog_pos (by norm_num) (by omega)).trans_le (le_max_left ..)

/-- What the rule keeps. -/
def Counts (n k B : ℕ) (out : List ℕ) : Prop := out.length = k ∧ (∀ b ∈ out, 2 ≤ b ∧ b ≤ B) ∧ n < out.prod
theorem Counts.drop {n k B out} (h : Counts n k B out) (i : ℕ) : Counts n k B (drop1 n out i) := by
  unfold drop1
  split
  · rename_i e
    refine ⟨by simpa using h.1, fun b hb => ?_, e.2⟩
    rcases List.mem_or_eq_of_mem_set hb with m | rfl
    · exact h.2.1 b m
    · by_cases hi : i < out.length
      · have := h.2.1 out[i]! (by rw [getElem!_pos out i hi]; exact List.getElem_mem hi)
        omega
      · rw [getElem!_neg out i hi] at e; exact absurd e.1 (by decide)
  · exact h
theorem Counts.fold {n k B} (l : List ℕ) : ∀ {out}, Counts n k B out → Counts n k B (l.foldl (drop1 n) out) := by
  induction l with
  | nil => exact id
  | cons i l ih => exact fun h => ih (h.drop i)
theorem counts_start (n l : ℕ) : Counts n (depth n l) (base n (depth n l)) (List.replicate (depth n l) (base n (depth n l))) :=
  ⟨by simp, fun b hb => by rw [List.eq_of_mem_replicate hb]; exact ⟨(base_mem n l).1, le_rfl⟩, by simpa using (base_mem n l).2⟩
theorem least_counts (n l : ℕ) : Counts n (depth n l) (base n (depth n l)) (least n l) := (counts_start n l).fold _
theorem least_length (n l : ℕ) : (least n l).length = depth n l := (least_counts n l).1
theorem least_small (n l : ℕ) : ∀ b ∈ least n l, 2 ≤ b ∧ b ≤ 8 := fun b hb =>
  ⟨((least_counts n l).2.1 b hb).1, ((least_counts n l).2.1 b hb).2.trans (base_le n l)⟩
theorem least_facts (n l : ℕ) : (∀ b ∈ least n l, 2 ≤ b ∧ b ≤ 8) ∧ n < (least n l).prod ∧
    (least n l).length = max (Nat.clog 8 (n + 1)) (min l (Nat.clog 2 (n + 1))) := ⟨least_small n l, (least_counts n l).2.2, least_length n l⟩
/-- The powers that the code forms fit a word. -/
theorem base_pow_lt {n l b : ℕ} (h : n < 2 ^ 32) (hb : b ≤ base n (depth n l)) : b ^ depth n l < 2 ^ 64 := by
  have hk := depth_le_of h l
  refine (Nat.pow_le_pow_left hb _).trans_lt ?_
  by_cases e : base n (depth n l) ≤ 2
  · calc _ ≤ 2 ^ depth n l := Nat.pow_le_pow_left e _
      _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hk
      _ < 2 ^ 64 := by norm_num
  · have u := under_base (n := n) (k := depth n l) (b := base n (depth n l) - 1) (by omega) (by omega)
    calc _ ≤ (2 * (base n (depth n l) - 1)) ^ depth n l := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ depth n l * (base n (depth n l) - 1) ^ depth n l := mul_pow ..
      _ ≤ 2 ^ 32 * n := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) u
      _ < 2 ^ 64 := by omega
theorem Counts.prod_le {n k B out} (h : Counts n k B out) : out.prod ≤ B ^ k := h.1 ▸ List.prod_le_pow_card out B fun b hb => (h.2.1 b hb).2

end Refine.SeedEngine.Batch.Full
