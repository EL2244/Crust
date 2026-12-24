import Refine.RimeEarned.Proof.Groups.Masks
/-! # The size of a sum -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable {ρ : Row}
open Rime.Lemmas.Sampler (bound)
/-- The largest size of a value in a copy of a set of z parties. -/
def widest (ρ : Row) (z : ℕ) : ℤ := max (bound (steps ρ z).1 1) (bound (steps ρ z).2 1)
theorem term_le : ∀ ρ ∈ rows, ρ.kind = .groups → (∀ n ∈ [ρ.T, ρ.N], ∀ z ∈ [1, 2, 3], ∀ j ∈ [1, 2, 3], |W ρ n z j| * widest ρ z ≤ 2 ^ 46) ∧
    (∀ z ∈ List.range' 4 (m ρ - 3), 9 * (|W ρ ρ.T z 1| * widest ρ z) ≤ 2 ^ 48) ∧ ∀ z ∈ List.range' 1 (m ρ), 0 ≤ widest ρ z := by decide +kernel
theorem sample_le {v : ℕ × ℕ} (h : Gauss.Fits (v.1, 1) (v.2, 1) ρ.l ρ.k) (f) (p : ℕ) :
    |(sample ρ v f).getD 0 p| ≤ max 0 (max (bound v.1 1) (bound v.2 1)) := by
  unfold sample
  dsimp only
  split_ifs
  · simp
  · rw [Option.getD_some]
    split_ifs
    · exact (Gauss.lane_le h.1 ..).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (Gauss.lane_le h.2.1 ..).trans ((le_max_right ..).trans (le_max_right ..))
theorem copy_le {k : Seeds} (h3 : Three k.ρ) {Z : ℕ} (hz : 1 ≤ size Z ∧ size Z ≤ m k.ρ) (H p : ℕ) :
    |(k.copy Z H).getD 0 p| ≤ widest k.ρ (size Z) := by
  have mem : size Z ∈ List.range' 1 (m k.ρ) := List.mem_range'_1.2 (by omega)
  exact (sample_le (h3.fits.1 _ mem) _ p).trans (max_le ((term_le _ h3.mem h3.kind).2.2 _ mem) le_rfl)
theorem list_le {l : List ℕ} {f : ℕ → ℤ} {b : ℤ} (h : ∀ x ∈ l, |f x| ≤ b) : |(l.map f).sum| ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := abs_add_le (f a) (l.map f).sum
    push_cast; linarith
/-- The sets that hold i and have their other members in Y, by their size. -/
theorem card_le {i Y n : ℕ} (hi : i < 32) (hY : Y < 2 ^ 32) (F : Finset ℕ)
    (h : ∀ Z ∈ F, Z.testBit i = true ∧ size Z ≤ n + 1 ∧ ∀ u, u ≠ i → Z.testBit u = true → Y.testBit u = true) :
    #F ≤ ∑ c ∈ range (n + 1), (size Y).choose c := by
  have : F ⊆ (range (n + 1)).biUnion fun c => ((ordered Y c).map (2 ^ i ||| ·)).toFinset := fun Z hZ => by
    obtain ⟨a, b, c⟩ := h Z hZ
    have e : 2 ^ i ||| (Z ^^^ 2 ^ i) = Z := bits_ext fun u => by
      simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases d : i = u
      · subst d; simp [a]
      · simp [d]
    have z : 2 ^ i &&& (Z ^^^ 2 ^ i) = 0 := bits_ext fun u => by
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases d : i = u
      · subst d; simp [a]
      · simp [d]
    have s := size_or z
    rw [e, size_pow hi] at s
    refine mem_biUnion.2 ⟨size (Z ^^^ 2 ^ i), mem_range.2 (by omega), List.mem_toFinset.2 (List.mem_map.2
      ⟨_, (mem_ordered hY).2 ⟨sub_iff.2 fun u d => ?_, rfl⟩, e⟩)⟩
    rw [Nat.testBit_xor, Nat.testBit_two_pow] at d
    by_cases q : i = u
    · subst q; simp [a] at d
    · exact c u (Ne.symm q) (by simpa [q] using d)
  refine (card_le_card this).trans (card_biUnion_le.trans (sum_le_sum fun c _ => (List.toFinset_card_le _).trans ?_))
  rw [List.length_map, ordered_length]
theorem total_le {k : Seeds} (h3 : Three k.ρ) (hi : k.i < k.ρ.N) {S : ℕ}
    (hS : S < 2 ^ k.ρ.N ∧ S.testBit k.i = true ∧ (size S = k.ρ.T ∨ size S = k.ρ.N)) {y} (h : y ∈ k.total S) (p : ℕ) :
    |y p| ≤ 3 * 2 ^ 55 - 2 ^ 40 := by
  have nums := h3.nums
  obtain ⟨t1, t2, -⟩ := term_le _ h3.mem h3.kind
  unfold Seeds.total at h
  split_ifs at h <;> cases h
  dsimp only
  have i32 : k.i < 32 := by omega
  have inside {Z : ℕ} (c : k.Counts S Z) : 1 ≤ size (Z &&& S) ∧ size (Z &&& S) ≤ size Z ∧ 1 ≤ size Z :=
    ⟨size_pos i32 (by simp [c.1, hS.2.1]), size_mono (by rw [Nat.and_comm Z S, Nat.and_assoc, Nat.and_self]), size_pos i32 c.1⟩
  have each {Z : ℕ} (c : k.Counts S Z) : |((k.mine Z).map fun H => W k.ρ (size S) (size Z) (size (Z &&& S)) * (k.copy Z H).getD 0 p).sum| ≤
      (k.mine Z).length * (|W k.ρ (size S) (size Z) (size (Z &&& S))| * widest k.ρ (size Z)) :=
    list_le fun H _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (copy_le h3 ⟨(inside c).2.2, c.2.1⟩ H p) (abs_nonneg _)
  have idle : size S + size (all k.ρ.N ^^^ S) = k.ρ.N := by
    rw [← size_or (bits_ext fun u => ?_), show S ||| (all k.ρ.N ^^^ S) = all k.ρ.N from bits_ext fun u => ?_, size,
      members_all (by omega), List.length_range]
    · have := bit_lt (u := u) hS.1
      simp only [Nat.testBit_or, Nat.testBit_xor, testBit_all]
      revert this; cases S.testBit u <;> simp
    · simp only [Nat.testBit_and, Nat.testBit_xor, testBit_all]
      have := bit_lt (u := u) hS.1
      revert this; cases S.testBit u <;> simp
  have out {Z : ℕ} (lt : Z < 2 ^ k.ρ.N) (c : k.Counts S Z) (big : 3 < size Z) (u : ℕ) (ne : u ≠ k.i) (b : Z.testBit u = true) :
      (all k.ρ.N ^^^ S).testBit u = true := by
    have u1 := bit_lt lt b
    rw [Nat.testBit_xor, testBit_all]
    by_contra q
    have su : S.testBit u = true := by simpa [u1] using q
    have one := c.2.2 (by omega)
    have := size_mono (A := 2 ^ k.i ||| 2 ^ u) (B := Z &&& S) (sub_iff.2 fun v d => by
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at d
      rcases d with rfl | rfl <;> simp [*, c.1, hS.2.1])
    rw [size_or (bits_ext fun v => by simp [Nat.testBit_two_pow]; omega), size_pow i32, size_pow (by omega)] at this
    omega
  rw [← sum_filter_add_sum_filter_not _ fun Z => size Z ≤ 3]
  have lt32 {Y : ℕ} (q : ∀ u, Y.testBit u = true → u < k.ρ.N) : Y < 2 ^ 32 := lt_of_bits fun u b => by have := q u b; omega
  have c1 : #(filter (fun Z => size Z ≤ 3) (filter (k.Counts S) (range (2 ^ k.ρ.N)))) ≤ 326 := by
    refine (card_le (n := 2) (Y := all k.ρ.N) i32 (lt32 fun u b => by simpa [testBit_all] using b) _ fun Z hZ => ?_).trans ?_
    · simp only [mem_filter, mem_range] at hZ
      exact ⟨hZ.1.2.1, hZ.2, fun u _ b => by simpa [testBit_all] using bit_lt hZ.1.1 b⟩
    · rw [size, members_all (by omega), List.length_range]
      rcases nums.1 with e | e <;> rw [e.2.1] <;> decide
  have c2 : #(filter (fun Z => ¬ size Z ≤ 3) (filter (k.Counts S) (range (2 ^ k.ρ.N)))) ≤ 256 := by
    refine (card_le (n := 8) (Y := all k.ρ.N ^^^ S) i32 (lt32 fun u b => ?_) _ fun Z hZ => ?_).trans ?_
    · have := bit_lt (u := u) hS.1
      rw [Nat.testBit_xor, testBit_all] at b
      revert this b; cases S.testBit u <;> simp
    · simp only [mem_filter, mem_range] at hZ
      exact ⟨hZ.1.2.1, by have := hZ.1.2.2.1; omega, out hZ.1.1 hZ.1.2 (by omega)⟩
    · have : ∀ n ≤ 8, ∑ c ∈ range (8 + 1), n.choose c ≤ 256 := by decide
      exact this _ (by omega)
  have b1 := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul (filter (fun Z => size Z ≤ 3) (filter (k.Counts S) (range (2 ^ k.ρ.N))))
    (fun Z => |((k.mine Z).map fun H => W k.ρ (size S) (size Z) (size (Z &&& S)) * (k.copy Z H).getD 0 p).sum|) (2 ^ 46) fun Z hZ => by
      simp only [mem_filter, mem_range] at hZ
      have := inside hZ.1.2
      have len : (k.mine Z).length ≤ 1 := (List.length_filter_le ..).trans (by rw [windows_small (by omega)]; rfl)
      have t := t1 (size S) (by simpa using hS.2.2) (size Z) (by simp; omega) (size (Z &&& S)) (by simp; omega)
      refine (each hZ.1.2).trans ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 len with e | e <;> rw [e] <;> simp
      exact t)
  have b2 := (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul (filter (fun Z => ¬ size Z ≤ 3) (filter (k.Counts S) (range (2 ^ k.ρ.N))))
    (fun Z => |((k.mine Z).map fun H => W k.ρ (size S) (size Z) (size (Z &&& S)) * (k.copy Z H).getD 0 p).sum|) (2 ^ 48) fun Z hZ => by
      simp only [mem_filter, mem_range] at hZ
      have top := hZ.1.2.2.1
      have len : (k.mine Z).length ≤ 9 := (List.length_filter_le ..).trans (windows_length.trans (by omega))
      have t := t2 (size Z) (List.mem_range'_1.2 (by omega))
      have st : size S = k.ρ.T := hS.2.2.resolve_right fun e => by
        have := size_le_of (Z := Z) (l := k.i :: members (all k.ρ.N ^^^ S)) fun u hu b => by
          by_cases q : u = k.i
          · simp [q]
          · exact List.mem_cons_of_mem _ (mem_members.2 ⟨hu, out hZ.1.1 hZ.1.2 (by omega) u q b⟩)
        rw [List.length_cons, ← size] at this
        omega
      refine (each hZ.1.2).trans (le_trans ?_ t)
      rw [hZ.1.2.2.2 (by omega), st]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast len)
        (mul_nonneg (abs_nonneg _) ((term_le _ h3.mem h3.kind).2.2 _ (List.mem_range'_1.2 (by omega)))))
  rw [nsmul_eq_mul] at b1 b2
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
  have c1 : ((#(filter (fun Z => size Z ≤ 3) (filter (k.Counts S) (range (2 ^ k.ρ.N)))) : ℕ) : ℤ) ≤ 326 := by exact_mod_cast c1
  have c2 : ((#(filter (fun Z => ¬ size Z ≤ 3) (filter (k.Counts S) (range (2 ^ k.ρ.N)))) : ℕ) : ℤ) ≤ 256 := by exact_mod_cast c2
  linarith
end Refine.RimeEarned.Groups
