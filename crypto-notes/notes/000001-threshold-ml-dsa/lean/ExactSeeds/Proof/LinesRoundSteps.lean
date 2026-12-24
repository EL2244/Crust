import ExactSeeds.Statement.Circuits
import ExactSeeds.Proof.LinesBits
/-! # What the four steps of the rounding compute -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common ExactSeeds.Lines

theorem agree_split (x : ℕ → Bit) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : agree x a c = agree x a b * agree x b c :=
  (prod_Ico_consecutive _ hab hbc).symm
theorem agree_shift (x : ℕ → Bit) (k n : ℕ) : agree x k (k + n) = agree (fun i => x (k + i)) 0 n := by
  unfold agree
  rw [prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left, Nat.sub_zero]
  exact prod_congr rfl fun i _ => by simp only [zero_add, add_assoc]
theorem agree_one (x : ℕ → Bit) (a : ℕ) : agree x a (a + 1) = 1 + x a + x (a + 1) := by simp [agree]
theorem eq_of_agree {x : ℕ → Bit} {a b : ℕ} (h : agree x a b = 1) {i : ℕ} (hi : a ≤ i) (hb : i ≤ b) : x i = x a := by
  rw [agree_eq_one] at h
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [← h i hi hb, ih (by omega)]
/-- The digits above those of `Q` take one carry. -/
theorem upper_digits : ∀ (j : Fin 8) (U : Fin 256) (ς σ : Bit), 3 ≤ j.val → U.val < 2 ^ (j.val + 1) →
    ς * ∏ i ∈ range (j.val + 1), bit U i = bit (U + ς.val) (j.val + 1) ∧
    agree (bit U) 1 j * ((1 + bit U j + bit U 0) * (1 + bit U 0 + ς) + σ * (1 + ς + bit U j + bit U 0 + bit U 0 * ς)) =
      (1 + σ + bit (U + ς.val) 0) * agree (bit (U + ς.val)) 0 j := by decide +kernel

theorem round_step_one (k T : ℕ) (h2 : 2 ≤ k) (h6 : k ≤ 6) (hQ : T / 2 ^ 23 < 2 ^ k) :
    let x := firstSteps k (bit T)
    let H := T % 2 ^ 23 / 2 ^ 13 + T / 2 ^ 23
    x.t0 = bit H 10 ∧ x.H0 = bit H 0 ∧ x.eq = agree (bit H) 1 9 ∧ x.σ = bit H (k - 1) := by
  intro x H
  set A := T % 2 ^ 23 / 2 ^ 13 with hA
  set Q := T / 2 ^ 23 with hQ'
  have hA10 : A < 2 ^ 10 := by omega
  have ea : ∀ i < 10, bit T (13 + i) = bit A i := fun i hi => by rw [hA, bit_div, bit_mod_of_lt _ (by omega)]
  have eq' : (fun i => bit T (23 + i)) = bit Q := funext fun i => (bit_div T 23 i).symm
  have eH : ∀ i < k, add (fun i => bit T (13 + i)) (fun i => bit T (23 + i)) 0 i = bit H i := fun i hi => by
    rw [eq', add_congr 0 (n := 10) (x' := bit A) (y' := bit Q) ea (fun _ _ => rfl) (by omega), add_bit]; rfl
  have eς : (carry (fun i => bit T (13 + i)) (fun i => bit T (23 + i)) 0 k).val = (A % 2 ^ k + Q) / 2 ^ k := by
    rw [val_carry, eq', num_congr (y := bit A) (fun i hi => ea i (by omega)), num_bit, num_bit, Nat.mod_eq_of_lt hQ]; rfl
  obtain ⟨j, hj⟩ : ∃ j, k + j = 9 := ⟨9 - k, by omega⟩
  have hU : A / 2 ^ k < 2 ^ (j + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← pow_add, show j + 1 + k = 10 by omega]; exact hA10
  have hU' : A / 2 ^ k < 256 := hU.trans_le (Nat.pow_le_pow_right two_pos (show j + 1 ≤ 8 by omega))
  have eu : ∀ i ≤ j, bit T (13 + k + i) = bit (A / 2 ^ k) i := fun i hi => by
    rw [add_assoc, ea _ (by omega), bit_div A k i]
  generalize hς : carry (fun i => bit T (13 + i)) (fun i => bit T (23 + i)) 0 k = ς at eς
  have eT : ∀ i, bit H (k + i) = bit (A / 2 ^ k + ς.val) i := fun i => by
    rw [← bit_div, eς]
    congr 1
    conv_lhs => rw [show H = A % 2 ^ k + Q + 2 ^ k * (A / 2 ^ k) by have := Nat.mod_add_div A (2 ^ k); omega]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), add_comm]
  obtain ⟨u1, u2⟩ := upper_digits ⟨j, by omega⟩ ⟨A / 2 ^ k, hU'⟩ ς (bit H (k - 1)) (show 3 ≤ j by omega) hU
  simp only at u1 u2
  have hj' : 9 - k = j := by omega
  refine ⟨?_, eH 0 (by omega), ?_, eH _ (by omega)⟩
  · simp only [x, firstSteps, hς, hj']
    rw [prod_congr rfl fun i hi => eu i (by have := mem_range.1 hi; omega), u1, ← eT]
    congr 1; omega
  · simp only [x, firstSteps, hς, hj']
    rw [agree_congr (y := bit (A / 2 ^ k)) (fun i _ hi => eu i hi), agree_congr (y := bit H) (fun i _ hi => eH i (by omega)),
      eH _ (by omega), eu j le_rfl, eu 0 (by omega), mul_right_comm, u2,
      agree_split (bit H) (show 1 ≤ k - 1 by omega) (show k - 1 ≤ 9 by omega),
      agree_split (bit H) (show k - 1 ≤ k - 1 + 1 by omega) (show k - 1 + 1 ≤ 9 by omega), agree_one,
      show k - 1 + 1 = k by omega, ← hj, agree_shift, funext eT, ← eT 0, add_zero]
    ring

theorem round_step_two (k T : ℕ) (h6 : k ≤ 6) (hQ : T / 2 ^ 23 < 2 ^ k) :
    let x := firstSteps k (bit T)
    (num 13 x.l : ℤ) - 2 ^ 13 * x.β.val = (T % 2 ^ 13 : ℕ) - (T / 2 ^ 23 : ℕ) - x.t0.val := by
  intro x
  have hQ' : T / 2 ^ 23 < 2 ^ 13 := hQ.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hc := num_compl 13 (bit (T / 2 ^ 23))
  rw [num_bit, Nat.mod_eq_of_lt hQ'] at hc
  have e : (fun i => if i < k then 1 + bit T (23 + i) else 1) = fun i => 1 + bit (T / 2 ^ 23) i := funext fun i => by
    split_ifs with h
    · rw [bit_div]
    · rw [bit_of_lt' hQ (by omega), add_zero]
  have hr := num_ripple 13 (bit T) (fun i => 1 + bit (T / 2 ^ 23) i) (1 + x.t0)
  have hl : x.l = add (bit T) (fun i => 1 + bit (T / 2 ^ 23) i) (1 + x.t0) := by rw [← e]; rfl
  have hb : x.β = 1 + carry (bit T) (fun i => 1 + bit (T / 2 ^ 23) i) (1 + x.t0) 13 := by rw [← e]; rfl
  rw [hl, hb, val_one_add]
  rw [num_bit, val_one_add] at hr
  have h1 := val_le_one x.t0
  have h2 := val_le_one (carry (bit T) (fun i => 1 + bit (T / 2 ^ 23) i) (1 + x.t0) 13)
  omega

theorem round_step_four (x : Mid) (z : Bit) : (num 4 (x.w1 z) : ℤ) - 16 * (x.borrow z 4).val = num 4 x.l - z.val := by
  simp only [num_succ, num_zero, Mid.w1, Mid.borrow]
  generalize x.l 0 = a; generalize x.l 1 = b; generalize x.l 2 = c; generalize x.l 3 = d
  revert a b c d z; decide

theorem side_common {k T : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) (hQ : T / 2 ^ 23 < 2 ^ k) (h : (firstSteps k (bit T)).eq = 1) :
    (firstSteps k (bit T)).σ = bit (T % 2 ^ 23 / 2 ^ 13 + T / 2 ^ 23) 9 := by
  obtain ⟨-, -, he, hσ⟩ := round_step_one k T h2 h6 hQ
  rw [he] at h
  rw [hσ, eq_of_agree h (show 1 ≤ k - 1 by omega) (by omega), eq_of_agree h (show 1 ≤ 9 by omega) le_rfl]
theorem roundingSteps : RoundingSteps := by
  refine ⟨fun k T h2 h6 hQ => ?_, round_step_four⟩
  obtain ⟨a, b, c, -⟩ := round_step_one k T h2 h6 hQ
  exact ⟨a, b, c, side_common h2 h6 hQ, round_step_two k T h6 hQ⟩
end ExactSeeds.Proof
