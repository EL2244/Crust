import Graupel.Proof.Top.NumRanged
import Graupel.Statement.Liveness
/-! # Graupel: the arithmetic of decoding a sum of noisy shares -/
noncomputable section
namespace Graupel.Live.Sums
open Classical Finset Function Common
variable {E : Evaluator}

/-! ## Sums of noisy shares -/
/-- If the values x j add up to r + e modulo 1 and m r is the integer R, then the noisy shares add up to R modulo m,
apart from the noise, the roundings and m e. -/
theorem smudge_sum (S : Finset Party) (d : Noise) (m : ℕ) (x : Party → ZQ) (u : Party → NoiseBytes) {r e : ℝ} {R B : ℤ}
    (aim : EqModOne (∑ j ∈ S, x j) (r + e)) (whole : m * r = R) (small : |m * e| ≤ 1 / 4)
    (quiet : |∑ j ∈ S, added E d m (x j) (u j)| ≤ B - 1) :
    ∃ D : ℤ, |D| < B ∧ ∑ j ∈ S, (smudge E d m (x j) (u j) : ZMod m) = (R + D : ℤ) := by
  choose k hk using fun j => E.scaled_near d.bits m (x j)
  obtain ⟨z, hz⟩ := (EqModOne.sum S fun j _ => Proof.Up.aims_val (x j)).differ aim
  rw [← q6] at hz
  refine ⟨∑ j ∈ S, smudge E d m (x j) (u j) - R - m * (z + ∑ j ∈ S, k j), ?_, by push_cast; simp⟩
  have near (j : Party) : |(E.scaled d.bits m (x j) : ℝ) / 2 ^ d.bits - m * ((x j).val / Q + k j)| ≤ 1 / 512 := by
    have two : (1024 : ℝ) ≤ 2 ^ d.bits := by cases d <;> norm_num [Noise.bits]
    have pos : (0 : ℝ) < 2 ^ d.bits := by positivity
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
    linarith [hk j]
  have all := (abs_sum_le_sum_abs _ S).trans (sum_le_card_nsmul _ _ _ fun j _ => near j)
  have card : (#S : ℝ) ≤ 128 := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin _)
  rw [nsmul_eq_mul, sum_sub_distrib, ← mul_sum, sum_add_distrib, hz] at all
  simp only [added, sum_sub_distrib] at quiet
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  rw [abs_le] at all quiet small
  rw [abs_lt, ← whole]
  constructor <;> nlinarith [all.1, all.2, quiet.1, quiet.2, small.1, small.2]

/-! ## Rounding -/
/-- Adding h and dividing by a removes an error D with 0 ≤ D + h < a. -/
theorem rounds {m a n h : ℕ} [NeZero m] (hm : m = a * n) {M : ZMod m} {A D : ℤ} (e : M = (a * A + D : ℤ))
    (lo : 0 ≤ D + h) (hi : D + h < a) : (((M.val + h) / a : ℕ) : ℤ) ≡ A [ZMOD n] := by
  subst hm
  have val : (M.val : ℤ) = (a * A + D) % (a * n : ℕ) := by rw [e, ZMod.val_intCast]
  have split : (M.val + h : ℤ) = D + h + a * (A - n * ((a * A + D) / (a * n : ℕ))) := by
    rw [val, Int.emod_def]; push_cast; ring
  push_cast
  rw [split, Int.add_mul_ediv_left _ _ (lo.trans_lt hi).ne', Int.ediv_eq_zero_of_lt lo hi, zero_add]
  exact Int.modEq_iff_dvd.2 ⟨_, sub_sub_cancel ..⟩
theorem mod_of {X n A : ℕ} (h : (X : ℤ) ≡ A [ZMOD n]) (hA : A < n) : X % n = A :=
  Eq.trans (Int.natCast_modEq_iff.1 h) (Nat.mod_eq_of_lt hA)

/-! ## Unlock strings -/
theorem digits_sum (B N n : ℕ) : ∑ i ∈ range n, N / B ^ i % B * B ^ i = N % B ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]
/-- The number of signers below j. -/
abbrev rank (S : Finset Party) (j : Party) : ℕ := #{k ∈ S | k < j}
theorem rank_lt {S : Finset Party} {i j : Party} (hi : i ∈ S) (h : i < j) : rank S i < rank S j :=
  card_lt_card ⟨fun _ hk => mem_filter.2 ⟨(mem_filter.1 hk).1, (mem_filter.1 hk).2.trans h⟩,
    fun e => lt_irrefl _ (mem_filter.1 (e (mem_filter.2 ⟨hi, h⟩))).2⟩
theorem rank_lt_card {S : Finset Party} {j : Party} (hj : j ∈ S) : rank S j < #S :=
  card_lt_card ⟨filter_subset _ _, fun e => lt_irrefl _ (mem_filter.1 (e hj)).2⟩
/-- The string as a number. -/
def number (k : Key) : ℕ := ∑ b, (k b).val * 256 ^ b.val
/-- Each signer owns places of its own, so at place i of signer j the symbols add up to digit i of j's string. -/
theorem symbols_sum {S : Finset Party} {j : Party} (hj : j ∈ S) (uk : Party → Key) {π : LockPlace} {i : ℕ}
    (hi : i < (255 + symbolBits #S) / symbolBits #S) (e : π.val = rank S j * ((255 + symbolBits #S) / symbolBits #S) + i) :
    ∑ k ∈ S, encodeString S k (uk k) π =
      number (uk j) / 2 ^ (symbolBits #S * i) % 2 ^ symbolBits #S * 2 ^ (11 - symbolBits #S) := by
  have form (k : Party) : encodeString S k (uk k) π = if π.val / ((255 + symbolBits #S) / symbolBits #S) = rank S k then
      number (uk k) / 2 ^ (symbolBits #S * (π.val % ((255 + symbolBits #S) / symbolBits #S))) % 2 ^ symbolBits #S *
        2 ^ (11 - symbolBits #S) else 0 := rfl
  generalize (255 + symbolBits #S) / symbolBits #S = own at *
  have pos : 0 < own := by omega
  have div : π.val / own = rank S j := by rw [e, add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hi, zero_add]
  have mod : π.val % own = i := by rw [e, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [sum_eq_single_of_mem j hj fun k hk ne => ?_, form, if_pos div, mod]
  rw [form, div, if_neg]
  rcases lt_or_gt_of_ne ne with l | l
  exacts [(rank_lt hk l).ne', (rank_lt hj l).ne]
/-- If the sum at each place in use is the sum of the symbols plus a small error, decoding gives the string back. -/
theorem decode_encode {S : Finset Party} {j : Party} (hj : j ∈ S) (uk : Party → Key) {L : LockShare}
    (near : ∀ π : LockPlace, π.val < lockPlaces #S → ∃ D : ℤ, |D| < 2 ^ (10 - symbolBits #S) ∧
      L π = D + (∑ k ∈ S, encodeString S k (uk k) π : ℕ)) : decodeString S j L = uk j := by
  have card : #S ≤ 128 := (card_le_univ S).trans_eq (Fintype.card_fin _)
  have sums := @symbols_sum S j hj uk
  have places : lockPlaces #S = #S * ((255 + symbolBits #S) / symbolBits #S) ∧ lockPlaces #S ≤ 64 * 256 ∧
      256 ≤ symbolBits #S * ((255 + symbolBits #S) / symbolBits #S) ∧ symbolBits #S ≤ 4 := by
    simp only [lockPlaces, lockPlaces, symbolBits]; split_ifs <;> omega
  obtain ⟨all, most, wide, four⟩ := places
  have rank := rank_lt_card hj
  unfold decodeString
  generalize symbolBits #S = v at *
  extract_lets v' own symbol
  have digit (i : ℕ) (hi : i < own) : symbol i = number (uk j) / (2 ^ v) ^ i % 2 ^ v := by
    have inside : Sums.rank S j * own + i < lockPlaces #S := by
      rw [all]; change _ < #S * own; nlinarith
    have val : (Fin.ofNat (64 * 256) (Sums.rank S j * own + i)).val = Sums.rank S j * own + i :=
      Nat.mod_eq_of_lt (inside.trans_le most)
    obtain ⟨D, small, e⟩ := near (Fin.ofNat (64 * 256) (Sums.rank S j * own + i)) (val.trans_lt inside)
    have split : 2 ^ 11 = 2 ^ (11 - v) * 2 ^ v := by rw [← pow_add]; congr 1; omega
    have half : (2 : ℤ) ^ (11 - v) = 2 * 2 ^ (10 - v) := by rw [← pow_succ']; congr 1; omega
    rw [sums hi val, ← pow_mul] at *
    have := rounds (h := 2 ^ (10 - v)) (D := D) (A := (number (uk j) / 2 ^ (v * i) % 2 ^ v : ℕ)) split
      (e.trans (by generalize number (uk j) / 2 ^ (v * i) % 2 ^ v = y; push_cast; ring)) (by push_cast; linarith [abs_lt.1 small]) (by push_cast; linarith [abs_lt.1 small])
    refine Eq.trans ?_ (mod_of this (Nat.mod_lt _ (by positivity)))
    rw [← Nat.mod_mul_right_div_self, ← split]
  have whole : ∑ i ∈ range own, symbol i * 2 ^ (v' * i) = number (uk j) := by
    rw [sum_congr rfl fun i hi => by rw [digit i (mem_range.1 hi), pow_mul], digits_sum, ← pow_mul]
    refine Nat.mod_eq_of_lt (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right two_pos wide))
    exact ((finFunctionFinEquiv_apply (uk j)).symm.trans_lt (finFunctionFinEquiv (uk j)).2).trans_eq (by norm_num)
  funext b
  rw [whole]
  refine Fin.ext ?_
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (uk j)) b
  rw [Equiv.symm_apply_apply, finFunctionFinEquiv_apply] at this
  exact this.symm
end Graupel.Live.Sums
