import ExactSeeds.Proof.LinesBits
/-! # The fold, additions of many operands, and chains of adders -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Lines
open Finset hiding fold

theorem twoNames : TwoNames := by
  intro n m δ B T h hB hm
  unfold fold
  have hL := Nat.mod_lt T (Nat.two_pow_pos n)
  have hT := Nat.div_add_mod T (2 ^ n)
  generalize T / 2 ^ n = Q at *
  generalize T % 2 ^ n = L at *
  have hQ : δ * Q ≤ δ * B := Nat.mul_le_mul_left δ hB
  have e : T % m = (L + δ * Q) % m := by
    rw [← hT, h, show (m + δ) * Q + L = L + δ * Q + m * Q by ring, Nat.add_mul_mod_self_left]
  rw [e, mul_add, mul_one]
  rw [mul_add, mul_one] at hm ⊢
  by_cases c : L + δ * Q < m
  · left; rw [Nat.mod_eq_of_lt c]; omega
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
/-- The fold keeps the residue, up to `δ`. -/
theorem fold_cast {n m δ : ℕ} (h : 2 ^ n = m + δ) (T : ℕ) : (fold n δ T : ZMod m) = T + δ := by
  have hT := Nat.div_add_mod T (2 ^ n)
  have e : fold n δ T + m * (T / 2 ^ n) = T + δ := by
    unfold fold
    generalize T / 2 ^ n = Q at *
    generalize T % 2 ^ n = L at *
    rw [← hT, h]; ring
  have := congrArg (Nat.cast : ℕ → ZMod m) e
  simpa using this
theorem names_q {T : ℕ} (h : T / 2 ^ 23 ≤ 126) :
    fold 23 8191 T = T % q + 8191 ∨ (fold 23 8191 T = T % q + 2 ^ 23 ∧ T % q < 8191 * 127) :=
  twoNames 23 q 8191 126 T (by norm_num) h (by norm_num)
theorem names_p {T : ℕ} (h : T / 2 ^ 10 ≤ 19) :
    fold 10 3 T = T % 1021 + 3 ∨ (fold 10 3 T = T % 1021 + 2 ^ 10 ∧ T % 1021 < 60) :=
  twoNames 10 1021 3 19 T (by norm_num) h (by norm_num)

theorem summandQ_bit {T : ℕ} (h : T / 2 ^ 23 < 2 ^ 13) : summandQ (bit T) = bit (8191 * (T / 2 ^ 23 + 1)) := by
  have hc := num_compl 13 (bit (T / 2 ^ 23))
  rw [num_bit, Nat.mod_eq_of_lt h] at hc
  have hl := num_lt 13 fun i => 1 + bit (T / 2 ^ 23) i
  have e : 8191 * (T / 2 ^ 23 + 1) = (num 13 fun i => 1 + bit (T / 2 ^ 23) i) + 2 ^ 13 * (T / 2 ^ 23) := by omega
  funext i
  unfold summandQ
  split_ifs with hi
  · rw [← bit_mod_of_lt _ hi, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, bit_num, below, if_pos hi, bit_div]
  · obtain ⟨j, rfl⟩ : ∃ j, i = 13 + j := ⟨i - 13, by omega⟩
    rw [← bit_div _ 13, e, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hl, zero_add, bit_div,
      Nat.add_sub_cancel_left]
theorem foldQ_bit {T : ℕ} (h : T / 2 ^ 23 < 2 ^ 13) : foldQ (bit T) = bit (fold 23 8191 T) := by
  rw [foldQ, summandQ_bit h, ← bit_mod, add_bit]; rfl
theorem value_add (s t : Columns) : Columns.value (s + t) = s.value + t.value := by simp [Columns.value]
theorem value_range (n k : ℕ) (x : ℕ → Bit) :
    Columns.value ((range n).val.map fun i => (i + k, x i)) = 2 ^ k * num n x := by
  unfold Columns.value num
  rw [Multiset.map_map, mul_sum]
  exact sum_congr rfl fun i _ => by simp only [Function.comp, pow_add]; ring
theorem foldP_bit {T : ℕ} (h : T / 2 ^ 10 < 2 ^ 5) : (foldP (bit T)).value = fold 10 3 T := by
  have e : (fun i => bit T (10 + i)) = bit (T / 2 ^ 10) := funext fun i => (bit_div T 10 i).symm
  have h1 := value_range 10 0 (bit T)
  have h2 := value_range 5 0 fun i => bit T (10 + i)
  have h3 := value_range 5 1 fun i => bit T (10 + i)
  have h4 : Columns.value {(0, 1), (1, 1)} = 3 := by decide
  simp only [add_zero] at h1 h2
  rw [foldP, value_add, value_add, value_add, h1, h2, h3, h4, e, num_bit, num_bit, Nat.mod_eq_of_lt h, fold]
  omega
theorem foldBits : FoldBits := ⟨fun _ h => ⟨summandQ_bit h, foldQ_bit h⟩, fun _ h => foldP_bit h⟩

theorem rows : Rows := by
  intro n ι _ c v
  induction c with
  | col d =>
    refine ⟨num n (v d), (bit_num n _).symm, Nat.le_sub_one_of_lt (num_lt n _), ?_⟩
    simp [Chain.row, Chain.off]
  | add a b iha ihb =>
    obtain ⟨A, ha, ha', ha''⟩ := iha
    obtain ⟨B, hb, hb', hb''⟩ := ihb
    refine ⟨A + B, by rw [Chain.bits, ha, hb, add_bit]; rfl, Nat.add_le_add ha' hb', ?_⟩
    simp only [Chain.row, Chain.off, Pi.add_apply, add_mul, sum_add_distrib]
    push_cast; linear_combination ha'' + hb''
  | neg a ih =>
    obtain ⟨A, ha, ha', ha''⟩ := ih
    have hc := num_compl (a.most n).size (bit A)
    rw [num_bit, Nat.mod_eq_of_lt (ha'.trans_lt (Nat.lt_size_self _))] at hc
    refine ⟨num (a.most n).size fun i => 1 + bit A i, by rw [Chain.bits, ha, bit_num],
      Nat.le_sub_one_of_lt (num_lt _ _), ?_⟩
    simp only [Chain.row, Chain.off, Pi.neg_apply, neg_mul, sum_neg_distrib]
    zify at hc
    linear_combination hc - ha''
  | two a ih =>
    obtain ⟨A, ha, ha', ha''⟩ := ih
    refine ⟨2 * A, by rw [Chain.bits, ha]; exact funext fun i => (bit_two_mul A i).symm, Nat.mul_le_mul_left 2 ha', ?_⟩
    simp only [Chain.row, Chain.off, Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← mul_sum]
    push_cast; linear_combination 2 * ha''
end ExactSeeds.Proof
