import ExactSeeds.Proof.LinesFold
import ExactSeeds.Statement.Circuits
/-! # The nonce from an open top -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Lines
open Finset hiding fold

/-- The three linear forms give the top digits of a sum whose lower part carries at most once into digit 20. -/
theorem topDigits_eq (X M c : ℕ) (hc : c ≤ 1) (h : M / 2 ^ 20 = X / 2 ^ 20 + c) :
    topDigits (bit X) (bit M 20) = M / 2 ^ 20 % 8 := by
  have key : ∀ r < 8, ∀ c ≤ 1, (bit (r + c) 0).val + 2 * (bit r 1 + bit r 0 * (1 + bit (r + c) 0)).val +
      4 * (bit r 2 + bit r 1 * (1 + (bit r 1 + bit r 0 * (1 + bit (r + c) 0)))).val = (r + c) % 8 := by decide
  have e0 : bit X 20 = bit (X / 2 ^ 20 % 8) 0 := by rw [bit_eq_iff]; omega
  have e1 : bit X 21 = bit (X / 2 ^ 20 % 8) 1 := by rw [bit_eq_iff]; omega
  have e2 : bit X 22 = bit (X / 2 ^ 20 % 8) 2 := by rw [bit_eq_iff]; omega
  have e3 : bit M 20 = bit (X / 2 ^ 20 % 8 + c) 0 := by rw [bit_eq_iff]; omega
  simp only [topDigits, e0, e1, e2, e3]
  rw [key _ (Nat.mod_lt _ (by norm_num)) c hc]
  omega
theorem topDigits_congr {r r' : ℕ → Bit} (d : Bit) (h : ∀ i < 23, r i = r' i) : topDigits r d = topDigits r' d := by
  simp only [topDigits, h 20 (by norm_num), h 21 (by norm_num), h 22 (by norm_num)]
theorem kindY_near (y : ℤ) : kindY y ≠ .far ↔ -511 ≤ distY y ∧ distY y ≤ 512 := by
  unfold kindY
  split_ifs <;> simp <;> omega
theorem spot_noncePay (M : ℕ) : spot (noncePay (bit M)) = 512 * (1 - (M / 2 ^ 19 % 2 : ℕ)) + (M % 2 ^ 9 : ℕ) := by
  have e : num 9 (noncePay (bit M)) = M % 2 ^ 9 := by
    rw [← num_bit]; exact num_congr fun i hi => if_pos hi
  have e9 : noncePay (bit M) 9 = 0 := by simp [noncePay]
  have e10 : noncePay (bit M) 10 = bit M 19 := by simp [noncePay]
  rw [spot, e, e9, e10, val_bit]; simp
/-- A sum `M` with the top of `s + k`, which equals `s + k < 2^23` if this top is not zero. -/
theorem nonceFits_of (k M : ℕ) (s : Fq) (h1 : M / 2 ^ 20 % 8 = (s.val + k) / 2 ^ 20 % 8)
    (h2 : M / 2 ^ 20 % 8 ≠ 0 → M = s.val + k ∧ M < 2 ^ 23) : NonceFits k s (M / 2 ^ 20 % 8) (bit M) := by
  refine ⟨h1, fun h0 => ?_⟩
  obtain ⟨e, lt⟩ := h2 h0
  have hy : nonceOf k s = (M % 2 ^ 20 : ℕ) - 524287 := by rw [nonceOf, e]
  have hs : num 20 (bit M) + 2 ^ 20 * (M / 2 ^ 20 % 8) = s.val + k := by rw [num_bit]; omega
  have ha := agree_bit M 9 10
  intro y
  have hy' : y = (M % 2 ^ 20 : ℕ) - 524287 := hy
  clear_value y
  refine ⟨hs, by rw [num_bit]; omega, ?_, by omega, by omega, ?_, ?_⟩
  · have := congrArg (Nat.cast : ℕ → Fq) hs
    rw [num_bit] at this
    rw [hy']
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat] at this
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    linear_combination -this
  · rw [ha, kindY_near, distY]
    split_ifs <;> omega
  · rw [kindY_near, spot_noncePay, distY]
    split_ifs <;> omega

theorem openTop : OpenTop := by
  intro T hT t h
  have hQ : T / 2 ^ 23 < 2 ^ 13 := by omega
  have hd : t 20 + carry (below 23 t) (summandQ t) 0 20 = bit (fold 23 8191 T) 20 := by
    rw [← foldQ_bit hQ, foldQ, Lines.add]
    have : summandQ (bit T) 20 = 0 := by rw [summandQ, if_neg (by norm_num), bit_eq_zero]; omega
    rw [this]; simp [below, t]
  have hh : h = fold 23 8191 T / 2 ^ 20 % 8 := by
    show topDigits (bit T) _ = _
    rw [hd, topDigits_congr (r' := bit (T % 2 ^ 23)) _ fun i hi => (bit_mod_of_lt T hi).symm]
    refine topDigits_eq _ _ ((T % 2 ^ 20 + 8191 * (T / 2 ^ 23 + 1)) / 2 ^ 20) (by omega) ?_
    unfold fold; omega
  have hs : (T : Fq).val = T % q := ZMod.val_natCast _ _
  have hq : T % q < 8380417 := Nat.mod_lt _ (by norm_num)
  have hn := names_q hT
  refine ⟨hh, by omega, ?_⟩
  rw [hh, show foldQ t = bit (fold 23 8191 T) from foldQ_bit hQ]
  refine nonceFits_of _ _ _ ?_ ?_ <;> rw [hs] <;> omega

theorem oneRipple : OneRipple := by
  intro f c₀ R V x hc hR hsum hb M
  have hx : ∑ j, (x j).val ≤ f := by
    simpa using sum_le_card_nsmul univ (fun j => (x j).val) 1 fun j _ => val_le_one _
  have hlow : ∑ d, V d % 2 ^ c₀ ≤ (f + 1) * 2 ^ c₀ := by
    simpa using sum_le_card_nsmul univ (fun d => V d % 2 ^ c₀) _ fun d _ => (Nat.mod_lt _ (Nat.two_pow_pos c₀)).le
  have hcar : ∑ j, (2 ^ 13 * (x j).val + (1 + x j).val) = 8191 * ∑ j, (x j).val + f := by
    have : ∀ a : Bit, 2 ^ 13 * a.val + (1 + a).val = 8191 * a.val + 1 := by decide
    simp only [this, sum_add_distrib, ← mul_sum]; simp
  have hpow : 2 ^ c₀ * 2 ^ (23 - c₀) = 2 ^ 23 := by rw [← pow_add]; congr 1; omega
  have hT : ∑ d, V d = ∑ d, V d % 2 ^ c₀ + (2 ^ c₀ * R + 2 ^ 23 * ∑ j, (x j).val) := by
    rw [← hpow, mul_assoc, ← mul_add, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ => (Nat.mod_add_div _ _).symm
  have hZ : 2 ^ c₀ * R < 2 ^ 23 := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left hR (Nat.two_pow_pos _)
  have hM : M = ∑ d, V d % 2 ^ c₀ + 2 ^ c₀ * R + (8191 * ∑ j, (x j).val + f) + 2 ^ 13 := by rw [← hcar]
  have hp : f + 1 ≤ (f + 1) * 2 ^ c₀ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  clear_value M
  generalize ∑ j, (x j).val = Q at *
  generalize ∑ d, V d % 2 ^ c₀ = low at *
  generalize ∑ d, V d = T at *
  generalize 2 ^ c₀ * R = Z at *
  generalize (f + 1) * 2 ^ c₀ = B at *
  have hs : (T : Fq).val = T % 8380417 := ZMod.val_natCast _ _
  refine ⟨by show M + 8380417 * Q = _; omega, ?_⟩
  rw [topDigits_eq Z M ((Z % 2 ^ 20 + low + (8191 * Q + f) + 2 ^ 13) / 2 ^ 20) (by omega) (by omega)]
  have hn : T % 8380417 = low + Z + 8191 * Q ∨ T % 8380417 + 8380417 = low + Z + 8191 * Q := by omega
  refine nonceFits_of _ _ _ ?_ ?_ <;> rw [hs] <;> omega
end ExactSeeds.Proof
