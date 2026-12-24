import Glaze.Proof.Counted

/-! # Glaze: the figures at a row, and a control

The terms of the row 14 of 20 at the caps on the counts lie on the rows and in the range of the chain. With
`Q_a (Z - 1) = 1` in place of `0.231`, and nothing else changed, the loss passes 0.465 bit. With no advantage, the
premises on the whole bound are met at `Q_h = 2⁶⁴`, and the bound passes `2⁻¹²` at `Q_h = 2¹⁸⁰`. -/
noncomputable section
namespace Glaze.Witness
open Real Glaze Glaze.Terms Glaze.Proof

/-- The modulus of the scores is prime, by Lucas's test with the base 7. -/
theorem scorePrime : Nat.Prime (240 * 8380417 * 2 ^ 13 + 1) := by
  show Nat.Prime 16476570255361
  refine lucas_primality 16476570255361 7 (by reduce_mod_char) fun r hr hd => ?_
  have e : 16476570255361 - 1 = 2 ^ 17 * 3 * 5 * 8380417 := by norm_num
  have hd' := e ▸ hd
  have : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 8380417 := by
    rcases (Nat.Prime.dvd_mul hr).1 hd' with h | h
    · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
        · exact .inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h))
        · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h))
      · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h)))
    · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h)))
  rcases this with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- The row 14 of 20 at the caps, with `Q_a (Z - 1) = z` and lattice advantages of `2⁻¹⁹²`. -/
def rowTerms (z : ℝ) : Terms where
  T := 14
  m := 7
  Qh := 2 ^ 180
  Qa := 2 ^ 72
  Qs := 2 ^ 64
  Qrun := 2 ^ 64
  P := 240 * 8380417 * 2 ^ 13 + 1
  R := 1.02
  Z := 1 + z / 2 ^ 72
  ε := bits 40.5
  gridLoss := bits 49.4
  α := 5975
  prf := bits 192
  mlwe₆ := bits 192
  rlwe := bits 192
  mlwe₃₈ := bits 192
  grid := bits 192
  st := bits 192

theorem rowTerms_excess (z : ℝ) : ((rowTerms z).Qa : ℝ) * ((rowTerms z).Z - 1) = z := by
  simp only [rowTerms]; push_cast; ring

/-- The row 14 of 20 at the caps meets `OnRows` and `InRange` together. -/
theorem rowMet : (rowTerms 0.231).OnRows ∧ (rowTerms 0.231).InRange := by
  have z : (1 : ℝ) ≤ (rowTerms 0.231).Z := by simp only [rowTerms]; norm_num
  have p := fun x => (bits_pos x).le
  refine ⟨⟨by decide, by decide, le_rfl, le_rfl, le_rfl, le_rfl, rfl, rfl, z, ?_, p _, le_rfl, bits_anti (by norm_num)⟩,
    by decide, by decide, scorePrime, z, p _, le_rfl, p _, ?_, ?_, p _, p _⟩
  · rw [rowTerms_excess]; norm_num
  · simp only [rowTerms]; norm_num
  · simp only [rowTerms]; norm_num

/-- Control: with `Q_a (Z - 1) = 1` the factors and the power cost more than 0.465 bit at the advantage `2⁻¹⁹²`. -/
theorem lossNeedsSmallLack : ((rowTerms 1).Qa : ℝ) * ((rowTerms 1).Z - 1) = 1 ∧
    (2 : ℝ) ^ (0.465 : ℝ) * bits 192 < (rowTerms 1).factor * bits 192 ^ (1 - 1 / (rowTerms 1).α) := by
  refine ⟨rowTerms_excess 1, ?_⟩
  have x0 := bits_pos 192
  have x1 : bits 192 ≤ 1 := (bits_anti (x := 0) (by norm_num)).trans_eq (by simp [bits])
  have z : 2 ≤ (rowTerms 1).Z ^ (rowTerms 1).Qa := by
    have h := one_add_mul_le_pow (a := (rowTerms 1).Z - 1) (by simp only [rowTerms]; norm_num) (rowTerms 1).Qa
    rw [rowTerms_excess, add_sub_cancel] at h
    linarith
  have s : 1 ≤ es ^ ((2 * (rowTerms 1).T + 2) * (rowTerms 1).Qa) := one_le_pow₀ one_le_es
  have r : 1 ≤ exp ((rowTerms 1).rippleLoss + (rowTerms 1).gridLoss) := by
    refine one_le_exp (add_nonneg ?_ (bits_pos _).le)
    have : (0 : ℝ) ≤ (rowTerms 1).α := by simp only [rowTerms]; norm_num
    unfold rippleLoss releasePrice; positivity
  have f : 2 ≤ (rowTerms 1).factor := by
    exact le_trans (le_trans z (le_mul_of_one_le_right (zero_le_two.trans z) s))
      (le_mul_of_one_le_right (mul_nonneg (zero_le_two.trans z) (zero_le_one.trans s)) r)
  have w : bits 192 ≤ bits 192 ^ (1 - 1 / (rowTerms 1).α) := by
    conv_lhs => rw [← rpow_one (bits 192)]
    refine rpow_le_rpow_of_exponent_ge x0 x1 ?_
    simp only [rowTerms]; norm_num
  have t : (2 : ℝ) ^ (0.465 : ℝ) < 2 := by
    conv_rhs => rw [← rpow_one 2]
    exact rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  exact (mul_lt_mul_of_pos_right t x0).trans_le (mul_le_mul f w x0.le (zero_le_two.trans f))

/-- The row 14 of 20 with `q` queries and no advantage. -/
def idleTerms (q : ℕ) : Terms :=
  { rowTerms 0.231 with Qh := q, prf := 0, mlwe₆ := 0, rlwe := 0, mlwe₃₈ := 0, grid := 0, st := 0 }

theorem idle_rows {q : ℕ} (hq : q ≤ 2 ^ 180) : (idleTerms q).OnRows := by
  obtain ⟨h1, h2, h3, h4, h5, -, h⟩ := rowMet.1
  exact ⟨h1, h2, h3, h4, h5, hq, h⟩

/-- With no advantage and the other counts at their caps, the row 14 of 20 meets the premises of `noAdvantageCounted` up to `2¹²⁰`
queries. Control: at the cap of `2¹⁸⁰` queries it still lies on the rows, and its bound passes `2⁻¹²`. -/
theorem queriesMatter : (∀ q ≤ 2 ^ 120, (idleTerms q).OnRows ∧ (idleTerms q).bound (idleTerms q).core ≤ bits 65.5) ∧
    (idleTerms (2 ^ 180)).OnRows ∧ bits 12 < (idleTerms (2 ^ 180)).bound (idleTerms (2 ^ 180)).core := by
  have R0 : ∀ q, (idleTerms q).R = 1.02 := fun _ => rfl
  refine ⟨fun q hq => ?_, idle_rows le_rfl, ?_⟩
  · have rows := idle_rows (hq.trans (Nat.pow_le_pow_right two_pos (by norm_num : 120 ≤ 180)))
    exact ⟨rows, noAdvantageCounted _ rows le_rfl (by rw [R0]; norm_num) (by rw [R0]; norm_num) rfl rfl rfl rfl rfl rfl hq⟩
  set t := idleTerms (2 ^ 180) with ht
  have p := fun x => (bits_pos x).le
  have c0 := (core_idle (idle_rows (q := 2 ^ 180) le_rfl) rfl rfl).1
  have η1 : 1 ≤ t.η := one_le_exp (mul_nonneg (Nat.cast_nonneg _) (p _))
  have Q : (t.Qh : ℝ) = 2 ^ 180 := by simp only [ht, idleTerms]; norm_num
  have salt : bits 12 ≤ t.εP := by
    have a : bits 192 ≤ bits 191.9 := bits_anti (by norm_num)
    have b : 0 ≤ 2 * (t.Qh : ℝ) ^ 2 * bits 384 := mul_nonneg (by positivity) (p _)
    rw [bits_lit] at a
    unfold εP
    rw [bits_lit 12]
    rw [Q] at b ⊢
    linarith
  have pre : bits 12 ≤ t.pre := by
    have a : 0 ≤ εA + t.ε₁ := add_nonneg (p _) (mul_nonneg (by positivity) (p _))
    have b : 0 ≤ (t.Qrun : ℝ) * (2 / (t.P : ℝ) ^ 3 + bits 169) := by have := p 169; positivity
    have c : 0 ≤ (t.Qa : ℝ) * (1 / (t.P : ℝ) ^ 4 + t.T * bits 169.9) := by have := p 169.9; positivity
    unfold Terms.pre; linarith
  have once0 : 0 ≤ t.once := mul_nonneg (by positivity) (p _)
  have run0 : 0 ≤ t.run := mul_nonneg (by positivity) (p _)
  have mpc0 : 0 ≤ t.mpc := by
    have η0 : 0 ≤ t.η := zero_le_one.trans η1
    unfold mpc chan pair trap eng
    rw [R0, show t.prf = 0 from rfl, show t.mlwe₆ = 0 from rfl, show t.rlwe = 0 from rfl, show t.mlwe₃₈ = 0 from rfl]
    have := p 256; have := p 512; have := p 508; have := p 249; have := p 293; have := p 130.7; have := p 300
    simp only [mul_zero, zero_add]
    positivity
  have b0 := bits_pos 12
  have h1 : t.pre ≤ t.η * t.pre := le_mul_of_one_le_left (b0.le.trans pre) η1
  have h2 : 0 ≤ t.η * t.core := mul_nonneg (zero_le_one.trans η1) c0
  unfold bound
  rw [R0]
  linarith

end Glaze.Witness
