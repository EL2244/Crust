import Quantum.Statement.Model
/-! # Operations with rational entries

Each operation that keeps the norm lies near one whose matrices have rational entries and lose a little mass. One more
matrix takes up the lost mass, so the new operation keeps the norm too. All bounds are linear in squared norms, so that
they add over the outcomes of an operation. -/
noncomputable section
namespace Quantum.Rat
open Classical Matrix Finset
open scoped ComplexOrder MatrixOrder
variable {S : Regs} {ι : Type} [Fintype ι]

theorem mass_nonneg (ψ : S.Basis → ℂ) : 0 ≤ mass ψ := sum_nonneg fun _ _ => by positivity
theorem mass_dot (ψ : S.Basis → ℂ) : ((mass ψ : ℝ) : ℂ) = star ψ ⬝ᵥ ψ := by
  simp only [mass, dotProduct, Pi.star_apply]
  push_cast
  refine sum_congr rfl fun z _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
theorem mass_mulVec (M : Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) :
    ((mass (M *ᵥ ψ) : ℝ) : ℂ) = star ψ ⬝ᵥ (Mᴴ * M) *ᵥ ψ := by
  rw [mass_dot, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star ψ) Mᴴ]
theorem sum_mass_eq (op : ι → Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) :
    ((∑ o, mass (op o *ᵥ ψ) : ℝ) : ℂ) = star ψ ⬝ᵥ (∑ o, (op o)ᴴ * op o) *ᵥ ψ := by
  rw [sum_mulVec, dotProduct_sum]
  push_cast
  exact sum_congr rfl fun o _ => mass_mulVec _ _
theorem sum_mass {op : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ o, (op o)ᴴ * op o = 1) (ψ : S.Basis → ℂ) :
    ∑ o, mass (op o *ᵥ ψ) = mass ψ := by
  have := sum_mass_eq op ψ
  rw [h, one_mulVec, ← mass_dot] at this
  exact_mod_cast this
/-- A family that loses mass at each vector is completed by one more matrix. -/
theorem exists_rest (K : ι → Matrix S.Basis S.Basis ℂ) (h : ∀ ψ, ∑ o, mass (K o *ᵥ ψ) ≤ mass ψ) :
    ∃ B : Matrix S.Basis S.Basis ℂ, ∑ o, (K o)ᴴ * K o + Bᴴ * B = 1 := by
  have p : (1 - ∑ o, (K o)ᴴ * K o).PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · refine isHermitian_one.sub ?_
      simp only [IsHermitian, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
    · rw [sub_mulVec, dotProduct_sub, one_mulVec, ← mass_dot, ← sum_mass_eq, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.2 (sub_nonneg.2 (h x))
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.nonneg
  exact ⟨B, by rw [← star_eq_conjTranspose, ← hB]; abel⟩

theorem sq_add_le (a b : ℂ) {τ : ℝ} (h : 0 < τ) : ‖a + b‖ ^ 2 ≤ (1 + τ) * ‖a‖ ^ 2 + (1 + 1 / τ) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by gcongr; exact norm_add_le a b
  have h2 : 2 * ‖a‖ * ‖b‖ ≤ τ * ‖a‖ ^ 2 + 1 / τ * ‖b‖ ^ 2 := by
    have : τ * ‖a‖ ^ 2 + 1 / τ * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ = (τ * ‖a‖ - ‖b‖) ^ 2 / τ := by field_simp; ring
    have : 0 ≤ (τ * ‖a‖ - ‖b‖) ^ 2 / τ := by positivity
    linarith
  nlinarith
theorem mass_add_le (x y : S.Basis → ℂ) {τ : ℝ} (h : 0 < τ) : mass (x + y) ≤ (1 + τ) * mass x + (1 + 1 / τ) * mass y := by
  simp only [mass, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun z _ => sq_add_le _ _ h
theorem mass_smul (c : ℝ) (x : S.Basis → ℂ) : mass ((c : ℂ) • x) = c ^ 2 * mass x := by
  simp only [mass, mul_sum, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem mass_neg (x : S.Basis → ℂ) : mass (-x) = mass x := by simp [mass]
theorem abs_mass_sub (x y : S.Basis → ℂ) {l κ : ℝ} (hl : 0 < l) (h : 1 / 2 ≤ l * κ) :
    |mass x - mass y| ≤ l * mass (x - y) + κ * (mass x + mass y) := by
  simp only [mass, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  have hκ : 1 / (2 * l) ≤ κ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have a1 : |‖x z‖ - ‖y z‖| ≤ ‖x z - y z‖ := abs_norm_sub_norm_le _ _
  set a := ‖x z‖; set b := ‖y z‖; set c := ‖x z - y z‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have e : |a ^ 2 - b ^ 2| = |a - b| * (a + b) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have a2 : c * (a + b) ≤ l * c ^ 2 + 1 / (2 * l) * (a ^ 2 + b ^ 2) := by
    have : l * c ^ 2 + 1 / (2 * l) * (a ^ 2 + b ^ 2) - c * (a + b) =
        ((2 * l * c - (a + b)) ^ 2 + (a - b) ^ 2) / (4 * l) := by field_simp; ring
    have : 0 ≤ ((2 * l * c - (a + b)) ^ 2 + (a - b) ^ 2) / (4 * l) := by positivity
    linarith
  have a3 : 1 / (2 * l) * (a ^ 2 + b ^ 2) ≤ κ * (a ^ 2 + b ^ 2) := by gcongr
  have a4 : |a - b| * (a + b) ≤ c * (a + b) := by gcongr
  rw [Pi.sub_apply, e]; linarith
/-- A matrix with small entries moves little mass. -/
theorem mass_small {M : Matrix S.Basis S.Basis ℂ} {ε : ℝ} (h : ∀ i j, ‖M i j‖ ≤ ε) (x : S.Basis → ℂ) :
    mass (M *ᵥ x) ≤ (Fintype.card S.Basis : ℝ) ^ 2 * ε ^ 2 * mass x := by
  have row (i : S.Basis) : ‖(M *ᵥ x) i‖ ^ 2 ≤ Fintype.card S.Basis * ε ^ 2 * mass x := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans (h i i)
    have : ‖(M *ᵥ x) i‖ ≤ ε * ∑ j, ‖x j‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [norm_mul]; gcongr; exact h i j
    calc ‖(M *ᵥ x) i‖ ^ 2 ≤ (ε * ∑ j, ‖x j‖) ^ 2 := by gcongr
      _ ≤ ε ^ 2 * (Fintype.card S.Basis * mass x) := by
        rw [mul_pow]; gcongr; exact sq_sum_le_card_mul_sum_sq
      _ = _ := by ring
  calc mass (M *ᵥ x) ≤ ∑ _i : S.Basis, Fintype.card S.Basis * ε ^ 2 * mass x := sum_le_sum fun i _ => row i
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The rational numbers among the reals. -/
abbrev rats : Subfield ℝ := (Rat.castHom ℝ).fieldRange
def IsRat (z : ℂ) : Prop := z.re ∈ rats ∧ z.im ∈ rats
def RatVec (ψ : S.Basis → ℂ) : Prop := ∀ z, IsRat (ψ z)
def RatMat (M : Matrix S.Basis S.Basis ℂ) : Prop := ∀ i j, IsRat (M i j)
theorem RatVec.mass {ψ : S.Basis → ℂ} (h : RatVec ψ) : mass ψ ∈ rats := by
  refine Subfield.sum_mem _ fun z _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  exact add_mem (mul_mem (h z).1 (h z).1) (mul_mem (h z).2 (h z).2)
theorem RatMat.mulVec {M : Matrix S.Basis S.Basis ℂ} {ψ : S.Basis → ℂ} (h : RatMat M) (h' : RatVec ψ) : RatVec (M *ᵥ ψ) := by
  intro i
  simp only [Matrix.mulVec, dotProduct, IsRat, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
  exact ⟨Subfield.sum_mem _ fun j _ => sub_mem (mul_mem (h i j).1 (h' j).1) (mul_mem (h i j).2 (h' j).2),
    Subfield.sum_mem _ fun j _ => add_mem (mul_mem (h i j).1 (h' j).2) (mul_mem (h i j).2 (h' j).1)⟩
theorem exists_isRat (z : ℂ) {ε : ℝ} (h : 0 < ε) : ∃ w, IsRat w ∧ ‖z - w‖ ≤ ε := by
  obtain ⟨a, ha⟩ := exists_rat_near z.re (half_pos h)
  obtain ⟨b, hb⟩ := exists_rat_near z.im (half_pos h)
  refine ⟨⟨a, b⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  simp only [Complex.sub_re, Complex.sub_im]
  linarith
/-- Rational matrices near an operation, which lose mass at each vector. -/
theorem exists_ops {op : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ o, (op o)ᴴ * op o = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ι → Matrix S.Basis S.Basis ℂ, (∀ o, RatMat (K o)) ∧ (∀ ψ, ∑ o, mass (K o *ᵥ ψ) ≤ mass ψ) ∧
      ∀ ψ, ∑ o, mass ((op o - K o) *ᵥ ψ) ≤ δ * mass ψ := by
  obtain ⟨a, a0, a1, a2⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ δ / 3 := ⟨min 1 (δ / 3), by positivity, min_le_left _ _, min_le_right _ _⟩
  set C : ℝ := Fintype.card ι * (Fintype.card S.Basis : ℝ) ^ 2 with hC
  have C0 : 0 ≤ C := by positivity
  have e0 : 0 < a / (C + 2) := by positivity
  have e1 : C * (a / (C + 2)) ^ 2 ≤ a ^ 2 / 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg a, sq_nonneg C, mul_nonneg C0 (sq_nonneg a), mul_nonneg (sq_nonneg C) (sq_nonneg a)]
  choose K hK hE using fun o i j => exists_isRat (((1 - a : ℝ) : ℂ) * op o i j) e0
  let E (o : ι) : Matrix S.Basis S.Basis ℂ := ((1 - a : ℝ) : ℂ) • op o - Matrix.of (K o)
  have small (ψ : S.Basis → ℂ) : ∑ o, mass (E o *ᵥ ψ) ≤ a ^ 2 / 2 * mass ψ := by
    calc ∑ o, mass (E o *ᵥ ψ) ≤ ∑ _o : ι, (Fintype.card S.Basis : ℝ) ^ 2 * (a / (C + 2)) ^ 2 * mass ψ :=
          sum_le_sum fun o _ => mass_small (fun i j => hE o i j) ψ
      _ = C * (a / (C + 2)) ^ 2 * mass ψ := by rw [sum_const, card_univ, nsmul_eq_mul, hC]; ring
      _ ≤ _ := by gcongr; exact mass_nonneg ψ
  refine ⟨fun o => Matrix.of (K o), hK, fun ψ => ?_, fun ψ => ?_⟩
  · have one (o : ι) : mass (Matrix.of (K o) *ᵥ ψ) ≤ (1 + a) * ((1 - a) ^ 2 * mass (op o *ᵥ ψ)) + (1 + 1 / a) * mass (E o *ᵥ ψ) := by
      have : Matrix.of (K o) *ᵥ ψ = ((1 - a : ℝ) : ℂ) • (op o *ᵥ ψ) + -(E o *ᵥ ψ) := by
        simp only [E, sub_mulVec, smul_mulVec]; abel
      rw [this, ← mass_smul, ← mass_neg (E o *ᵥ ψ)]; exact mass_add_le _ _ a0
    refine (sum_le_sum fun o _ => one o).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_mass h]
    have m0 := mass_nonneg ψ
    have b1 : (1 + 1 / a) * ∑ o, mass (E o *ᵥ ψ) ≤ (1 + 1 / a) * (a ^ 2 / 2 * mass ψ) := by gcongr; exact small ψ
    have b2 : (1 + 1 / a) * (a ^ 2 / 2 * mass ψ) = (a ^ 2 + a) / 2 * mass ψ := by field_simp
    have b3 : (1 + a) * (1 - a) ^ 2 + (a ^ 2 + a) / 2 ≤ 1 := by nlinarith [mul_nonneg a0.le (sub_nonneg.2 a1), sq_nonneg a]
    nlinarith [mul_le_mul_of_nonneg_right b3 m0]
  · have one (o : ι) : mass ((op o - Matrix.of (K o)) *ᵥ ψ) ≤ (1 + 1) * (a ^ 2 * mass (op o *ᵥ ψ)) + (1 + 1 / 1) * mass (E o *ᵥ ψ) := by
      have : (op o - Matrix.of (K o)) *ᵥ ψ = (a : ℂ) • (op o *ᵥ ψ) + E o *ᵥ ψ := by
        simp only [E, sub_mulVec, smul_mulVec]; push_cast; rw [sub_smul, one_smul]; abel
      rw [this, ← mass_smul]; exact mass_add_le _ _ one_pos
    refine (sum_le_sum fun o _ => one o).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_mass h]
    have m0 := mass_nonneg ψ
    have b1 := small ψ
    have b3 : 3 * a ^ 2 ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right b3 m0]
end Quantum.Rat
