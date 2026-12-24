import Glaze.Proof.Spectrum
import Common.Tools.SpectrumEnergy
import Common.Tools.GaussVec
import Glaze.Finer.Game.Statement.KeyRate
import Glaze.Finer.Game.Proof.Keys
import Common.Tools.SpectrumCells
-- A copy of `Glaze.Game.Rate.Proof.Load` for cells of 11 bits and more signers.
/-! # From the coefficients of a rest to the generating function of its values of `Γ` -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Common.Subgaussian Common.Spectrum Classical Finset Real
open scoped ENNReal

/-- The places of the coefficients of a pair, by polynomial. -/
abbrev Place := Fin 11 × Fin 256
/-- The coefficient at a place. -/
def co (x : Pair) (i : Place) : ℤ :=
  if h : i.1.val < 5 then x.1 (finProdFinEquiv (⟨i.1, h⟩, i.2)) else x.2 (finProdFinEquiv (⟨i.1 - 5, by omega⟩, i.2))
/-- One value for each of the two parts. -/
def two {α : Type} (a b : α) (i : Place) : α := if i.1.val < 5 then a else b

theorem co_add (x y : Pair) (i : Place) : co (x + y) i = co x i + co y i := by unfold co; split_ifs <;> rfl
theorem co_sub (x y : Pair) (i : Place) : co (x - y) i = co x i - co y i := by unfold co; split_ifs <;> rfl
theorem co_zero (i : Place) : co 0 i = 0 := by unfold co; split_ifs <;> rfl
theorem co_zsmul (k : ℤ) (x : Pair) (i : Place) : co (k • x) i = k * co x i := by unfold co; split_ifs <;> rfl
theorem co_nsmul (k : ℕ) (x : Pair) (i : Place) : co (k • x) i = k * co x i := by
  rw [← natCast_zsmul, co_zsmul]
theorem co_sum {ι : Type} (s : Finset ι) (f : ι → Pair) (i : Place) : co (∑ k ∈ s, f k) i = ∑ k ∈ s, co (f k) i := by
  induction s using Finset.induction_on with
  | empty => simp [co_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, co_add, ih]

/-- Pairs are lists of coefficients. -/
def coEquiv : Pair ≃ (Place → ℤ) where
  toFun := co
  invFun y := (fun k => y (Fin.castAdd 6 k.divNat, k.modNat), fun k => y (Fin.natAdd 5 k.divNat, k.modNat))
  left_inv x := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [co]
      rw [dif_pos (show (Fin.castAdd 6 k.divNat).val < 5 from k.divNat.2)]
      exact congrArg x.1 (finProdFinEquiv.apply_symm_apply k)
    · simp only [co]
      rw [dif_neg (by simp)]
      refine congrArg x.2 (.trans ?_ (finProdFinEquiv.apply_symm_apply k))
      exact congrArg finProdFinEquiv (Prod.ext (Fin.ext (Nat.add_sub_cancel_left ..)) rfl)
  right_inv y := by
    funext i
    simp only [co]
    split_ifs with h
    · have e := finProdFinEquiv.symm_apply_apply ((⟨i.1, h⟩ : Fin 5), i.2)
      rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
      rw [e.1, e.2]; rfl
    · have e := finProdFinEquiv.symm_apply_apply ((⟨i.1 - 5, by omega⟩ : Fin 6), i.2)
      rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
      rw [e.1, e.2]
      exact congrArg y (Prod.ext (Fin.ext (by simp; omega)) rfl)

theorem gauss₂_co (s₁ s₂ : ℝ) : (gauss₂ s₁ s₂).map co = Subgaussian.pi fun i => gauss (two s₁ s₂ i) := by
  ext y
  obtain ⟨x, rfl⟩ := coEquiv.surjective y
  refine (map_equiv_apply _ coEquiv _).trans ?_
  rw [Equiv.symm_apply_apply, Gauss.gauss₂_apply, pi_apply, Fintype.prod_prod_type, Fin.prod_univ_add (a := 5) (b := 6),
    ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine congrArg₂ _ (prod_congr rfl fun p _ => prod_congr rfl fun k _ => ?_) (prod_congr rfl fun p _ => prod_congr rfl fun k _ => ?_)
  · simp [coEquiv, co, two]
  · simp [coEquiv, co, two]

/-- A Gaussian pair, read coefficient by coefficient. -/
theorem tilt_gauss₂ {s₁ s₂ : ℝ} {f : Place → ℤ → ℝ} {v μ : Place → ℝ} {C : Place → ℝ≥0∞}
    (h : ∀ i, TiltAt (gauss (two s₁ s₂ i)) (f i) (v i) (μ i) (C i)) :
    Tilt (gauss₂ s₁ s₂) (fun x i => f i (co x i)) v μ (∏ i, C i) := by
  have := TiltAt.pi h
  rwa [← gauss₂_co, Tilt.map] at this

/-- The squares of the two widths of the key. -/
def width (ρ : Row) : Place → ℝ := two (ρ.width.1 ^ 2) (ρ.width.2 ^ 2)
theorem wide_sq {ρ : Row} {a : ℝ} (ha : 0 ≤ a) (i : Place) : two (√a * ρ.width.1) (√a * ρ.width.2) i ^ 2 = a * width ρ i := by
  unfold width two; split_ifs <;> rw [mul_pow, sq_sqrt ha]
/-- The second width is positive and the smaller one. -/
def _root_.Glaze.Game.Row.Wide (ρ : Row) : Prop := 0 < ρ.width.2 ∧ ρ.width.2 ≤ ρ.width.1
theorem rows_wide : ∀ ρ ∈ rows, ρ.Wide := by unfold Row.Wide; decide +kernel
theorem wide_pos {ρ : Row} (h : ρ.Wide) {a : ℝ} (ha : 0 < a) (i : Place) : 0 < two (√a * ρ.width.1) (√a * ρ.width.2) i := by
  have := sqrt_pos.2 ha
  have : (0 : ℝ) < ρ.width.2 := by exact_mod_cast h.1
  have : (0 : ℝ) < ρ.width.1 := by exact_mod_cast h.1.trans_le h.2
  unfold two; split_ifs <;> positivity
theorem width_ge {ρ : Row} (h : ρ.Wide) (i : Place) : ρ.width.2 ^ 2 ≤ width ρ i := by
  unfold width two; split_ifs
  exacts [by exact_mod_cast pow_le_pow_left₀ h.1.le h.2 2, le_rfl]
theorem sum_two (a b : ℝ) : ∑ x : Place, two a b x = 1280 * a + 1536 * b := by
  have e : ∀ p : Fin 11, ∑ k : Fin 256, two a b (p, k) = 256 * if p.val < 5 then a else b := fun p => by
    rw [show (fun k : Fin 256 => two a b (p, k)) = fun _ => if p.val < 5 then a else b from rfl, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [Fintype.sum_prod_type, sum_congr rfl fun p _ => e p, ← mul_sum]
  simp [Fin.sum_univ_succ]; ring

/-- An upper bound on the smoothing error at the squared width `E`. -/
def spill (E : ℚ) : ℚ := 2 * Spectrum.unit / (expLo (19.7392 * min E 5) - Spectrum.unit)
def Spills (E : ℚ) : Prop := 0 < E ∧ Spectrum.unit < expLo (19.7392 * min E 5)
instance (E : ℚ) : Decidable (Spills E) := by unfold Spills; infer_instance
theorem delta_le_spill {E : ℚ} (h : Spills E) : Gauss.delta √E ≤ spill E := by
  have E0 : (0 : ℝ) < min E 5 := by exact_mod_cast lt_min h.1 (by norm_num)
  have u : (Spectrum.unit : ℝ) < expLo (19.7392 * min E 5) := by exact_mod_cast h.2
  have l := expLo_le (19.7392 * min E 5)
  have p := Gauss.pi_sq_gt
  have u0 := unit_pos
  refine (Gauss.delta_antitone (sqrt_pos.2 E0) (sqrt_le_sqrt (by exact_mod_cast min_le_left _ _))).trans
    ((Gauss.delta_le_geom (sqrt_pos.2 E0)).trans ?_)
  rw [sq_sqrt E0.le, spill]
  have e : exp ((19.7392 * min E 5 : ℚ) : ℝ) ≤ exp (2 * π ^ 2 * min E 5) := exp_le_exp.2 (by push_cast at E0 ⊢; norm_num at p ⊢; nlinarith)
  have k : (expLo (19.7392 * min E 5) : ℝ) ≤ exp (2 * π ^ 2 * min E 5) * Spectrum.unit := l.trans (by gcongr)
  rw [show -2 * π ^ 2 * ((min E 5 : ℚ) : ℝ) = -(2 * π ^ 2 * min E 5) by ring, exp_neg]
  generalize exp (2 * π ^ 2 * min E 5) = y at k
  have y1 : 1 < y := by nlinarith
  rw [show y⁻¹ * (1 - y⁻¹)⁻¹ = (y - 1)⁻¹ by field_simp, Rat.cast_div, le_div_iff₀ (by push_cast; linarith), mul_assoc,
    inv_mul_eq_div]
  push_cast
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by linarith)) zero_le_two
theorem exp_le_of {c C : ℚ} (h : Spectrum.unit ≤ C * expLo (-c)) (C0 : 0 ≤ C) : exp (c : ℝ) ≤ C := by
  have h : (Spectrum.unit : ℝ) ≤ C * expLo (-c) := by exact_mod_cast h
  have := h.trans (mul_le_mul_of_nonneg_left (expLo_le (-c)) (by exact_mod_cast C0))
  rw [← mul_assoc, le_mul_iff_one_le_left unit_pos, Rat.cast_neg, exp_neg, le_mul_inv_iff₀ (exp_pos _), one_mul] at this
  exact this

/-- A multiple of a wide pair. -/
theorem tilt_wide {ρ : Row} (hw : ρ.Wide) {a w e : ℝ} {μ : Place → ℝ} (ha : 0 < a) (he : 0 < e) (hμ : ∀ i, 0 ≤ μ i)
    (h : ∀ i, e ^ 2 * (1 + 2 * μ i * (w ^ 2 * (a * width ρ i))) ≤ a * width ρ i) :
    Tilt (wide ρ a) (fun x i => w * co x i) (fun i => w ^ 2 * (a * width ρ i)) μ (.ofReal (1 + Gauss.delta e) ^ 2816) := by
  have := tilt_gauss₂ (f := fun _ z => w * z) fun i => tiltAt_gauss w he (hμ i) (wide_pos hw ha i) (by rw [wide_sq ha.le]; exact h i)
  simp only [wide_sq ha.le, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin] at this
  exact this

/-- The variances of `Σ₀`. -/
def _root_.Glaze.Game.Row.var₁ (ρ : Row) : ℚ := ρ.dev₁ ^ 2 / ρ.T' - 256
def _root_.Glaze.Game.Row.var₂ (ρ : Row) : ℚ := (12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / (12 * ρ.T') - 256
theorem rows_var : ∀ ρ ∈ rows, 0 < ρ.var₁ ∧ 0 < ρ.var₂ := by decide +kernel

variable {ρ : Row}
theorem dev_sq (h : 0 < ρ.var₁ ∧ 0 < ρ.var₂) :
    √(ρ.dev.1 ^ 2 - 16 ^ 2) ^ 2 = ρ.var₁ ∧ √(ρ.dev.2 ^ 2 - 16 ^ 2) ^ 2 = ρ.var₂ := by
  have h1 : (0 : ℝ) < ρ.var₁ := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < ρ.var₂ := by exact_mod_cast h.2
  have e1 : (ρ.var₁ : ℝ) = ρ.dev₁ ^ 2 / ρ.T' - 256 := by unfold Row.var₁; push_cast; rfl
  have e2 : (ρ.var₂ : ℝ) = (12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / (12 * ρ.T') - 256 := by unfold Row.var₂; push_cast; rfl
  have d1 : ρ.dev.1 ^ 2 - 16 ^ 2 = ρ.var₁ := by rw [Row.dev, sq_sqrt (by linarith), e1]; norm_num
  have d2 : ρ.dev.2 ^ 2 - 16 ^ 2 = ρ.var₂ := by rw [Row.dev, sq_sqrt (by linarith), e2]; norm_num
  rw [d1, d2]
  exact ⟨sq_sqrt h1.le, sq_sqrt h2.le⟩

/-- The values of `Γ` at the roots in the upper half plane. -/
def loads (ρ : Row) (x : Pair) (j : Fin 128) : ℝ := (ρ.checked x 0).load (j.castLE (by norm_num))
theorem load_eq (x : Pair) (κ : Fin 128 → ℤ) (j : Fin 128) : (ρ.checked x κ).load (j.castLE (by norm_num)) = loads ρ x j := rfl
theorem loads_eq (x : Pair) : loads ρ x = energy (fun p : Fin 11 => if p.val < 5 then √(ρ.dev.1 ^ 2 - 16 ^ 2) else √(ρ.dev.2 ^ 2 - 16 ^ 2))
    fun i => (co x i : ℝ) / ρ.D := by
  funext j
  simp only [loads, Checked.load, energy, Proof.value_eq]
  rfl

/-- The bridge: the tilt bound on the coefficients of `x/D` gives the generating function of `Γ`. -/
theorem mgf_of_tilt {X : Type} [Countable X] {P : PMF X} {x : X → Pair} {v₁ v₂ μ₀ : ℚ} {C : ℝ≥0∞} (h : 0 < ρ.var₁ ∧ 0 < ρ.var₂)
    (h1 : 0 ≤ v₁) (h2 : 0 ≤ v₂) (hμ : 0 ≤ μ₀)
    (t : Tilt P (fun ω i => (co (x ω) i : ℝ) / ρ.D) (two (v₁ : ℝ) v₂) (two (128 * μ₀ / ρ.var₁ : ℚ) (128 * μ₀ / ρ.var₂ : ℚ)) C) :
    Mgf P (fun ω => loads ρ (x ω)) (256 * v₁ / ρ.var₁ : ℚ) (256 * v₂ / ρ.var₂ : ℚ) μ₀ C := by
  obtain ⟨d1, d2⟩ := dev_sq h
  have p1 : (0 : ℝ) < ρ.var₁ := by exact_mod_cast h.1
  have p2 : (0 : ℝ) < ρ.var₂ := by exact_mod_cast h.2
  have := Tilt.mgf (P := P) (φ := fun ω i => (co (x ω) i : ℝ) / ρ.D) (σ₁ := √(ρ.dev.1 ^ 2 - 16 ^ 2)) (σ₂ := √(ρ.dev.2 ^ 2 - 16 ^ 2))
    (v₁ := v₁) (v₂ := v₂) (μ₀ := μ₀) (C := C) (fun e => by rw [e] at d1; linarith) (fun e => by rw [e] at d2; linarith)
    (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast hμ) (by
      convert t using 2 with i i
      · rfl
      unfold two
      split_ifs
      · rw [d1]; push_cast; rfl
      · rw [d2]; push_cast; rfl)
  rw [d1, d2] at this
  simp only [loads_eq]
  push_cast
  exact this

instance : Countable (Deal ρ) := Function.Injective.countable (f := fun d : Deal ρ => (d.piece, d.estimate))
  fun _ _ h => by cases ‹Deal ρ›; cases ‹Deal ρ›; simp_all
end Glaze.Game.Rate
