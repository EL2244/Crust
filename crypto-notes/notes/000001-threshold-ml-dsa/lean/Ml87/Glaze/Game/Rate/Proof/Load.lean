import Ml87.Glaze.Game.Statement.KeyRate
import Ml87.Glaze.Game.Proof.Keys
import Ml87.Glaze.Steps.Proof.Spectrum
import Ml87.Glaze.Common.Tools.SpectrumEnergy
import Ml87.Glaze.Common.Tools.GaussVec
import Common.Tools.SpectrumCells
-- A copy of `Glaze.Game.Rate.Proof.Load` at the constants of ML-DSA-87.
/-! # From the coefficients of a rest to the generating function of its values of `Γ` -/
noncomputable section
namespace Glaze.Game.Rate
open Common hiding Vec
open Common.Subgaussian Common.Spectrum Classical Finset Real
open scoped ENNReal

/-- The places of the coefficients of a pair, by polynomial. -/
abbrev Place := Fin 15 × Fin 256
/-- The coefficient at a place. -/
def co (x : Pair) (i : Place) : ℤ :=
  if h : i.1.val < 7 then x.1 (finProdFinEquiv (⟨i.1, h⟩, i.2)) else x.2 (finProdFinEquiv (⟨i.1 - 7, by omega⟩, i.2))
/-- One value for each of the two parts. -/
def two {α : Type} (a b : α) (i : Place) : α := if i.1.val < 7 then a else b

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
  invFun y := (fun k => y (Fin.castAdd 8 k.divNat, k.modNat), fun k => y (Fin.natAdd 7 k.divNat, k.modNat))
  left_inv x := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · simp only [co]
      rw [dif_pos (show (Fin.castAdd 8 k.divNat).val < 7 from k.divNat.2)]
      exact congrArg x.1 (finProdFinEquiv.apply_symm_apply k)
    · simp only [co]
      rw [dif_neg (by simp)]
      refine congrArg x.2 (.trans ?_ (finProdFinEquiv.apply_symm_apply k))
      exact congrArg finProdFinEquiv (Prod.ext (Fin.ext (Nat.add_sub_cancel_left ..)) rfl)
  right_inv y := by
    funext i
    simp only [co]
    split_ifs with h
    · have e := finProdFinEquiv.symm_apply_apply ((⟨i.1, h⟩ : Fin 7), i.2)
      rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
      rw [e.1, e.2]; rfl
    · have e := finProdFinEquiv.symm_apply_apply ((⟨i.1 - 7, by omega⟩ : Fin 8), i.2)
      rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
      rw [e.1, e.2]
      exact congrArg y (Prod.ext (Fin.ext (by simp; omega)) rfl)

theorem gauss₂_co (s₁ s₂ : ℝ) : (gauss₂ s₁ s₂).map co = Subgaussian.pi fun i => gauss (two s₁ s₂ i) := by
  ext y
  obtain ⟨x, rfl⟩ := coEquiv.surjective y
  refine (map_equiv_apply _ coEquiv _).trans ?_
  rw [Equiv.symm_apply_apply, Gauss.gauss₂_apply, pi_apply, Fintype.prod_prod_type, Fin.prod_univ_add (a := 7) (b := 8),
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
theorem sum_two (a b : ℝ) : ∑ x : Place, two a b x = 1792 * a + 2048 * b := by
  have e : ∀ p : Fin 15, ∑ k : Fin 256, two a b (p, k) = 256 * if p.val < 7 then a else b := fun p => by
    rw [show (fun k : Fin 256 => two a b (p, k)) = fun _ => if p.val < 7 then a else b from rfl, sum_const, card_univ, Fintype.card_fin,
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
    Tilt (wide ρ a) (fun x i => w * co x i) (fun i => w ^ 2 * (a * width ρ i)) μ (.ofReal (1 + Gauss.delta e) ^ 3840) := by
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
theorem loads_eq (x : Pair) : loads ρ x = energy (fun p : Fin 15 => if p.val < 7 then √(ρ.dev.1 ^ 2 - 16 ^ 2) else √(ρ.dev.2 ^ 2 - 16 ^ 2))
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

/-! ## The rows with `T = N` -/
/-- The terms of the generating function where a rest is one piece. -/
def _root_.Glaze.Game.Row.evenA (ρ : Row) : ℚ := 256 * ρ.width.1 ^ 2 / ρ.var₁
def _root_.Glaze.Game.Row.evenB (ρ : Row) : ℚ := 256 * ρ.width.2 ^ 2 / ρ.var₂
theorem rows_even : ∀ ρ ∈ rows.drop 9, (ρ.T = ρ.N ∧ ρ.T' = ρ.N) ∧ 0 < ρ.N ∧ ρ.α = 1 ∧ ρ.D = 1 ∧ ρ.evenA ≤ ρ.evenB := by decide +kernel

theorem share_even (e : ρ.T = ρ.N ∧ ρ.T' = ρ.N) (D1 : ρ.D = 1) {S : Finset (Party ρ)} (hS : #S = ρ.T') (i : Party ρ) :
    ∃ U : PieceSet ρ, ∀ d : Deal ρ, (d.heldBy i).share S i = d.piece U := by
  obtain rfl : S = univ := (card_eq_iff_eq_univ S).1 (by rw [hS, e.2, Fintype.card_fin])
  let U : PieceSet ρ := ⟨univ.erase i, by rw [card_erase_of_mem (mem_univ i), hS, e.1, e.2]⟩
  refine ⟨U, fun d => ?_⟩
  rw [Deal.share, sum_eq_single U (fun V hV ne => ?_) (by simp [U])]
  · have : univ \ U.1 = {i} := by ext j; simp [U]
    simp [this, D1, Deal.heldBy, U]
  · refine absurd (Subtype.ext (eq_of_subset_of_card_le (fun j hj => ?_) (U.2.trans V.2.symm).le)) ne
    exact mem_erase.2 ⟨fun e => (mem_filter.1 hV).2 (e ▸ hj), mem_univ j⟩

theorem mean_deal_piece (U : PieceSet ρ) (g : Pair → ℝ≥0∞) : mean (deal ρ) (fun d => g (d.piece U)) = mean (wide ρ ρ.α) g := by
  have := mean_pi_apart (fun _ : PieceSet ρ => wide ρ ρ.α) U g (fun _ => 1) fun _ _ => rfl
  simp only [deal, mean_bind', mean_pure', mean_const, indep_eq_pi, mul_one] at this ⊢
  exact this

/-- A lower bound on the smoothing error at the width `s`. -/
theorem le_delta {s : ℚ} (hs : 0 < s) : ((2 * expLo (-(19.7393 * s ^ 2)) / Spectrum.unit : ℚ) : ℝ) ≤ Gauss.delta s := by
  have s0 : (0 : ℝ) < s := by exact_mod_cast hs
  have a := (Gauss.summable_delta s0).le_tsum 0 fun _ _ => (exp_pos _).le
  have l := expLo_le (-(19.7393 * s ^ 2))
  have p : π ^ 2 ≤ 9.86965 := by nlinarith [pi_lt_d6, pi_pos]
  push_cast at a l ⊢
  rw [mul_div_assoc, Gauss.delta]
  refine mul_le_mul_of_nonneg_left (((div_le_iff₀ unit_pos).2 l).trans ((exp_le_exp.2 ?_).trans a)) zero_le_two
  norm_num at p ⊢
  nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg (s : ℝ))]

/-- The factor `C` serves all `μ₀` with `μ₀ b ≤ m`. A negative exponent narrows a piece, and the factor compares the smoothing errors. -/
def Even (ρ : Row) (m C : ℚ) : Prop := 0 ≤ C ∧ Spills (ρ.width.1 ^ 2 / (1 + m)) ∧ Spills (ρ.width.2 ^ 2 / (1 + m)) ∧ Spectrum.unit ≤ C *
  expLo (-(1792 * spill (ρ.width.1 ^ 2 / (1 + m)) + 2048 * (spill (ρ.width.2 ^ 2 / (1 + m)) - 2 * expLo (-(19.7393 * ρ.width.2 ^ 2)) / Spectrum.unit)))
instance (m C : ℚ) : Decidable (Even ρ m C) := by unfold Even; infer_instance

theorem tiltAt_narrow {s μ m lo : ℚ} (hs : 0 < s) (hμ : 0 ≤ μ) (hm : 2 * μ * s ^ 2 ≤ m) (h : Spills (s ^ 2 / (1 + m))) (l0 : 0 ≤ lo)
    (l1 : lo ≤ Gauss.delta s) : TiltAt (gauss s 0) (fun z => z) (s ^ 2 : ℚ) μ (.ofReal (exp (spill (s ^ 2 / (1 + m)) - lo : ℚ))) := by
  have m0 : 0 < 1 + m := by nlinarith [mul_nonneg hμ (sq_nonneg s)]
  have E0 : (0 : ℝ) < (s ^ 2 / (1 + m) : ℚ) := by exact_mod_cast h.1
  have k : s ^ 2 / (1 + m) * (1 + 2 * μ * (1 ^ 2 * s ^ 2)) ≤ s ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ m0]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have t := tiltAt_gauss' (s := s) (μ := μ) 1 (sqrt_pos.2 E0) (by exact_mod_cast hμ) (by exact_mod_cast hs)
    (by rw [sq_sqrt E0.le]; exact_mod_cast k)
  simp only [one_mul, one_pow] at t
  rw [Rat.cast_pow]
  refine t.mono (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))
  have d := delta_le_spill h
  have l0 : (0 : ℝ) ≤ lo := by exact_mod_cast l0
  have a : Gauss.delta s ≤ Gauss.delta √(s ^ 2 / (1 + m) : ℚ) := Gauss.delta_antitone (sqrt_pos.2 E0) (sqrt_le_iff.2
    ⟨by exact_mod_cast hs.le, by exact_mod_cast div_le_self (sq_nonneg s) (by nlinarith [mul_nonneg hμ (sq_nonneg s)])⟩)
  rw [div_le_iff₀ (by linarith), Rat.cast_sub]
  nlinarith [mul_nonneg (l0.trans l1) (sub_nonneg.2 ((l1.trans a).trans d))]

theorem mgf_even (h : ρ ∈ rows.drop 9) {μ₀ m C : ℚ} (hμ : 0 ≤ μ₀) (hb : μ₀ * ρ.evenB ≤ m) (k : Even ρ m C) {S : Finset (Party ρ)}
    (hS : #S = ρ.T') (i : Party ρ) : Mgf (deal ρ) (fun d => loads ρ ((d.heldBy i).share S i - 0)) ρ.evenA ρ.evenB μ₀ (.ofReal C) := by
  obtain ⟨e, -, a1, D1, ab⟩ := rows_even ρ h
  have hv := rows_var ρ (List.mem_of_mem_drop h)
  have hw := rows_wide ρ (List.mem_of_mem_drop h)
  obtain ⟨U, hU⟩ := share_even e D1 hS i
  obtain ⟨C0, k1, k2, k3⟩ := k
  refine mgf_of_tilt (v₁ := ρ.width.1 ^ 2) (v₂ := ρ.width.2 ^ 2) hv (sq_nonneg _) (sq_nonneg _) hμ fun u => ?_
  simp only [hU, sub_zero]
  rw [mean_deal_piece U fun x => .ofReal (exp (∑ i, (-two ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) (128 * μ₀ / ρ.var₂ : ℚ) i *
    ((co x i : ℝ) / ρ.D) ^ 2 + u i * ((co x i : ℝ) / ρ.D)))), a1, D1]
  have m1 : 2 * (128 * μ₀ / ρ.var₁) * ρ.width.1 ^ 2 ≤ m :=
    le_trans (le_of_eq (by unfold Row.evenA; ring)) ((mul_le_mul_of_nonneg_left ab hμ).trans hb)
  have m2 : 2 * (128 * μ₀ / ρ.var₂) * ρ.width.2 ^ 2 ≤ m := le_trans (le_of_eq (by unfold Row.evenB; ring)) hb
  have t1 := tiltAt_narrow (hw.1.trans_le hw.2) (div_nonneg (by positivity) hv.1.le) m1 k1 le_rfl (by exact_mod_cast Gauss.delta_nonneg _)
  have t2 := tiltAt_narrow hw.1 (div_nonneg (by positivity) hv.2.le) m2 k2 (by positivity) (le_delta hw.1)
  have t := tilt_gauss₂ (s₁ := ρ.width.1) (s₂ := ρ.width.2) (f := fun _ z => z) (v := two ((ρ.width.1 ^ 2 : ℚ) : ℝ) (ρ.width.2 ^ 2 : ℚ))
    (μ := two ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) (128 * μ₀ / ρ.var₂ : ℚ)) (C := fun i => .ofReal (exp (two _ _ i))) fun i => by
      unfold two; split_ifs; exacts [t1, t2]
  rw [← ofReal_exp_sum, sum_two] at t
  have t := t.mono (ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by push_cast; rw [sub_zero])) (exp_le_of k3 C0))) u
  simpa only [wide, Rat.cast_one, sqrt_one, one_mul, Nat.cast_one, div_one] using t
end Glaze.Game.Rate
