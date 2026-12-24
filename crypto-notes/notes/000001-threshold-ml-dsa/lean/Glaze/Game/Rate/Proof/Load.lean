import Glaze.Game.Statement.KeyRate
import Glaze.Game.Proof.Keys
import Glaze.Proof.Spectrum
import Common.Tools.SpectrumEnergy
import Common.Tools.GaussVec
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
def width : Place → ℝ := two (7.2 ^ 2) (1.475 ^ 2)
theorem wide_sq {a : ℝ} (ha : 0 ≤ a) (i : Place) : two (√a * 7.2) (√a * 1.475) i ^ 2 = a * width i := by
  unfold width two; split_ifs <;> rw [mul_pow, sq_sqrt ha]
theorem wide_pos {a : ℝ} (ha : 0 < a) (i : Place) : 0 < two (√a * 7.2) (√a * 1.475) i := by
  have := sqrt_pos.2 ha
  unfold two; split_ifs <;> positivity
theorem width_ge (i : Place) : 1.475 ^ 2 ≤ width i := by unfold width two; split_ifs <;> norm_num

/-- A multiple of a wide pair. -/
theorem tilt_wide {a w e : ℝ} {μ : Place → ℝ} (ha : 0 < a) (he : 0 < e) (hμ : ∀ i, 0 ≤ μ i)
    (h : ∀ i, e ^ 2 * (1 + 2 * μ i * (w ^ 2 * (a * width i))) ≤ a * width i) :
    Tilt (wide a) (fun x i => w * co x i) (fun i => w ^ 2 * (a * width i)) μ (.ofReal (1 + Gauss.delta e) ^ 2816) := by
  have := tilt_gauss₂ (f := fun _ z => w * z) fun i => tiltAt_gauss w he (hμ i) (wide_pos ha i) (by rw [wide_sq ha.le]; exact h i)
  simp only [wide_sq ha.le, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin] at this
  exact this

/-- The variances of `Σ₀`. -/
def _root_.Glaze.Game.Row.var₁ (ρ : Row) : ℚ := ρ.dev₁ ^ 2 / ρ.T - 256
def _root_.Glaze.Game.Row.var₂ (ρ : Row) : ℚ := (12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2) / (12 * ρ.T) - 256
theorem rows_var : ∀ ρ ∈ rows, 0 < ρ.var₁ ∧ 0 < ρ.var₂ := by decide +kernel

variable {ρ : Row}
theorem dev_sq (h : 0 < ρ.var₁ ∧ 0 < ρ.var₂) :
    √(ρ.dev.1 ^ 2 - 16 ^ 2) ^ 2 = ρ.var₁ ∧ √(ρ.dev.2 ^ 2 - 16 ^ 2) ^ 2 = ρ.var₂ := by
  have h1 : (0 : ℝ) < ρ.var₁ := by exact_mod_cast h.1
  have h2 : (0 : ℝ) < ρ.var₂ := by exact_mod_cast h.2
  have e1 : (ρ.var₁ : ℝ) = ρ.dev₁ ^ 2 / ρ.T - 256 := by unfold Row.var₁; push_cast; rfl
  have e2 : (ρ.var₂ : ℝ) = (12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2) / (12 * ρ.T) - 256 := by unfold Row.var₂; push_cast; rfl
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

/-! ## The rows with `T = N` -/
/-- The terms of the generating function where a rest is one piece. -/
def _root_.Glaze.Game.Row.evenA (ρ : Row) : ℚ := 256 * 7.2 ^ 2 / ρ.var₁
def _root_.Glaze.Game.Row.evenB (ρ : Row) : ℚ := 256 * 1.475 ^ 2 / ρ.var₂
theorem rows_even : ∀ ρ ∈ rows.drop 8, ρ.T = ρ.N ∧ 0 < ρ.T ∧ ρ.α = 1 ∧ ρ.D = 1 ∧ ρ.evenA ≤ ρ.evenB := by decide +kernel

theorem share_even (e : ρ.T = ρ.N) (D1 : ρ.D = 1) {S : Finset (Party ρ)} (hS : #S = ρ.T) (i : Party ρ) :
    ∃ U : PieceSet ρ, ∀ d : Deal ρ, (d.heldBy i).share S i = d.piece U := by
  obtain rfl : S = univ := (card_eq_iff_eq_univ S).1 (by rw [hS, e, Fintype.card_fin])
  let U : PieceSet ρ := ⟨univ.erase i, by rw [card_erase_of_mem (mem_univ i), hS]⟩
  refine ⟨U, fun d => ?_⟩
  rw [Deal.share, sum_eq_single U (fun V hV ne => ?_) (by simp [U])]
  · have : univ \ U.1 = {i} := by ext j; simp [U]
    simp [this, D1, Deal.heldBy, U]
  · refine absurd (Subtype.ext (eq_of_subset_of_card_le (fun j hj => ?_) (U.2.trans V.2.symm).le)) ne
    exact mem_erase.2 ⟨fun e => (mem_filter.1 hV).2 (e ▸ hj), mem_univ j⟩

theorem mean_deal_piece (U : PieceSet ρ) (g : Pair → ℝ≥0∞) : mean (deal ρ) (fun d => g (d.piece U)) = mean (wide ρ.α) g := by
  have := mean_pi_apart (fun _ : PieceSet ρ => wide ρ.α) U g (fun _ => 1) fun _ _ => rfl
  simp only [deal, mean_bind', mean_pure', mean_const, indep_eq_pi, mul_one] at this ⊢
  exact this

/-- At `T = N`, for all `μ₀` with `μ₀ b ≤ 3/5`. -/
theorem mgf_even (h : ρ ∈ rows.drop 8) {μ₀ : ℚ} (hμ : 0 ≤ μ₀) (hb : μ₀ * ρ.evenB ≤ 3 / 5) {S : Finset (Party ρ)} (hS : #S = ρ.T)
    (i : Party ρ) : Mgf (deal ρ) (fun d => loads ρ ((d.heldBy i).share S i - 0)) ρ.evenA ρ.evenB μ₀ (.ofReal (1 + 1 / 10 ^ 7 : ℚ)) := by
  obtain ⟨e, -, a1, D1, ab⟩ := rows_even ρ h
  have hv := rows_var ρ (List.mem_of_mem_drop h)
  obtain ⟨U, hU⟩ := share_even e D1 hS i
  refine mgf_of_tilt (v₁ := 7.2 ^ 2) (v₂ := 1.475 ^ 2) hv (by norm_num) (by norm_num) hμ fun u => ?_
  simp only [hU, sub_zero]
  rw [mean_deal_piece U fun x => .ofReal (exp (∑ i, (-two ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) (128 * μ₀ / ρ.var₂ : ℚ) i *
    ((co x i : ℝ) / ρ.D) ^ 2 + u i * ((co x i : ℝ) / ρ.D)))), a1, D1]
  have m1 : 2 * (128 * μ₀ / ρ.var₁) * 7.2 ^ 2 ≤ 3 / 5 :=
    le_trans (le_of_eq (by unfold Row.evenA; ring)) ((mul_le_mul_of_nonneg_left ab hμ).trans hb)
  have m2 : 2 * (128 * μ₀ / ρ.var₂) * 1.475 ^ 2 ≤ 3 / 5 := le_trans (le_of_eq (by unfold Row.evenB; ring)) hb
  have m1 : 2 * ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) * 7.2 ^ 2 ≤ 3 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 m1; push_cast at this ⊢; norm_num at this ⊢; linarith
  have m2 : 2 * ((128 * μ₀ / ρ.var₂ : ℚ) : ℝ) * 1.475 ^ 2 ≤ 3 / 5 := by
    have := (Rat.cast_le (K := ℝ)).2 m2; push_cast at this ⊢; norm_num at this ⊢; linarith
  have t := tilt_wide (a := 1) (w := 1) (e := 1.16) (μ := two ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) (128 * μ₀ / ρ.var₂ : ℚ)) one_pos
    (by norm_num) (fun i => by
      unfold two; split_ifs
      exacts [Rat.cast_nonneg.2 (div_nonneg (by positivity) hv.1.le), Rat.cast_nonneg.2 (div_nonneg (by positivity) hv.2.le)])
    (fun i => by unfold width two; split_ifs <;> nlinarith)
  have c : ENNReal.ofReal (1 + Gauss.delta 1.16) ^ 2816 ≤ .ofReal (1 + 1 / 10 ^ 7 : ℚ) := by
    have d0 := Gauss.delta_nonneg 1.16
    have d1 : Gauss.delta 1.16 ≤ (2 : ℝ) ^ (-((36 : ℕ) : ℝ)) := by
      have h1 := Gauss.pi_sq_gt
      have h2 := Real.log_two_lt_d9
      apply Gauss.delta_le_rpow (by norm_num) <;> push_cast <;> nlinarith
    rw [rpow_neg (by norm_num), rpow_natCast] at d1
    rw [← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) ((add_comm _ _).trans_le (add_one_le_exp _)) _).trans ?_)
    rw [← exp_nat_mul]
    refine (exp_bound_div_one_sub_of_interval (by positivity) (by push_cast; linarith)).trans ?_
    rw [div_le_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith
  have t := t.mono c u
  simp only [one_mul, one_pow, Nat.cast_one, div_one, Rat.cast_one] at t ⊢
  convert t using 4 with i
  unfold width two
  split_ifs <;> push_cast <;> rfl

/-- At `T = N`, for all `μ₀` with `μ₀ b ≤ 3/2`. -/
theorem mgf_even_wide (h : ρ ∈ rows.drop 8) {μ₀ : ℚ} (hμ : 0 ≤ μ₀) (hb : μ₀ * ρ.evenB ≤ 3 / 2) {S : Finset (Party ρ)} (hS : #S = ρ.T)
    (i : Party ρ) : Mgf (deal ρ) (fun d => loads ρ ((d.heldBy i).share S i - 0)) ρ.evenA ρ.evenB μ₀ (.ofReal (1 + 1 / 10 ^ 3 : ℚ)) := by
  obtain ⟨e, -, a1, D1, ab⟩ := rows_even ρ h
  have hv := rows_var ρ (List.mem_of_mem_drop h)
  obtain ⟨U, hU⟩ := share_even e D1 hS i
  refine mgf_of_tilt (v₁ := 7.2 ^ 2) (v₂ := 1.475 ^ 2) hv (by norm_num) (by norm_num) hμ fun u => ?_
  simp only [hU, sub_zero]
  rw [mean_deal_piece U fun x => .ofReal (exp (∑ i, (-two ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) (128 * μ₀ / ρ.var₂ : ℚ) i *
    ((co x i : ℝ) / ρ.D) ^ 2 + u i * ((co x i : ℝ) / ρ.D)))), a1, D1]
  have m1 : 2 * (128 * μ₀ / ρ.var₁) * 7.2 ^ 2 ≤ 3 / 2 :=
    le_trans (le_of_eq (by unfold Row.evenA; ring)) ((mul_le_mul_of_nonneg_left ab hμ).trans hb)
  have m2 : 2 * (128 * μ₀ / ρ.var₂) * 1.475 ^ 2 ≤ 3 / 2 := le_trans (le_of_eq (by unfold Row.evenB; ring)) hb
  have m1 : 2 * ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) * 7.2 ^ 2 ≤ 3 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 m1; push_cast at this ⊢; norm_num at this ⊢; linarith
  have m2 : 2 * ((128 * μ₀ / ρ.var₂ : ℚ) : ℝ) * 1.475 ^ 2 ≤ 3 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 m2; push_cast at this ⊢; norm_num at this ⊢; linarith
  have t := tilt_wide (a := 1) (w := 1) (e := 0.93) (μ := two ((128 * μ₀ / ρ.var₁ : ℚ) : ℝ) (128 * μ₀ / ρ.var₂ : ℚ)) one_pos
    (by norm_num) (fun i => by
      unfold two; split_ifs
      exacts [Rat.cast_nonneg.2 (div_nonneg (by positivity) hv.1.le), Rat.cast_nonneg.2 (div_nonneg (by positivity) hv.2.le)])
    (fun i => by unfold width two; split_ifs <;> nlinarith)
  have c : ENNReal.ofReal (1 + Gauss.delta 0.93) ^ 2816 ≤ .ofReal (1 + 1 / 10 ^ 3 : ℚ) := by
    have d0 := Gauss.delta_nonneg 0.93
    have d1 : Gauss.delta 0.93 ≤ (2 : ℝ) ^ (-((23 : ℕ) : ℝ)) := by
      have h1 := Gauss.pi_sq_gt
      have h2 := Real.log_two_lt_d9
      apply Gauss.delta_le_rpow (by norm_num) <;> push_cast <;> nlinarith
    rw [rpow_neg (by norm_num), rpow_natCast] at d1
    rw [← ENNReal.ofReal_pow (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by linarith) ((add_comm _ _).trans_le (add_one_le_exp _)) _).trans ?_)
    rw [← exp_nat_mul]
    refine (exp_bound_div_one_sub_of_interval (by positivity) (by push_cast; linarith)).trans ?_
    rw [div_le_iff₀ (by push_cast; linarith)]
    push_cast
    nlinarith
  have t := t.mono c u
  simp only [one_mul, one_pow, Nat.cast_one, div_one, Rat.cast_one] at t ⊢
  convert t using 4 with i
  unfold width two
  split_ifs <;> push_cast <;> rfl
end Glaze.Game.Rate
