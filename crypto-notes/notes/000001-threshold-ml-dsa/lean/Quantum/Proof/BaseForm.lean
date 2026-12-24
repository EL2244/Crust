import Quantum.Statement.Model
/-! # Vectors, Born's rule and the inequalities of squared norms

Each proof of a rule reads a tree as a sum of squared norms, so these facts come first. -/
noncomputable section
namespace Quantum
open Classical Common Matrix
open scoped ENNReal
variable {S : Regs} {ι : Type}

/-! ## Sums of squares -/
/-- Minkowski's inequality for finite sums of reals. -/
theorem sqrt_sum_add_sq_le (s : Finset ι) (a b : ι → ℝ) :
    √(∑ i ∈ s, (a i + b i) ^ 2) ≤ √(∑ i ∈ s, a i ^ 2) + √(∑ i ∈ s, b i ^ 2) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have cs := Real.sum_mul_le_sqrt_mul_sqrt s a b
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e : ∑ i ∈ s, (a i + b i) ^ 2 = ∑ i ∈ s, a i ^ 2 + 2 * ∑ i ∈ s, a i * b i + ∑ i ∈ s, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  nlinarith
/-- The form that an induction over branches takes: squares x i bounded by sums of two roots. -/
theorem sqrt_sum_le_of_sqrt_le (s : Finset ι) (x a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, √(x i) ≤ √(a i) + √(b i)) : √(∑ i ∈ s, x i) ≤ √(∑ i ∈ s, a i) + √(∑ i ∈ s, b i) := by
  have k := sqrt_sum_add_sq_le s (fun i => √(a i)) fun i => √(b i)
  rw [Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi), Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi)] at k
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => ?_)) k
  exact (Real.sqrt_le_iff.1 (h i hi)).2
/-- Cauchy and Schwarz, for roots of two families. -/
theorem sum_sqrt_mul_le (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, √(a i * b i) ≤ √((∑ i ∈ s, a i) * ∑ i ∈ s, b i) := by
  have k := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => √(a i)) fun i => √(b i)
  rw [Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi), Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hb i hi),
    ← Real.sqrt_mul (Finset.sum_nonneg ha)] at k
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => Real.sqrt_mul (ha i hi) _)) k

/-! ## The squared norm -/
theorem mass_nonneg (ψ : S.Basis → ℂ) : 0 ≤ mass ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
@[simp] theorem mass_zero : mass (0 : S.Basis → ℂ) = 0 := by simp [mass]
theorem mass_eq_zero {ψ : S.Basis → ℂ} : mass ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => funext fun z => ?_, fun h => h ▸ mass_zero⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h z (Finset.mem_univ _)
  simpa using this
theorem mass_pos {ψ : S.Basis → ℂ} : 0 < mass ψ ↔ ψ ≠ 0 :=
  ⟨fun h e => h.ne' (mass_eq_zero.2 e), fun h => (mass_nonneg ψ).lt_of_ne' fun e => h (mass_eq_zero.1 e)⟩
theorem mass_smul (c : ℂ) (ψ : S.Basis → ℂ) : mass (c • ψ) = ‖c‖ ^ 2 * mass ψ := by
  simp [mass, Finset.mul_sum, mul_pow]
@[simp] theorem mass_neg (ψ : S.Basis → ℂ) : mass (-ψ) = mass ψ := by simp [mass]
theorem mass_sub_comm (ψ φ : S.Basis → ℂ) : mass (ψ - φ) = mass (φ - ψ) := by rw [← mass_neg, neg_sub]
theorem mass_eq_dot (ψ : S.Basis → ℂ) : (mass ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  simp only [mass, dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl
theorem mass_mulVec (M : Matrix S.Basis S.Basis ℂ) (ψ : S.Basis → ℂ) : (mass (M *ᵥ ψ) : ℂ) = star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ) := by
  rw [mass_eq_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
/-- An operation that keeps the norm splits the mass over its outcomes. -/
theorem sum_mass_op [Fintype ι] {op : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (ψ : S.Basis → ℂ) :
    ∑ i, mass (op i *ᵥ ψ) = mass ψ := by
  have : ((∑ i, mass (op i *ᵥ ψ) : ℝ) : ℂ) = mass ψ := by
    rw [Complex.ofReal_sum, Finset.sum_congr rfl fun i _ => mass_mulVec (op i) ψ, ← dotProduct_sum, ← sum_mulVec, h,
      one_mulVec, mass_eq_dot]
  exact_mod_cast this
theorem mass_op_le [Fintype ι] {op : ι → Matrix S.Basis S.Basis ℂ} (h : ∑ i, (op i)ᴴ * op i = 1) (ψ : S.Basis → ℂ) (i : ι) :
    mass (op i *ᵥ ψ) ≤ mass ψ :=
  sum_mass_op h ψ ▸ Finset.single_le_sum (f := fun i => mass (op i *ᵥ ψ)) (fun _ _ => mass_nonneg _) (Finset.mem_univ i)
/-- Minkowski's inequality for two vectors. -/
theorem sqrt_mass_add_le (ψ φ : S.Basis → ℂ) : √(mass (ψ + φ)) ≤ √(mass ψ) + √(mass φ) :=
  le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2))
    (sqrt_sum_add_sq_le Finset.univ (fun z => ‖ψ z‖) fun z => ‖φ z‖)
theorem sqrt_mass_sub_le (ψ φ : S.Basis → ℂ) : √(mass (ψ - φ)) ≤ √(mass ψ) + √(mass φ) := by
  simpa [sub_eq_add_neg] using sqrt_mass_add_le ψ (-φ)
/-- The triangle inequality for the distance. -/
theorem sqrt_mass_triangle (ψ χ φ : S.Basis → ℂ) : √(mass (ψ - φ)) ≤ √(mass (ψ - χ)) + √(mass (χ - φ)) := by
  simpa using sqrt_mass_add_le (ψ - χ) (χ - φ)
theorem sqrt_mass_le_add (ψ φ : S.Basis → ℂ) : √(mass ψ) ≤ √(mass φ) + √(mass (ψ - φ)) := by
  simpa using sqrt_mass_add_le φ (ψ - φ)
/-- Minkowski's inequality over finitely many branches. -/
theorem sqrt_sum_mass_add_le (s : Finset ι) (ψ φ : ι → S.Basis → ℂ) :
    √(∑ i ∈ s, mass (ψ i + φ i)) ≤ √(∑ i ∈ s, mass (ψ i)) + √(∑ i ∈ s, mass (φ i)) :=
  sqrt_sum_le_of_sqrt_le s _ _ _ (fun _ _ => mass_nonneg _) (fun _ _ => mass_nonneg _) fun _ _ => sqrt_mass_add_le _ _
/-- Cauchy and Schwarz for the inner product. -/
theorem norm_dot_le (ψ φ : S.Basis → ℂ) : ‖star ψ ⬝ᵥ φ‖ ≤ √(mass ψ) * √(mass φ) := by
  refine le_trans (norm_sum_le _ _) (le_trans (le_of_eq ?_) (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z => ‖ψ z‖) fun z => ‖φ z‖))
  exact Finset.sum_congr rfl fun z _ => by simp
theorem mass_add (ψ φ : S.Basis → ℂ) : mass (ψ + φ) = mass ψ + 2 * (star ψ ⬝ᵥ φ).re + mass φ := by
  simp only [mass, dotProduct, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, RCLike.star_def,
    Complex.conj_re, Complex.conj_im]
  ring
/-- The parallelogram law. -/
theorem mass_parallelogram (ψ φ : S.Basis → ℂ) : mass (ψ + φ) + mass (ψ - φ) = 2 * mass ψ + 2 * mass φ := by
  rw [sub_eq_add_neg, mass_add, mass_add, mass_neg, dotProduct_neg, Complex.neg_re]; ring
/-- The linear form of Minkowski's inequality, which means over tables keep. -/
theorem mass_add_le (ψ φ : S.Basis → ℂ) {t : ℝ} (ht : 0 < t) : mass (ψ + φ) ≤ (1 + t) * mass ψ + (1 + 1 / t) * mass φ := by
  have h := (Real.sqrt_le_iff.1 (sqrt_mass_add_le ψ φ)).2
  have a := Real.sq_sqrt (mass_nonneg ψ); have b := Real.sq_sqrt (mass_nonneg φ)
  generalize √(mass ψ) = x at *; generalize √(mass φ) = y at *
  have k : 2 * x * y ≤ t * x ^ 2 + 1 / t * y ^ 2 := by
    have : t * x ^ 2 + 1 / t * y ^ 2 - 2 * x * y = (t * x - y) ^ 2 / t := by field_simp; ring
    have : 0 ≤ (t * x - y) ^ 2 / t := by positivity
    linarith
  rw [← a, ← b]; nlinarith

/-! ## Layers -/
/-- The map of basis states behind shift. -/
def shiftPerm (l : Finset (Fin S.K)) (v : S.X → S.V) : Equiv.Perm S.Basis where
  toFun z := (z.1, fun i => if i ∈ l then z.2.1 i - v (z.1 i) else z.2.1 i, z.2.2)
  invFun z := (z.1, fun i => if i ∈ l then z.2.1 i + v (z.1 i) else z.2.1 i, z.2.2)
  left_inv z := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    by_cases h : i ∈ l <;> simp [h]
  right_inv z := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    by_cases h : i ∈ l <;> simp [h]
variable (l : Finset (Fin S.K)) (v : S.X → S.V)
theorem shift_eq (ψ : S.Basis → ℂ) : shift l v ψ = ψ ∘ shiftPerm l v := rfl
@[simp] theorem mass_shift (ψ : S.Basis → ℂ) : mass (shift l v ψ) = mass ψ :=
  Equiv.sum_comp (shiftPerm l v) fun z => ‖ψ z‖ ^ 2
@[simp] theorem shift_zero : shift l v 0 = 0 := rfl
theorem shift_add (ψ φ : S.Basis → ℂ) : shift l v (ψ + φ) = shift l v ψ + shift l v φ := rfl
theorem shift_sub (ψ φ : S.Basis → ℂ) : shift l v (ψ - φ) = shift l v ψ - shift l v φ := rfl
theorem shift_smul (c : ℂ) (ψ : S.Basis → ℂ) : shift l v (c • ψ) = c • shift l v ψ := rfl
theorem shift_sum (s : Finset ι) (ψ : ι → S.Basis → ℂ) : shift l v (∑ i ∈ s, ψ i) = ∑ i ∈ s, shift l v (ψ i) := by
  funext z; simp [shift, Finset.sum_apply]
theorem shift_injective : Function.Injective (shift l v) := fun _ _ h => funext fun z => by
  have := congrFun h ((shiftPerm l v).symm z)
  simpa [shift_eq] using this
theorem shift_eq_zero {ψ : S.Basis → ℂ} : shift l v ψ = 0 ↔ ψ = 0 :=
  ⟨fun h => shift_injective l v (h.trans (shift_zero l v).symm), fun h => by rw [h]; rfl⟩
theorem dot_shift (ψ φ : S.Basis → ℂ) : star (shift l v ψ) ⬝ᵥ shift l v φ = star ψ ⬝ᵥ φ :=
  Equiv.sum_comp (shiftPerm l v) fun z => star (ψ z) * φ z
/-- Two layers agree on the basis states whose listed slots hold inputs with equal values. -/
theorem shift_apply_congr {v' : S.X → S.V} (ψ : S.Basis → ℂ) {z : S.Basis} (h : ∀ i ∈ l, v (z.1 i) = v' (z.1 i)) :
    shift l v ψ z = shift l v' ψ z := by
  unfold shift; congr 3; funext i
  by_cases hi : i ∈ l <;> simp [hi, h i]

/-! ## Born's rule -/
variable {m : ℕ} {op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ} {ψ : S.Basis → ℂ}
theorem born_apply (h : ∑ i, (op i)ᴴ * op i = 1) (hψ : ψ ≠ 0) (o : Fin (m + 1)) :
    born op ψ o = .ofReal (mass (op o *ᵥ ψ) / mass ψ) := by
  have hp := mass_pos.2 hψ
  have e : ∑ o, ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => div_nonneg (mass_nonneg _) hp.le, ← Finset.sum_div, sum_mass_op h,
      div_self hp.ne', ENNReal.ofReal_one]
  simp only [born, dif_pos e, PMF.ofFintype_apply]
theorem born_zero (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) : born op 0 = PMF.pure 0 := by
  simp [born]
/-- The form that holds at every vector, zero included. -/
theorem born_mul_mass (h : ∑ i, (op i)ᴴ * op i = 1) (ψ : S.Basis → ℂ) (o : Fin (m + 1)) :
    born op ψ o * .ofReal (mass ψ) = .ofReal (mass (op o *ᵥ ψ)) := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  · have hp := mass_pos.2 hψ
    rw [born_apply h hψ, ← ENNReal.ofReal_mul (div_nonneg (mass_nonneg _) hp.le), div_mul_cancel₀ _ hp.ne']
theorem mem_support_born (h : ∑ i, (op i)ᴴ * op i = 1) (hψ : ψ ≠ 0) (o : Fin (m + 1)) :
    o ∈ (born op ψ).support ↔ op o *ᵥ ψ ≠ 0 := by
  have hp := mass_pos.2 hψ
  rw [PMF.mem_support_iff, born_apply h hψ, Ne, ENNReal.ofReal_eq_zero, not_le, div_pos_iff_of_pos_right hp, mass_pos]
/-- Born's law does not read the scale of the vector. -/
theorem born_smul (op : Fin (m + 1) → Matrix S.Basis S.Basis ℂ) {c : ℂ} (hc : c ≠ 0) (ψ : S.Basis → ℂ) :
    born op (c • ψ) = born op ψ := by
  have hn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  have e : (fun o => ENNReal.ofReal (mass (op o *ᵥ (c • ψ)) / mass (c • ψ))) =
      fun o => ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ) := by
    funext o; rw [mulVec_smul, mass_smul, mass_smul, mul_div_mul_left _ _ hn]
  simp only [born, e]

/-! ## Means over a law -/
/-- The square of a sum in linear form. Means keep this form, and sqrt_le_of_linear returns to roots. -/
theorem sq_add_le_linear {x y t : ℝ} (ht : 0 < t) : (x + y) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 := by
  have : (1 + t) * x ^ 2 + (1 + 1 / t) * y ^ 2 - (x + y) ^ 2 = (t * x - y) ^ 2 / t := by field_simp; ring
  have : 0 ≤ (t * x - y) ^ 2 / t := by positivity
  linarith
/-- A bound in linear form for all t gives the root form. -/
theorem sqrt_le_of_linear {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ t, 0 < t → x ≤ (1 + t) * a + (1 + 1 / t) * b) :
    √x ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, le_of_forall_pos_le_add fun ε hε => ?_⟩
  have a2 := Real.sq_sqrt ha; have b2 := Real.sq_sqrt hb
  have u0 := Real.sqrt_nonneg a; have w0 := Real.sqrt_nonneg b
  generalize √a = u at *; generalize √b = w at *
  subst a2 b2
  rcases u0.eq_or_lt with hu | hu
  · subst hu
    have := h ((w ^ 2 + 1) / ε) (by positivity)
    have k : 1 / ((w ^ 2 + 1) / ε) * w ^ 2 ≤ ε := by
      rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  rcases w0.eq_or_lt with hw | hw
  · subst hw
    have := h (ε / (u ^ 2 + 1)) (by positivity)
    have k : ε / (u ^ 2 + 1) * u ^ 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have := h (w / u) (by positivity)
  have e : (1 + w / u) * u ^ 2 + (1 + 1 / (w / u)) * w ^ 2 = (u + w) ^ 2 := by field_simp; ring
  linarith
/-- The root form gives the linear form. -/
theorem linear_of_sqrt_le {x a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (h : √x ≤ √a + √b) :
    x ≤ (1 + t) * a + (1 + 1 / t) * b := by
  have := (Real.sqrt_le_iff.1 h).2.trans (sq_add_le_linear ht)
  rwa [Real.sq_sqrt ha, Real.sq_sqrt hb] at this
/-- Minkowski's inequality for weights w and summable families. -/
theorem sqrt_tsum_le (w x a b : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sx : Summable fun i => w i * x i) (sa : Summable fun i => w i * a i) (sb : Summable fun i => w i * b i)
    (h : ∀ i, w i ≠ 0 → √(x i) ≤ √(a i) + √(b i)) :
    √(∑' i, w i * x i) ≤ √(∑' i, w i * a i) + √(∑' i, w i * b i) := by
  refine sqrt_le_of_linear (tsum_nonneg fun i => mul_nonneg (hw i) (ha i)) (tsum_nonneg fun i => mul_nonneg (hw i) (hb i))
    fun t ht => ?_
  rw [← tsum_mul_left, ← tsum_mul_left, ← (sa.mul_left _).tsum_add (sb.mul_left _)]
  refine sx.tsum_le_tsum (fun i => ?_) ((sa.mul_left _).add (sb.mul_left _))
  by_cases hi : w i = 0
  · simp [hi]
  · nlinarith [mul_le_mul_of_nonneg_left (linear_of_sqrt_le (ha i) (hb i) ht (h i hi)) (hw i)]
/-- A bounded family is summable against a law. -/
theorem summable_pmf {β : Type} (p : PMF β) {x : β → ℝ} {c : ℝ} (h0 : ∀ b ∈ p.support, 0 ≤ x b) (h : ∀ b ∈ p.support, x b ≤ c) :
    Summable fun b => (p b).toReal * x b := by
  refine Summable.of_nonneg_of_le (fun b => ?_) (fun b => ?_)
    ((ENNReal.summable_toReal (p.tsum_coe ▸ ENNReal.one_ne_top)).mul_right c)
  all_goals by_cases hb : p b = 0
  · simp [hb]
  · exact mul_nonneg ENNReal.toReal_nonneg (h0 b hb)
  · simp [hb]
  · exact mul_le_mul_of_nonneg_left (h b hb) ENNReal.toReal_nonneg
theorem tsum_pmf_toReal {β : Type} (p : PMF β) : ∑' b, (p b).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
/-- Minkowski's inequality against a law, for families bounded on its support. -/
theorem sqrt_tsum_pmf_le {β : Type} (p : PMF β) (x a b : β → ℝ) {c : ℝ}
    (hx : ∀ i ∈ p.support, 0 ≤ x i ∧ x i ≤ c) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha' : ∀ i ∈ p.support, a i ≤ c) (hb' : ∀ i ∈ p.support, b i ≤ c) (h : ∀ i ∈ p.support, √(x i) ≤ √(a i) + √(b i)) :
    √(∑' i, (p i).toReal * x i) ≤ √(∑' i, (p i).toReal * a i) + √(∑' i, (p i).toReal * b i) :=
  sqrt_tsum_le _ x a b (fun _ => ENNReal.toReal_nonneg) ha hb (summable_pmf p (fun i hi => (hx i hi).1) fun i hi => (hx i hi).2)
    (summable_pmf p (fun i _ => ha i) ha') (summable_pmf p (fun i _ => hb i) hb')
    fun i hi => h i fun e => hi (by rw [e]; rfl)
/-- Minkowski's inequality in extended reals, for any weights. -/
theorem tsum_sq_add_le (w a b : ι → ℝ≥0∞) :
    (∑' i, w i * (a i + b i) ^ 2) ^ (1 / 2 : ℝ) ≤ (∑' i, w i * a i ^ 2) ^ (1 / 2 : ℝ) + (∑' i, w i * b i ^ 2) ^ (1 / 2 : ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have e (f : ι → ℝ≥0∞) : ∑' i, w i * f i ^ 2 =
      ∫⁻ i, f i ^ (2 : ℝ) ∂MeasureTheory.Measure.sum fun i => w i • MeasureTheory.Measure.dirac i := by
    simp [MeasureTheory.lintegral_sum_measure, MeasureTheory.lintegral_dirac' _ measurable_from_top]
  rw [e (fun i => a i + b i), e, e]
  exact ENNReal.lintegral_Lp_add_le measurable_from_top.aemeasurable measurable_from_top.aemeasurable one_le_two
/-- Cauchy and Schwarz in extended reals, for any weights. -/
theorem tsum_mul_le_sqrt (w a b : ι → ℝ≥0∞) :
    ∑' i, w i * (a i * b i) ≤ (∑' i, w i * a i ^ 2) ^ (1 / 2 : ℝ) * (∑' i, w i * b i ^ 2) ^ (1 / 2 : ℝ) := by
  let _ : MeasurableSpace ι := ⊤
  have e (f : ι → ℝ≥0∞) : ∑' i, w i * f i =
      ∫⁻ i, f i ∂MeasureTheory.Measure.sum fun i => w i • MeasureTheory.Measure.dirac i := by
    simp [MeasureTheory.lintegral_sum_measure, MeasureTheory.lintegral_dirac' _ measurable_from_top]
  rw [e, e, e]
  have k := ENNReal.lintegral_mul_le_Lp_mul_Lq (MeasureTheory.Measure.sum fun i => w i • MeasureTheory.Measure.dirac i)
    Real.HolderConjugate.two_two (f := a) (g := b) measurable_from_top.aemeasurable measurable_from_top.aemeasurable
  simpa only [Pi.mul_apply, ENNReal.rpow_two] using k
end Quantum
