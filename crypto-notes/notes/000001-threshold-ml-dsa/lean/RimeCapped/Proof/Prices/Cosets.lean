import RimeCapped.Statement.Lemmas
import Common.Smoothing.Proof.Image
import RimeCapped.Proof.BasicsGrid
/-! # Gaussian sums over cosets, for a good matrix and diagonal variances -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Real Common Row
open Smoothing (join barA epsM dualVar cosetSum Ix)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {I : Places ρ.m} {V : Centre}

/-- The normal density at x with the diagonal covariance V. -/
def bell (V x : Centre) : ℝ := (∏ i, dens (V.1 i) (x.1 i)) * ∏ p, dens (V.2 p) (x.2 p)
/-- The diagonal of Σ(I) - e diag(V₁, V_B). -/
def lowered (e : ℝ) (I : Places ρ.m) : Centre := (fun _ => (1 - e) * ρ.V1, fun p => var I p - e * ρ.VB)
/-- The variances V lie above ζ₁ Σ(I). -/
def Above (κ : Choice) (I : Places ρ.m) (V : Centre) : Prop := (∀ i, κ.ζ * ρ.V1 ≤ V.1 i) ∧ ∀ p, κ.ζ * var I p ≤ V.2 p
/-- All variances are positive. -/
def Positive (V : Centre) : Prop := (∀ i, 0 < V.1 i) ∧ ∀ p, 0 < V.2 p
/-- The sum of the density with centre u over the coset of w. -/
def cosetReal (A : Mat) (V u : Centre) (w : Vec 6 Fq) : ℝ := ∑' y : Pair, if image A y = w then bell V (cast y - u) else 0

theorem bell_nonneg (V x : Centre) : 0 ≤ bell V x :=
  mul_nonneg (prod_nonneg fun _ _ => dens_nonneg _ _) (prod_nonneg fun _ _ => dens_nonneg _ _)
theorem Positive.bell_pos (h : Positive V) (x : Centre) : 0 < bell V x :=
  mul_pos (prod_pos fun i _ => dens_pos (h.1 i) _) (prod_pos fun i _ => dens_pos (h.2 i) _)
theorem density_eq_bell (I : Places ρ.m) (x : Centre) : density I x = bell (lowered 0 I) x := by
  simp [density, bell, lowered]
theorem qpow_pos : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos Smoothing.one_Qr_pos _

theorem Fit.var_pos (F : Fit ρ κ) (I : Places ρ.m) (p : Place) : 0 < var I p := by
  obtain ⟨-, h1, h2⟩ := F.variances
  unfold var; split_ifs <;> linarith
theorem Fit.le_var (F : Fit ρ κ) (I : Places ρ.m) (p : Place) : ρ.VB ≤ var I p := by
  obtain ⟨-, h1, h2⟩ := F.variances
  unfold var; split_ifs <;> linarith
theorem Fit.var_le (F : Fit ρ κ) (I : Places ρ.m) (p : Place) : var I p ≤ ρ.VA := by
  obtain ⟨-, h1, h2⟩ := F.variances
  unfold var; split_ifs <;> linarith
theorem Fit.eps_lt_one (F : Fit ρ κ) : κ.ε < 1 := F.smoothing.2.1.2.trans_lt (by norm_num)
theorem Fit.one_le_e1 (F : Fit ρ κ) : 1 ≤ κ.e1 := by
  have := F.eps_lt_one; have := F.smoothing.2.1.1
  rw [Choice.e1, le_div_iff₀ (by linarith)]; linarith
theorem Above.positive (F : Fit ρ κ) (h : Above κ I V) : Positive V :=
  ⟨fun i => (mul_pos F.smoothing.1.1 F.variances.1).trans_le (h.1 i),
    fun p => (mul_pos F.smoothing.1.1 (F.var_pos I p)).trans_le (h.2 p)⟩
/-- The lowered variances lie above ζ₁ Σ(I) for each share from 0 to η, and so do larger ones. -/
theorem Fit.above (F : Fit ρ κ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (I : Places ρ.m) : Above κ I (lowered e I) := by
  obtain ⟨⟨z0, z1, z2⟩, -⟩ := F.smoothing
  refine ⟨fun _ => mul_le_mul_of_nonneg_right (by linarith) F.variances.1.le, fun p => ?_⟩
  have := F.le_var I p; have := F.var_pos I p
  show _ ≤ var I p - e * ρ.VB
  nlinarith [mul_le_mul_of_nonneg_left (F.le_var I p) h0]
theorem Fit.above_zero (F : Fit ρ κ) (I : Places ρ.m) : Above κ I (lowered 0 I) := F.above le_rfl F.shares.2.2.1 I
theorem Above.mono (h : Above κ I V) {V' : Centre} (h1 : ∀ i, V.1 i ≤ V'.1 i) (h2 : ∀ p, V.2 p ≤ V'.2 p) : Above κ I V' :=
  ⟨fun i => (h.1 i).trans (h1 i), fun p => (h.2 p).trans (h2 p)⟩
/-- The lowered coarse variance at all places lies above ζ₁ Σ(I) for each set I. -/
theorem Fit.above_coarse (F : Fit ρ κ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (I : Places ρ.m) :
    Above κ I (fun _ => (1 - e) * ρ.V1, fun _ => ρ.VA - e * ρ.VB) :=
  (F.above h0 h1 I).mono (fun _ => le_rfl) fun p => sub_le_sub_right (F.var_le I p) _

theorem Positive.joined (h : Positive V) (i : Ix) : 0 < join V i := by rcases i with i | i; exacts [h.1 _, h.2 _]
theorem bell_eq (V u : Centre) (y : Pair) : bell V (cast y - u) = Smoothing.wt (join V) (join u) (join y) := by
  rw [Smoothing.wt, Fintype.prod_sum_type, bell, ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp]
  rfl
theorem image_iff (A : Mat) (x : Pair) (w : Vec 6 Fq) :
    image A x = w ↔ Matrix.mulVec (barA A) (Smoothing.red (join x)) = fun c => w (finProdFinEquiv c) :=
  ⟨fun h => funext fun c => by rw [Smoothing.barA_join, h], fun h => funext fun c => by
    obtain ⟨c, rfl⟩ := finProdFinEquiv.surjective c
    rw [← Smoothing.barA_join, h]⟩
theorem cosetReal_eq (A : Mat) (V u : Centre) (w : Vec 6 Fq) :
    cosetReal A V u w = cosetSum (barA A) (join V) (join u) fun c => w (finProdFinEquiv c) := by
  unfold cosetReal cosetSum
  rw [← (join (S := ℤ)).tsum_eq]
  refine tsum_congr fun x => ?_
  by_cases h : image A x = w
  · rw [if_pos h, if_pos ((image_iff A x w).1 h), bell_eq]; rfl
  · rw [if_neg h, if_neg fun g => h ((image_iff A x w).2 g)]
/-- The dual sum falls as the variances rise. -/
theorem Good.eps_le (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) : epsM (barA A) (fun i => dualVar (join V i)) ≤ κ.ε := by
  refine (Smoothing.epsM_mono _ (fun i => Smoothing.dualVar_pos ((h.positive F).joined i)) ?_).trans (G I)
  rintro (i | i)
  · exact Smoothing.dualVar_anti (mul_pos F.smoothing.1.1 F.variances.1) (h.1 _)
  · exact Smoothing.dualVar_anti (mul_pos F.smoothing.1.1 (F.var_pos I _)) (h.2 _)

/-- **The coset bound.** Each coset has the mass q^-1536 within the relative error ε₁, at any centre. -/
theorem coset_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    |(q : ℝ) ^ 1536 * cosetReal A V u w - 1| ≤ κ.ε := by
  have := Smoothing.coset_bound (barA A) (h.positive F).joined (join u) fun c => w (finProdFinEquiv c)
  rw [Smoothing.card_rows, ← cosetReal_eq] at this
  exact this.trans (G.eps_le F h)
theorem cosetReal_le (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    cosetReal A V u w ≤ (1 + κ.ε) / q ^ 1536 := by
  rw [le_div_iff₀ qpow_pos, mul_comm, add_comm]; exact sub_le_iff_le_add.1 (abs_le.1 (coset_abs F G h u w)).2
theorem le_cosetReal (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    (1 - κ.ε) / q ^ 1536 ≤ cosetReal A V u w := by
  rw [div_le_iff₀ qpow_pos, mul_comm, sub_eq_neg_add]; exact le_sub_iff_add_le.1 (abs_le.1 (coset_abs F G h u w)).1
theorem cosetReal_pos (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) : 0 < cosetReal A V u w :=
  (div_pos (sub_pos.2 F.eps_lt_one) qpow_pos).trans_le (le_cosetReal F G h u w)
/-- Two coset sums lie within the factor e₁, whatever their variances, centres and cosets. -/
theorem cosetReal_ratio (F : Fit ρ κ) (G : Good ρ κ A) {I' : Places ρ.m} {V' : Centre} (h : Above κ I V) (h' : Above κ I' V')
    (u u' : Centre) (w w' : Vec 6 Fq) : cosetReal A V u w ≤ κ.e1 * cosetReal A V' u' w' := by
  have e0 : 0 < 1 - κ.ε := sub_pos.2 F.eps_lt_one
  refine (cosetReal_le F G h u w).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (le_cosetReal F G h' u' w') (zero_le_one.trans F.one_le_e1)))
  rw [Choice.e1, div_mul_div_comm, mul_comm (1 + κ.ε), mul_div_mul_left _ _ e0.ne']

theorem Positive.summable (h : Positive V) (u : Centre) : Summable fun y : Pair => bell V (cast y - u) := by
  simp only [bell_eq]
  exact (Smoothing.summable_wt h.joined (join u)).comp_injective (join (S := ℤ)).injective
theorem Positive.summable_ite (h : Positive V) (u : Centre) (E : Pair → Prop) [DecidablePred E] :
    Summable fun y : Pair => if E y then bell V (cast y - u) else 0 :=
  (h.summable u).of_nonneg_of_le (fun y => by split_ifs; exacts [bell_nonneg _ _, le_rfl])
    fun y => by split_ifs; exacts [le_rfl, bell_nonneg _ _]
/-- The coset sum in ℝ≥0∞. -/
theorem Positive.tsum_coset (h : Positive V) (A : Mat) (u : Centre) (w : Vec 6 Fq) :
    ∑' y : Pair, (if image A y = w then ENNReal.ofReal (bell V (cast y - u)) else 0) = .ofReal (cosetReal A V u w) := by
  rw [cosetReal, ENNReal.ofReal_tsum_of_nonneg (fun y => by split_ifs; exacts [bell_nonneg _ _, le_rfl]) (h.summable_ite u _)]
  exact tsum_congr fun y => by split_ifs <;> simp
theorem tsum_coset_le (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    ∑' y : Pair, (if image A y = w then ENNReal.ofReal (bell V (cast y - u)) else 0) ≤ .ofReal ((1 + κ.ε) / q ^ 1536) :=
  ((h.positive F).tsum_coset A u w).trans_le (ENNReal.ofReal_le_ofReal (cosetReal_le F G h u w))
theorem le_tsum_coset (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    .ofReal ((1 - κ.ε) / q ^ 1536) ≤ ∑' y : Pair, if image A y = w then ENNReal.ofReal (bell V (cast y - u)) else 0 :=
  (ENNReal.ofReal_le_ofReal (le_cosetReal F G h u w)).trans_eq ((h.positive F).tsum_coset A u w).symm

/-- A product of sums over ℤ, on some of the coordinates, lies within the dual sum of 1. -/
theorem prod_theta_abs {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι] (M : Matrix k ι Fq) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (μ : ι → ℝ) (s : Finset ι) :
    |∏ i ∈ s, (∑' n : ℤ, dens (v i) (n - μ i)) - 1| ≤ epsM M fun i => dualVar (v i) := by
  have h1 := Smoothing.norm_prod_sub_one_le s (fun i => ((∑' n : ℤ, dens (v i) (n - μ i) : ℝ) : ℂ))
    (fun i => Smoothing.th (dualVar (v i)) 0) fun i _ => by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact Smoothing.char_sum_zero_sub (hv i) (μ i)
  rw [← Complex.ofReal_prod, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h1
  refine h1.trans (sub_le_sub_right ?_ 1)
  have one (i) := Smoothing.one_le_th_zero (Smoothing.dualVar_pos (hv i))
  refine le_trans ?_ (single_le_sum (f := fun a : k → Fq => ∏ i, Smoothing.th (dualVar (v i)) (M.transpose.mulVec a i))
    (fun a _ => prod_nonneg fun i _ => Smoothing.th_nonneg _ _) (mem_univ 0))
  simp only [Matrix.mulVec_zero, Pi.zero_apply]
  exact prod_le_prod_of_subset_of_one_le₀ (subset_univ s) (fun i _ => zero_le_one.trans (one i)) fun i _ _ => one i
/-- The normalisers of the first part multiply to 1 within ε₁. -/
theorem first_prod_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Vec 5 ℝ) :
    |∏ i, (∑' n : ℤ, dens (V.1 i) (n - u i)) - 1| ≤ κ.ε := by
  have := prod_theta_abs (barA A) (h.positive F).joined (join (u, 0)) (univ.map Function.Embedding.inl)
  rw [prod_map, ← finProdFinEquiv.symm.prod_comp] at this
  simp only [Function.Embedding.inl_apply, Smoothing.join_inl, Equiv.apply_symm_apply] at this
  exact this.trans (G.eps_le F h)
theorem hasSum_first {v : Vec 5 ℝ} (hv : ∀ i, 0 < v i) (u : Vec 5 ℝ) :
    HasSum (fun z : Vec 5 ℤ => ∏ i, dens (v i) (z i - u i)) (∏ i, ∑' n : ℤ, dens (v i) (n - u i)) :=
  Smoothing.hasSum_pi_prod (g := fun i n => dens (v i) ((n : ℝ) - u i)) (fun _ _ => dens_nonneg _ _)
    fun i => Smoothing.summable_N (hv i) _
/-- **The sum over all first parts** lies within ε₁ of 1. -/
theorem first_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Vec 5 ℝ) :
    |∑' z : Vec 5 ℤ, ∏ i, dens (V.1 i) (z i - u i) - 1| ≤ κ.ε := by
  rw [(hasSum_first (h.positive F).1 u).tsum_eq]; exact first_prod_abs F G h u
theorem Positive.tsum_bell (h : Positive V) (u : Centre) :
    ∑' y : Pair, bell V (cast y - u) = ∏ i, ∑' n : ℤ, dens (join V i) (n - join u i) := by
  simp only [bell_eq]
  rw [(join (S := ℤ)).tsum_eq (Smoothing.wt (join V) (join u))]
  exact (Smoothing.hasSum_pi_prod (g := fun i n => dens (join V i) ((n : ℝ) - join u i)) (fun _ _ => dens_nonneg _ _)
    fun i => Smoothing.summable_N (h.joined i) _).tsum_eq
/-- The sum over all pairs lies within ε₁ of 1. -/
theorem all_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) : |∑' y : Pair, bell V (cast y - u) - 1| ≤ κ.ε := by
  rw [(h.positive F).tsum_bell]
  exact (prod_theta_abs (barA A) (h.positive F).joined (join u) univ).trans (G.eps_le F h)

/-- The mass of a discrete Gaussian, written by its variance. -/
theorem gauss_sqrt_apply {v : ℝ} (hv : 0 < v) (u : ℝ) (x : ℤ) :
    gauss √v u x = .ofReal (dens v (x - u) / ∑' n : ℤ, dens v (n - u)) := by
  rw [Smoothing.gauss_eq_N (sqrt_pos.2 hv), sq_sqrt hv.le]; rfl
theorem Positive.tsum_pos (h : Positive V) (u : Centre) : 0 < ∑' y : Pair, bell V (cast y - u) :=
  (h.summable u).tsum_pos (fun _ => bell_nonneg _ _) 0 (h.bell_pos _)
theorem Positive.indep_apply (h : Positive V) (u : Centre) (y : Pair) :
    indep₂ (fun i => gauss √(V.1 i) (u.1 i)) (fun p => gauss √(V.2 p) (u.2 p)) y =
      .ofReal (bell V (cast y - u) / ∑' y : Pair, bell V (cast y - u)) := by
  have nn (v c : ℝ) (x : ℤ) : 0 ≤ dens v (x - c) / ∑' n : ℤ, dens v (n - c) :=
    div_nonneg (dens_nonneg _ _) (tsum_nonneg fun _ => dens_nonneg _ _)
  rw [Gauss.indep₂_apply, h.tsum_bell, Fintype.prod_sum_type, ← finProdFinEquiv.symm.prod_comp,
    ← finProdFinEquiv.symm.prod_comp (fun p => ∑' n : ℤ, dens (join V (.inr p)) (n - join u (.inr p)))]
  simp only [gauss_sqrt_apply (h.1 _), gauss_sqrt_apply (h.2 _), Smoothing.join_inl, Smoothing.join_inr, Equiv.apply_symm_apply]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => nn _ _ _, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => nn _ _ _,
    ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => nn _ _ _), prod_div_distrib, prod_div_distrib, div_mul_div_comm]
  rfl
/-- The mass of the discrete Gaussian on a coset that has weight. -/
theorem Positive.given_apply (h : Positive V) (u : Centre) {w : Vec 6 Fq} (hw : 0 < cosetReal A V u w) (y : Pair) :
    given (indep₂ (fun i => gauss √(V.1 i) (u.1 i)) fun p => gauss √(V.2 p) (u.2 p)) (image A · = w) y =
      if image A y = w then .ofReal (bell V (cast y - u) / cosetReal A V u w) else 0 := by
  have hT := h.tsum_pos u
  have e : (indep₂ (fun i => gauss √(V.1 i) (u.1 i)) fun p => gauss √(V.2 p) (u.2 p)).toOuterMeasure {x | image A x = w} =
      .ofReal (cosetReal A V u w / ∑' y : Pair, bell V (cast y - u)) := by
    rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos hT, ← h.tsum_coset, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases c : image A x = w
    · rw [Set.indicator_of_mem (by exact c), if_pos c, h.indep_apply, ENNReal.ofReal_div_of_pos hT, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem (by exact c), if_neg c, zero_mul]
  rw [Common.given_apply (by rw [e]; exact (ENNReal.ofReal_pos.2 (div_pos hw hT)).ne'), e]
  by_cases c : image A y = w
  · rw [if_pos c, if_pos c, h.indep_apply, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (div_pos hw hT),
      div_div_div_cancel_right₀ hT.ne']
  · rw [if_neg c, if_neg c, zero_mul]
theorem onCoset_apply (F : Fit ρ κ) (G : Good ρ κ A) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (u : Centre) (I : Places ρ.m)
    (w : Vec 6 Fq) (y : Pair) : onCoset e A u I w y =
      if image A y = w then .ofReal (bell (lowered e I) (cast y - u) / cosetReal A (lowered e I) u w) else 0 :=
  ((F.above h0 h1 I).positive F).given_apply u (cosetReal_pos F G (F.above h0 h1 I) u w) y
end RimeCapped
