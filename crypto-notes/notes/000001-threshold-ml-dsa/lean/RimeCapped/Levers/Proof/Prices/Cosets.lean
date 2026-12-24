import RimeCapped.Levers.Statement.Lemmas
import RimeCapped.Proof.Prices.Cosets
import RimeCapped.Levers.Proof.Books
/-! # Gaussian sums over cosets, for a good matrix and diagonal variances -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Real Common Levers.Row
open Smoothing (join barA epsM dualVar cosetSum Ix)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {I : ρ.Places} {V : Centre}

/-- The diagonal of Σ(I) - e diag(V₁°, V_B). -/
def lowered (e : ℝ) (I : ρ.Places) : Centre := (fun i => ρ.var1 i - e * ρ.V0, fun p => var I p - e * ρ.VB)
/-- The variances V lie above ζ₁ Σ(I). -/
def Above (κ : Choice) (I : ρ.Places) (V : Centre) : Prop := (∀ i, κ.ζ * ρ.var1 i ≤ V.1 i) ∧ ∀ p, κ.ζ * var I p ≤ V.2 p
theorem density_eq_bell (I : ρ.Places) (x : Centre) : density I x = bell (lowered 0 I) x := by
  simp [density, bell, lowered]
theorem Fit.eps_lt_one (F : Fit ρ κ) : κ.ε < 1 := F.smoothing.2.1.2.trans_lt (by norm_num)
theorem Fit.one_le_e1 (F : Fit ρ κ) : 1 ≤ κ.e1 := by
  have := F.eps_lt_one; have := F.smoothing.2.1.1
  rw [Choice.e1, le_div_iff₀ (by linarith)]; linarith
theorem Above.positive (F : Fit ρ κ) (h : Above κ I V) : Positive V :=
  ⟨fun i => (mul_pos F.smoothing.1.1 (F.var1_pos i)).trans_le (h.1 i),
    fun p => (mul_pos F.smoothing.1.1 (F.var_pos I p)).trans_le (h.2 p)⟩
/-- The lowered variances lie above ζ₁ Σ(I) for each share from 0 to η, and so do larger ones. -/
theorem Fit.above (F : Fit ρ κ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (I : ρ.Places) : Above κ I (lowered e I) := by
  obtain ⟨⟨z0, z1, z2⟩, -⟩ := F.smoothing
  refine ⟨fun i => ?_, fun p => ?_⟩
  · have := F.var1_pos i
    show _ ≤ ρ.var1 i - e * ρ.V0
    nlinarith [mul_le_mul_of_nonneg_left (F.le_var1 i) h0]
  have := F.le_var I p; have := F.var_pos I p
  show _ ≤ var I p - e * ρ.VB
  nlinarith [mul_le_mul_of_nonneg_left (F.le_var I p) h0]
theorem Fit.above_zero (F : Fit ρ κ) (I : ρ.Places) : Above κ I (lowered 0 I) := F.above le_rfl F.shares.2.2.1 I
theorem Above.mono (h : Above κ I V) {V' : Centre} (h1 : ∀ i, V.1 i ≤ V'.1 i) (h2 : ∀ p, V.2 p ≤ V'.2 p) : Above κ I V' :=
  ⟨fun i => (h.1 i).trans (h1 i), fun p => (h.2 p).trans (h2 p)⟩
/-- The lowered coarse variance at all places lies above ζ₁ Σ(I) for each set I. -/
theorem Fit.above_coarse (F : Fit ρ κ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (I : ρ.Places) :
    Above κ I (fun i => ρ.var1 i - e * ρ.V0, fun p => ρ.byRow ρ.VA ρ.VW p - e * ρ.VB) :=
  (F.above h0 h1 I).mono (fun _ => le_rfl) fun p => sub_le_sub_right (F.var_le I p) _

/-- The dual sum falls as the variances rise. -/
theorem Good.eps_le (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) : epsM (barA A) (fun i => dualVar (join V i)) ≤ κ.ε := by
  refine (Smoothing.epsM_mono _ (fun i => Smoothing.dualVar_pos ((h.positive F).joined i)) ?_).trans (G I)
  rintro (i | i)
  · exact Smoothing.dualVar_anti (mul_pos F.smoothing.1.1 (F.var1_pos _)) (h.1 _)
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
theorem cosetReal_ratio (F : Fit ρ κ) (G : Good ρ κ A) {I' : ρ.Places} {V' : Centre} (h : Above κ I V) (h' : Above κ I' V')
    (u u' : Centre) (w w' : Vec 6 Fq) : cosetReal A V u w ≤ κ.e1 * cosetReal A V' u' w' := by
  have e0 : 0 < 1 - κ.ε := sub_pos.2 F.eps_lt_one
  refine (cosetReal_le F G h u w).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (le_cosetReal F G h' u' w') (zero_le_one.trans F.one_le_e1)))
  rw [Choice.e1, div_mul_div_comm, mul_comm (1 + κ.ε), mul_div_mul_left _ _ e0.ne']

theorem tsum_coset_le (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    ∑' y : Pair, (if image A y = w then ENNReal.ofReal (bell V (cast y - u)) else 0) ≤ .ofReal ((1 + κ.ε) / q ^ 1536) :=
  ((h.positive F).tsum_coset A u w).trans_le (ENNReal.ofReal_le_ofReal (cosetReal_le F G h u w))
theorem le_tsum_coset (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) (w : Vec 6 Fq) :
    .ofReal ((1 - κ.ε) / q ^ 1536) ≤ ∑' y : Pair, if image A y = w then ENNReal.ofReal (bell V (cast y - u)) else 0 :=
  (ENNReal.ofReal_le_ofReal (le_cosetReal F G h u w)).trans_eq ((h.positive F).tsum_coset A u w).symm

/-- The normalisers of the first part multiply to 1 within ε₁. -/
theorem first_prod_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Vec 5 ℝ) :
    |∏ i, (∑' n : ℤ, dens (V.1 i) (n - u i)) - 1| ≤ κ.ε := by
  have := prod_theta_abs (barA A) (h.positive F).joined (join (u, 0)) (univ.map Function.Embedding.inl)
  rw [prod_map, ← finProdFinEquiv.symm.prod_comp] at this
  simp only [Function.Embedding.inl_apply, Smoothing.join_inl, Equiv.apply_symm_apply] at this
  exact this.trans (G.eps_le F h)
/-- **The sum over all first parts** lies within ε₁ of 1. -/
theorem first_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Vec 5 ℝ) :
    |∑' z : Vec 5 ℤ, ∏ i, dens (V.1 i) (z i - u i) - 1| ≤ κ.ε := by
  rw [(hasSum_first (h.positive F).1 u).tsum_eq]; exact first_prod_abs F G h u
/-- The sum over all pairs lies within ε₁ of 1. -/
theorem all_abs (F : Fit ρ κ) (G : Good ρ κ A) (h : Above κ I V) (u : Centre) : |∑' y : Pair, bell V (cast y - u) - 1| ≤ κ.ε := by
  rw [(h.positive F).tsum_bell]
  exact (prod_theta_abs (barA A) (h.positive F).joined (join u) univ).trans (G.eps_le F h)

theorem onCoset_apply (F : Fit ρ κ) (G : Good ρ κ A) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ ρ.η) (u : Centre) (I : ρ.Places)
    (w : Vec 6 Fq) (y : Pair) : onCoset e A u I w y =
      if image A y = w then .ofReal (bell (lowered e I) (cast y - u) / cosetReal A (lowered e I) u w) else 0 :=
  ((F.above h0 h1 I).positive F).given_apply u (cosetReal_pos F G (F.above h0 h1 I) u w) y
end RimeCapped.Levers
