import Graupel.Keygen.Whole.Proof.Laws.Hints
import Graupel.Keygen.Whole.Proof.Laws.Seeds
/-! # The way back: the three general steps on Gaussians, in the other direction -/
noncomputable section
namespace Graupel.Keygen.Whole.Turn
open Finset Function Common Common.Lattice Common.Gauss Matrix
open scoped ENNReal

/-! ## Hints -/
section
open Classical Hint
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem pair {α β : Type} {p : PMF α} {q : α → PMF β} {p' : PMF β} {q' : β → PMF α} {k : ℝ≥0∞}
    (h : ∀ a b, p' b * q' b a ≤ k * (p a * q a b)) : RatioLe k (p' >>= fun b => q' b >>= fun a => pure (a, b))
      (p >>= fun a => q a >>= fun b => pure (a, b)) := ratioLe_of_means fun φ _ => by
  simp only [mean_bind', mean_pure']
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun b => ?_
  rw [← mul_assoc, ← mul_assoc (p a), ← mul_assoc k]
  exact mul_le_mul_left (h a b) _
/-- A hint on a stand-in, and then the value given the hint, against the value and then its hint. -/
theorem hints {σ d : ι → ℝ} (μ : ι → ℝ) {τ : κ → ℝ} (g : κ → ℝ) {B : Matrix κ ι ℝ} (hσ : ∀ i, 1 ≤ σ i) (hτ : ∀ k, 1 ≤ τ k)
    (hd : ∀ i, 1 ≤ d i) (hB : Lattice.Below (precision σ τ B) d) : RatioLe (.ofReal (loss σ * loss τ * loss d))
    (do let y ← hinted σ τ B g; pure (← gaussMat (precision σ τ B) (μ + y.2), y.1))
    (do let z ← indep fun i => gauss (σ i) (μ i)
        pure (z, ← indep fun k => gauss (τ k) ((B *ᵥ fun i => z i - μ i) k + g k))) := by
  have hQ := pd (τ := τ) (B := B) hσ
  have G : Good (precision σ τ B) d := ⟨hQ, hB, hd⟩
  let H : PMF (κ → ℤ) := (gaussVec σ).bind fun x => indep fun k => gauss (τ k) ((B *ᵥ fun i => (x i : ℝ)) k + g k)
  have first : hinted σ τ B g = H >>= fun y => pure (y, centre σ τ B fun k => y k - g k) := (PMF.bind_bind ..).symm
  simp only [first, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  refine pair fun z y => ?_
  obtain ⟨W, hW⟩ := weights hQ g y
  set c := centre σ τ B fun k => y k - g k
  set a := (lattice (diagP σ) μ)⁻¹ with ha
  set b := (lattice (diagP τ) fun k => (B *ᵥ fun i => z i - μ i) k + g k)⁻¹ with hb
  have hint : H y ≤ W * lattice (precision σ τ B) (0 + c) * (.ofReal (loss σ) * a) * (.ofReal (loss τ) * b) := by
    rw [lattice_eq, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun x => ?_
    have e := hW 0 x
    simp only [Pi.zero_apply, sub_zero] at e
    have m : gaussVec σ x = _ := mass hσ 0 x
    rw [← e, m, mass hτ, mul_mul_mul_comm, mul_assoc (_ * _) (_ * a)]
    exact mul_le_mul_right (mul_le_mul' (near (good_diagP hσ) ..) (near (good_diagP hτ) ..)) _
  have one : lattice (precision σ τ B) (0 + c) * (lattice (precision σ τ B) (μ + c))⁻¹ ≤ .ofReal (loss d) :=
    (mul_le_mul_right (near G _ (0 + c)) _).trans_eq (by
      rw [mul_left_comm, ENNReal.mul_inv_cancel (lattice_ne_zero _ _) (G.finite _), mul_one])
  rw [mass hσ, mass hτ, gaussMat_apply (G.finite _), div_eq_mul_inv, mul_mul_mul_comm (wt (diagP σ) μ z), hW,
    ENNReal.ofReal_mul (mul_pos (loss_pos hσ) (loss_pos hτ)).le, ENNReal.ofReal_mul (loss_pos hσ).le, ← ha, ← hb]
  calc _ ≤ _ := mul_le_mul_left hint _
    _ = lattice (precision σ τ B) (0 + c) * (lattice (precision σ τ B) (μ + c))⁻¹ *
        (.ofReal (loss σ) * .ofReal (loss τ) * (W * wt (precision σ τ B) (μ + c) z * (a * b))) := by ring
    _ ≤ _ := (mul_le_mul_left one _).trans_eq (by ring)
end

/-! ## Splits -/
section
set_option linter.unusedSectionVars false
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} {d h w : ι → ℝ}
theorem both (hh : ∀ i, 1 ≤ h i) (hS : PD S) (hB : Good (sumP h S) w) (c c' : ι → ℝ) :
    RatioLe (.ofReal (loss w)) (conv (gaussMat (diagP h) c) (gaussMat S c')) (gaussMat (oldP h S) (c + c')) := by
  obtain ⟨hO, le⟩ := oldP_pd (fun i => (one_pos.trans_le (hh i)).ne') hS
  have gS : Good S w := ⟨hS, fun x => le_trans (by rw [form_sumP]; linarith [form_diagP_nonneg h x]) (hB.below x), hB.one⟩
  have fO := (⟨hO, fun x => (le x).trans (gS.below x), hB.one⟩ : Good (oldP h S) w).finite (c + c')
  obtain ⟨lo, hi, -, -, -, band, near⟩ := lattice_band hB
  let m (z : ι → ℤ) : ι → ℝ := c + centreM h S *ᵥ fun i => z i - (c + c') i
  have point (z a : ι → ℤ) : wt (diagP h) c a * wt S c' (z - a) = wt (oldP h S) (c + c') z * wt (sumP h S) (m z) a := by
    have s := complete hS.symm hB.pd.isUnit_det (fun i => z i - (c + c') i) fun i => a i - c i
    have e : (fun i => (((z - a) i : ℤ) : ℝ) - c' i) = (fun i => (z i : ℝ) - (c + c') i) - fun i => a i - c i := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring
    have e' : (fun i => (a i : ℝ) - m z i) = (fun i => (a i : ℝ) - c i) - centreM h S *ᵥ fun i => z i - (c + c') i := by
      funext i; simp only [m, Pi.sub_apply, Pi.add_apply]; ring
    simp only [wt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add,
      e, e']
    congr 2
    linarith
  refine (ratio_both_of_band (k := lattice (oldP h S) (c + c') * ((lattice (diagP h) c)⁻¹ * (lattice S c')⁻¹))
    (f := fun z => lattice (sumP h S) (m z)) (fun z => ?_) (fun z => near _) band).2
  rw [Lattice.conv_apply, gaussMat_apply fO, lattice_eq (sumP h S), ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [gaussMat_apply ((good_diagP hh).finite c), gaussMat_apply (gS.finite c'), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
    mul_mul_mul_comm, point, ← mul_one (_ * _ * _), ← ENNReal.inv_mul_cancel (lattice_ne_zero _ (c + c')) fO]
  ring
theorem of_band {β : Type} {p p' : PMF β} {w : β → ℝ≥0∞} {L k lo : ℝ≥0∞} (hp : ∀ z, p z = w z / L) (hL : L = ∑' z, w z)
    (L0 : L ≠ 0) (Lt : L ≠ ⊤) (h : ∀ z, lo * p' z ≤ w z ∧ w z ≤ k * lo * p' z) : RatioLe k p' p := fun z => by
  have up : L ≤ k * lo := by
    rw [hL, ← mul_one (k * lo), ← p'.tsum_coe, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun z => (h z).2
  rw [hp, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (.inl L0) (.inl Lt)]
  calc p' z * L ≤ p' z * (k * lo) := mul_le_mul_right up _
    _ = k * (lo * p' z) := by ring
    _ ≤ _ := mul_le_mul_right (h z).1 _
theorem klein_ratio (hS : Good S d) (c : ι → ℝ) : RatioLe (.ofReal (loss d)) (klein S c) (gaussMat S c) := by
  let e := Fintype.equivFin ι
  obtain ⟨lo, -, -, h⟩ := klein_band (d := d ∘ e.symm) ⟨hS.pd.submatrix e.symm, hS.below.submatrix e.symm, fun i => hS.one _⟩
  rw [show loss (d ∘ e.symm) = loss d from e.symm.prod_comp fun i => (1 + delta (d i)) / (1 - delta (d i))] at h
  refine of_band (lo := lo) (gaussMat_apply (hS.finite c)) (lattice_eq ..) (lattice_ne_zero S c) (hS.finite c) fun z => ?_
  rw [klein, map_comp_equiv, ← wt_equiv e.symm]
  exact h _ _
theorem coset {N : Matrix ι ι ℤ} {P : Matrix ι ι ℝ} {c v : ι → ℝ} {rep : ρ → ι → ℤ} {μ : PMF ρ} {k : ℝ≥0∞}
    (tiles : Bijective fun p : ρ × (ι → ℤ) => rep p.1 + N *ᵥ p.2) (hN : IsUnit (Lattice.real N).det) (even : ∀ r, μ r = k)
    (hP : lattice P c ≠ ⊤) (good : Good ((Lattice.real N)ᵀ * P * Lattice.real N) v) :
    RatioLe (.ofReal (loss v)) (μ.bind fun r => (gaussMat ((Lattice.real N)ᵀ * P * Lattice.real N)
      ((Lattice.real N)⁻¹ *ᵥ fun x => c x - rep r x)).map fun u => rep r + N *ᵥ u) (gaussMat P c) := by
  obtain ⟨lo, hi, -, -, -, band, near⟩ := lattice_band good
  let E := Equiv.ofBijective _ tiles
  obtain ⟨r, hr⟩ := μ.support_nonempty
  have k0 : k ≠ 0 := even r ▸ hr
  have kt : k ≠ ⊤ := even r ▸ μ.apply_ne_top r
  refine (ratio_both_of_band (k := k⁻¹ * (lattice P c)⁻¹) (f := fun z => lattice ((Lattice.real N)ᵀ * P * Lattice.real N)
    ((Lattice.real N)⁻¹ *ᵥ fun x => c x - rep (E.symm z).1 x)) (fun z => ?_) (fun z => near _) band).1
  obtain ⟨⟨r, u⟩, rfl⟩ := E.surjective z
  have same : wt P c (E (r, u)) =
      wt ((Lattice.real N)ᵀ * P * Lattice.real N) ((Lattice.real N)⁻¹ *ᵥ fun x => c x - rep r x) u := by
    have e : (fun i => ((E (r, u) i : ℤ) : ℝ) - c i) =
        Lattice.real N *ᵥ ((fun i => (u i : ℝ)) - (Lattice.real N)⁻¹ *ᵥ fun x => c x - rep r x) := by
      rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ hN, one_mulVec, ← cast_mulVec]
      funext i
      simp only [E, Equiv.ofBijective_apply, Pi.add_apply, Pi.sub_apply, Int.cast_add]; ring
    rw [wt, e, form_mulVec]; rfl
  rw [E.symm_apply_apply, gaussMat_apply hP, same]
  erw [Seeds.bind_map_apply tiles.1]
  rw [even, gaussMat_apply (good.finite _), div_eq_mul_inv, div_eq_mul_inv, ← mul_one (wt .. * _), ← mul_one 1]
  nth_rw 1 [← ENNReal.mul_inv_cancel k0 kt,
    ← ENNReal.inv_mul_cancel (lattice_ne_zero _ _) (good.finite ((Lattice.real N)⁻¹ *ᵥ fun x => c x - rep r x))]
  ring
end
/-- Independent coordinates plus a rest from Klein's sampler, against the Gaussian of precision Q. -/
theorem splits {ι : Type} [Fintype ι] {Q : Matrix ι ι ℝ} {d : ι → ℝ} (h w v c c' : ι → ℝ) (hQ : Good Q d)
    (hi : ∀ i, 1 ≤ h i ∧ 1 ≤ w i ∧ 1 ≤ v i ∧ v i ^ 2 ≤ d i ^ 2 - h i ^ 2 ∧ w i ^ 2 * d i ^ 2 ≤ h i ^ 2 * (d i ^ 2 - h i ^ 2)) :
    RatioLe (.ofReal (loss w * loss v)) (conv (indep fun i => gauss (h i) (c i)) (rest Q h c')) (gaussMat Q (c + c')) := by
  let _ : DecidableEq ι := fun a b => Classical.propDecidable (a = b)
  have hh i := (hi i).1
  have gap i : 0 < d i ^ 2 - h i ^ 2 := lt_of_lt_of_le (by have := (hi i).2.2.1; positivity) (hi i).2.2.2.1
  have low x : ∑ i, (d i ^ 2 - h i ^ 2) * x i ^ 2 ≤ form (Q⁻¹ - diagonal fun i => h i ^ 2) x := by
    have := Split.le_form_inv hQ x
    have e : x ⬝ᵥ (diagonal fun i => h i ^ 2) *ᵥ x = ∑ i, h i ^ 2 * x i ^ 2 :=
      sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    simp only [sub_mul, sum_sub_distrib]
    unfold form at this ⊢
    rw [sub_mulVec, dotProduct_sub, e]; linarith
  have hV : PD (Q⁻¹ - diagonal fun i => h i ^ 2) := ⟨(Split.pd_inv hQ.pd).symm.sub (isSymm_diagonal _), fun x hx => by
    obtain ⟨i, hx⟩ := Function.ne_iff.1 hx
    refine lt_of_lt_of_le (sum_pos' (fun j _ => mul_nonneg (gap j).le (sq_nonneg _)) ⟨i, mem_univ _, ?_⟩) (low x)
    exact mul_pos (gap i) (sq_pos_of_ne_zero hx)⟩
  have hS := Split.pd_inv hV
  have up := Split.form_inv_le hV gap low
  have h0 i : h i ≠ 0 := (one_pos.trans_le (hh i)).ne'
  have gv : Good _ v := ⟨hS, fun x => (up x).trans (sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _)
    (by have := (hi i).2.2.1; positivity) (hi i).2.2.2.1), fun i => (hi i).2.2.1⟩
  have gw : Good (sumP h _) w := ⟨sumP_pd h0 hS, fun x => by
    rw [form_sumP, form_diagP]
    refine (add_le_add_right (up x) _).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have k : 1 / h i ^ 2 + 1 / (d i ^ 2 - h i ^ 2) ≤ 1 / w i ^ 2 := by
      have := gap i; have := hh i; have := (hi i).2.1
      rw [div_add_div _ _ (by positivity) (gap i).ne', div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [(hi i).2.2.2.2]
    simpa only [mul_add, mul_one_div] using mul_le_mul_of_nonneg_left k (sq_nonneg (x i)), fun i => (hi i).2.1⟩
  have one := both hh hS gw c c'
  rw [Split.oldP_eq hQ.pd h0 hV, gaussMat_diagP hh (indep_apply _)] at one
  rw [mul_comm, ENNReal.ofReal_mul (loss_pos gv.one).le]
  simpa only [one_mul, rest] using ((RatioLe.refl _).conv (klein_ratio gv c')).trans one
/-- The same on a seed row, within a uniform class modulo tp. -/
theorem seeds {Q : Matrix (Fin 4 × Fin 15360) (Fin 4 × Fin 15360) ℝ} (c : Fin 4 × Fin 15360 → ℝ) (hQ : PD Q)
    (below : Lattice.Below Q fun _ => 215.39) : RatioLe (.ofReal (Real.exp (2 ^ (-19.5 : ℝ))))
    (do pure ((← seedValues Q c) + partsMul tp (← partsOf (gauss 3.2)))) ((gaussMat Q c).map fun u a k => u (a, k)) := by
  have unit : IsUnit (Lattice.real (blockDiagonal fun _ : Fin 15360 => Cosets.matrix)).det := by
    rw [Seeds.real_blocks, det_blockDiagonal, prod_const]; exact Cosets.isUnit_det.pow _
  have good : Good _ fun _ => 3.4327 := Seeds.good_image unit hQ below (b := 62.745 ^ 2)
    (fun u => by rw [Seeds.real_blocks]; exact Seeds.blocks_norm (fun u => (Cosets.norm_le u).1) u)
    (by norm_num) (by norm_num) (by norm_num)
  have first := coset (μ := indep fun _ : Fin 15360 => unif (Fin 769 × Fin 769)) (rep := fun r x => Seeds.point (r x.2) x.1)
    (Seeds.blocks_tile Seeds.point_tile) unit
    (fun r => by simp only [indep_apply, PMF.uniformOfFintype_apply]; rfl)
    ((⟨hQ, below, fun _ => by norm_num⟩ : Good Q _).finite c) good
  rw [← Seeds.timesTp_eq] at first good
  have second (c') := splits (fun _ => 3.2) (fun _ => 1.158) (fun _ => 1.242) 0 c' good fun _ => by norm_num
  simp only [zero_add] at second
  have all := ((RatioLe.bind_right _ fun r _ => (second _).map _).trans first).map fun u a k => u (a, k)
  rw [mul_comm, ← ENNReal.ofReal_mul (loss_pos good.one).le] at all
  refine Eq.subst (motive := (RatioLe _ · _)) ?_ (all.mono (ENNReal.ofReal_le_ofReal Seeds.total))
  have times (u : Fin 4 × Fin 15360 → ℤ) (a k) :
      (blockDiagonal (fun _ : Fin 15360 => Cosets.matrix) *ᵥ u) (a, k) = partsMul tp (fun a k => u (a, k)) a k := by
    rw [Seeds.blocks_mulVec, Cosets.matrix_mulVec]; rfl
  rw [Seeds.seedValues_eq, show partsOf _ = _ from Seeds.each_each ..]
  simp only [conv, bind, pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_map, comp_def]
  refine congrArg _ (funext fun r => (PMF.bind_comm ..).trans (congrArg _ (funext fun u => congrArg _ (funext fun e =>
    congrArg _ (funext fun a => funext fun k => ?_)))))
  simp only [Pi.add_apply, mulVec_add, times]
  ring
end Graupel.Keygen.Whole.Turn
