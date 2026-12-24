import Graupel.Keygen.Whole.Proof.Laws.Splits
import Graupel.Proof.Cosets
import Common.Tools.Product
/-! # Key generation: the split on a seed row, within a uniform class modulo tp -/
noncomputable section
namespace Graupel.Keygen.Whole
open Finset Function Common Common.Lattice Common.Gauss Matrix
open scoped ENNReal
namespace Seeds
set_option linter.unusedSectionVars false
variable {ι κ ρ α β γ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem bind_map_apply {f : α × β → γ} (hf : Injective f) (μ : PMF α) (p : α → PMF β) (a : α) (b : β) :
    (μ.bind fun a => (p a).map fun b => f (a, b)) (f (a, b)) = μ a * p a b := by
  rw [PMF.bind_apply, tsum_eq_single a, PMF.map_apply, tsum_eq_single b, if_pos rfl]
  · exact fun b' h => if_neg fun e => h (congrArg Prod.snd (hf e)).symm
  · intro a' h
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun b' => if_neg fun e => h (congrArg Prod.fst (hf e)).symm, mul_zero]
/-- The coset of a wide Gaussian is nearly uniform, and within the coset the law is a Gaussian again. -/
theorem coset {N : Matrix ι ι ℤ} {P : Matrix ι ι ℝ} {c v : ι → ℝ} {rep : ρ → ι → ℤ} {μ : PMF ρ} {k : ℝ≥0∞}
    (tiles : Bijective fun p : ρ × (ι → ℤ) => rep p.1 + N *ᵥ p.2) (hN : IsUnit (real N).det) (even : ∀ r, μ r = k)
    (hP : lattice P c ≠ ⊤) (good : Good ((real N)ᵀ * P * real N) v) :
    RatioLe (.ofReal (loss v)) (gaussMat P c) (μ.bind fun r =>
      (gaussMat ((real N)ᵀ * P * real N) ((real N)⁻¹ *ᵥ fun x => c x - rep r x)).map fun u => rep r + N *ᵥ u) := by
  obtain ⟨lo, hi, -, -, -, band, near⟩ := lattice_band good
  let E := Equiv.ofBijective _ tiles
  obtain ⟨r, hr⟩ := μ.support_nonempty
  have k0 : k ≠ 0 := even r ▸ hr
  have kt : k ≠ ⊤ := even r ▸ μ.apply_ne_top r
  refine (ratio_both_of_band (k := k⁻¹ * (lattice P c)⁻¹) (f := fun z => lattice ((real N)ᵀ * P * real N)
    ((real N)⁻¹ *ᵥ fun x => c x - rep (E.symm z).1 x)) (fun z => ?_) (fun z => near _) band).2
  obtain ⟨⟨r, u⟩, rfl⟩ := E.surjective z
  have same : wt P c (E (r, u)) = wt ((real N)ᵀ * P * real N) ((real N)⁻¹ *ᵥ fun x => c x - rep r x) u := by
    have e : (fun i => ((E (r, u) i : ℤ) : ℝ) - c i) =
        real N *ᵥ ((fun i => (u i : ℝ)) - (real N)⁻¹ *ᵥ fun x => c x - rep r x) := by
      rw [mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ hN, one_mulVec, ← cast_mulVec]
      funext i
      simp only [E, Equiv.ofBijective_apply, Pi.add_apply, Pi.sub_apply, Int.cast_add]; ring
    rw [wt, e, form_mulVec]; rfl
  rw [E.symm_apply_apply, gaussMat_apply hP, same]
  erw [bind_map_apply tiles.1]
  rw [even, gaussMat_apply (good.finite _), div_eq_mul_inv, div_eq_mul_inv, ← mul_one (wt .. * _), ← mul_one 1]
  nth_rw 1 [← ENNReal.mul_inv_cancel k0 kt,
    ← ENNReal.inv_mul_cancel (lattice_ne_zero _ _) (good.finite ((real N)⁻¹ *ᵥ fun x => c x - rep r x))]
  ring

/-! ## One block at each place -/
theorem blocks_mulVec {R : Type} [Semiring R] (M : Matrix ι ι R) (u : ι × κ → R) (x : ι × κ) :
    (blockDiagonal (fun _ : κ => M) *ᵥ u) x = (M *ᵥ fun a => u (a, x.2)) x.1 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
theorem real_blocks (M : Matrix ι ι ℤ) : real (blockDiagonal fun _ : κ => M) = blockDiagonal fun _ : κ => real M :=
  blockDiagonal_map _ _ (map_zero _)
theorem blocks_tile {M : Matrix ι ι ℤ} {rep : ρ → ι → ℤ} (h : Bijective fun p : ρ × (ι → ℤ) => rep p.1 + M *ᵥ p.2) :
    Bijective fun p : (κ → ρ) × (ι × κ → ℤ) => (fun x : ι × κ => rep (p.1 x.2) x.1) + blockDiagonal (fun _ : κ => M) *ᵥ p.2 := by
  refine ⟨fun p p' e => ?_, fun z => ?_⟩
  · have one (k : κ) : (p.1 k, fun a => p.2 (a, k)) = (p'.1 k, fun a => p'.2 (a, k)) := h.1 (funext fun a => by
      simpa only [Pi.add_apply, blocks_mulVec] using congrFun e (a, k))
    exact Prod.ext (funext fun k => congrArg Prod.fst (one k)) (funext fun x => congrFun (congrArg Prod.snd (one x.2)) x.1)
  · choose p hp using fun k : κ => h.2 fun a => z (a, k)
    exact ⟨(fun k => (p k).1, fun x => (p x.2).2 x.1), funext fun x => by
      simpa only [Pi.add_apply, blocks_mulVec] using congrFun (hp x.2) x.1⟩
theorem blocks_norm {M : Matrix ι ι ℝ} {b : ℝ} (h : ∀ u, (M *ᵥ u) ⬝ᵥ (M *ᵥ u) ≤ b * (u ⬝ᵥ u)) (u : ι × κ → ℝ) :
    ∑ x, (blockDiagonal (fun _ : κ => M) *ᵥ u) x ^ 2 ≤ b * ∑ x, u x ^ 2 := by
  simp only [Fintype.sum_prod_type_right, blocks_mulVec, mul_sum univ (fun _ : κ => _), sq]
  exact sum_le_sum fun k _ => h _
theorem good_image {T Q : Matrix ι ι ℝ} {b s d : ℝ} (hT : IsUnit T.det) (hQ : PD Q) (below : Lattice.Below Q fun _ => s)
    (norm : ∀ u, ∑ x, (T *ᵥ u) x ^ 2 ≤ b * ∑ x, u x ^ 2) (hs : 0 < s) (hd : 1 ≤ d) (room : b * d ^ 2 ≤ s ^ 2) :
    Good (Tᵀ * Q * T) fun _ => d := by
  refine ⟨⟨by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hQ.symm.eq, Matrix.mul_assoc], fun x hx => ?_⟩,
    fun x => ?_, fun _ => hd⟩
  · rw [← form_mulVec]
    refine hQ.pos _ fun e => hx ?_
    rw [← one_mulVec x, ← nonsing_inv_mul _ hT, ← mulVec_mulVec, e, mulVec_zero]
  · rw [← form_mulVec]
    refine (below _).trans ?_
    have sq0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [← sum_div, ← sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (norm x) (sq_nonneg d), mul_le_mul_of_nonneg_left room sq0]

/-! ## Laws and factors -/
theorem indep_eq (p : ι → PMF α) : indep p = Subgaussian.pi p := PMF.ext fun _ => indep_apply ..
theorem indep_map (p : κ → PMF α) (f : κ → α → β) : (indep fun k => (p k).map (f k)) = (indep p).map fun y k => f k (y k) := by
  rw [indep_eq, indep_eq, Subgaussian.pi_map]
theorem each_each (m n : ℕ) (p : PMF α) :
    (each m fun _ => each n fun _ => p) = (indep fun _ : Fin m × Fin n => p).map fun u a k => u (a, k) := by
  ext z
  refine .trans ?_ (Subgaussian.map_equiv_apply _ (Equiv.curry (Fin m) (Fin n) α) z).symm
  simp only [each_apply, indep_apply, Fintype.prod_prod_type]; rfl
theorem loss_le {w k : ℝ} (hw : 1 ≤ w) (hk : (k + 1) * 0.6931471808 + 1 / 1000 ≤ 2 * 9.8696 * w ^ 2) (k0 : 11 ≤ k) :
    loss (fun _ : ι => w) ≤ Real.exp (Fintype.card ι * (2.001 * 2 ^ (-k))) := by
  have d : delta w ≤ 2 ^ (-k) := by
    have := pi_sq_gt
    have := Real.log_two_lt_d9
    have : 1 ≤ w ^ 2 := one_le_pow₀ hw
    apply delta_le_rpow (by linarith) <;> nlinarith
  have small : (2 : ℝ) ^ (-k) ≤ 2 ^ (-(11 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  rw [Real.rpow_neg zero_le_two (11 : ℕ), Real.rpow_natCast] at small
  have d0 := delta_nonneg w
  rw [loss, prod_const, card_univ, Real.exp_nat_mul]
  generalize delta w = x at d d0
  have x1 : x ≤ 1 / 2048 := by linarith
  refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) (le_trans ?_ (Real.add_one_le_exp _)) _
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-! ## The product by tp -/
/-- The point of a class modulo tp. -/
def point (y : Fin 769 × Fin 769) : Zeta5 := ![y.1.val, y.2.val, 0, 0]
attribute [local irreducible] Cosets.classes in
theorem point_tile : Bijective fun p : (Fin 769 × Fin 769) × Zeta5 => point p.1 + Cosets.matrix *ᵥ p.2 := by
  have mem (y) : point y ∈ Cosets.classes := Cosets.mem_classes.2 ⟨_, _, by omega, by omega, rfl⟩
  refine ⟨fun p p' e => ?_, fun z => ?_⟩
  · have h := (Cosets.tiling.unique _).unique (y₁ := (point p.1, p.2)) (y₂ := (point p'.1, p'.2)) ⟨mem _, rfl⟩ ⟨mem _, e⟩
    have h0 := congrFun (congrArg Prod.fst h) 0
    have h1 := congrFun (congrArg Prod.fst h) 1
    simp only [point, Matrix.cons_val, Nat.cast_inj] at h0 h1
    exact Prod.ext (Prod.ext (Fin.ext h0) (Fin.ext h1)) (Prod.ext_iff.1 h).2
  · obtain ⟨⟨r, u⟩, ⟨hr, rfl⟩, -⟩ := Cosets.tiling.unique z
    obtain ⟨a, b, ha, hb, rfl⟩ := Cosets.mem_classes.1 hr
    refine ⟨((⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩), u), ?_⟩
    simp only [point, Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1]
theorem timesTp_eq : timesTp = real (blockDiagonal fun _ : Fin 15360 => Cosets.matrix) := by
  funext x y
  rw [real_blocks, blockDiagonal_apply, timesTp, ← Cosets.matrix_mulVec, mulVec_single_one]; rfl
theorem seedValues_eq (Q c) : seedValues Q c = (indep fun _ : Fin 15360 => unif (Fin 769 × Fin 769)).bind fun r =>
    (rest (timesTpᵀ * Q * timesTp) (fun _ => 3.2) (timesTp⁻¹ *ᵥ fun x => c x - point (r x.2) x.1)).map
      fun u => (fun a k => point (r k) a) + partsMul tp fun a k => u (a, k) := by
  rw [seedValues, indep_map]
  simp only [bind, pure, PMF.bind_map]
  simp only [comp_def, ← PMF.bind_pure_comp, point]
theorem total : loss (fun _ : Fin 4 × Fin 15360 => 3.4327) * (loss (fun _ : Fin 4 × Fin 15360 => 1.158) *
    loss fun _ : Fin 4 × Fin 15360 => 1.242) ≤ Real.exp (2 ^ (-19.5 : ℝ)) := by
  have card : Fintype.card (Fin 4 × Fin 15360) = 61440 := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have a := loss_le (ι := Fin 4 × Fin 15360) (w := 3.4327) (k := (42 : ℕ)) (by norm_num) (by norm_num) (by norm_num)
  have b := loss_le (ι := Fin 4 × Fin 15360) (w := 1.158) (k := (37 : ℕ)) (by norm_num) (by norm_num) (by norm_num)
  have c := loss_le (ι := Fin 4 × Fin 15360) (w := 1.242) (k := (42 : ℕ)) (by norm_num) (by norm_num) (by norm_num)
  refine (mul_le_mul a (mul_le_mul b c (loss_pos fun _ => by norm_num).le (Real.exp_pos _).le)
    (mul_pos (loss_pos fun _ => by norm_num) (loss_pos fun _ => by norm_num)).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, card, Real.exp_le_exp]
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (x := 2) (y := -(20 : ℕ)) one_le_two (by norm_num))
  simp only [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  norm_num
end Seeds

theorem splitsSeeds : SplitsSeeds := fun Q c hQ below => by
  have unit : IsUnit (real (blockDiagonal fun _ : Fin 15360 => Cosets.matrix)).det := by
    rw [Seeds.real_blocks, det_blockDiagonal, prod_const]; exact Cosets.isUnit_det.pow _
  have good : Good _ fun _ => 3.4327 := Seeds.good_image unit hQ below (b := 62.745 ^ 2)
    (fun u => by rw [Seeds.real_blocks]; exact Seeds.blocks_norm (fun u => (Cosets.norm_le u).1) u)
    (by norm_num) (by norm_num) (by norm_num)
  have first := Seeds.coset (μ := indep fun _ : Fin 15360 => unif (Fin 769 × Fin 769)) (rep := fun r x => Seeds.point (r x.2) x.1)
    (Seeds.blocks_tile Seeds.point_tile) unit
    (fun r => by simp only [indep_apply, PMF.uniformOfFintype_apply]; rfl)
    ((⟨hQ, below, fun _ => by norm_num⟩ : Good Q _).finite c) good
  rw [← Seeds.timesTp_eq] at first good
  have second (c') := splits _ _ _ (fun _ => 3.2) (fun _ => 1.158) (fun _ => 1.242) 0 c' good fun _ => by norm_num
  simp only [zero_add] at second
  have all := (first.trans (RatioLe.bind_right _ fun r _ => (second _).map _)).map fun u a k => u (a, k)
  rw [← ENNReal.ofReal_mul (loss_pos good.one).le] at all
  refine Eq.subst (motive := RatioLe _ _) ?_ (all.mono (ENNReal.ofReal_le_ofReal Seeds.total))
  have times (u : Fin 4 × Fin 15360 → ℤ) (a k) :
      (blockDiagonal (fun _ : Fin 15360 => Cosets.matrix) *ᵥ u) (a, k) = partsMul tp (fun a k => u (a, k)) a k := by
    rw [Seeds.blocks_mulVec, Cosets.matrix_mulVec]; rfl
  rw [Seeds.seedValues_eq, show partsOf _ = _ from Seeds.each_each ..]
  simp only [conv, bind, pure, PMF.map_bind, PMF.bind_map, PMF.bind_bind, PMF.pure_map, comp_def]
  refine congrArg _ (funext fun r => (PMF.bind_comm ..).trans (congrArg _ (funext fun u => congrArg _ (funext fun e =>
    congrArg _ (funext fun a => funext fun k => ?_)))))
  simp only [Pi.add_apply, mulVec_add, times]
  ring
end Graupel.Keygen.Whole
