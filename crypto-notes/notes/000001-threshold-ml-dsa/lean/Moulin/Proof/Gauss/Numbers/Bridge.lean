import Common.Laws
import Common.Tools.GaussTheta
import Shared.Gauss.Hints.HintSplitR2
import Moulin.Model.Numbers
open Common
noncomputable section
namespace Shared.Gauss.Numbers
open Classical Finset Real
open scoped ENNReal
open Shared.F3.Ring (Ix Vq Abar blk)
open Shared.Mldsa.Rime (wP nsq rho)
variable {α β S : Type}

def ix : Vec 5 S × Vec 6 S ≃ (Ix 6 5 → S) where
  toFun x := Sum.elim (fun p => x.1 (finProdFinEquiv p)) fun p => x.2 (finProdFinEquiv p)
  invFun z := (fun i => z (.inl (finProdFinEquiv.symm i)), fun i => z (.inr (finProdFinEquiv.symm i)))
  left_inv x := by ext i <;> simp
  right_inv z := by funext i; cases i <;> simp
@[simp] theorem ix_inl (x : Vec 5 S × Vec 6 S) (p) : ix x (.inl p) = x.1 (finProdFinEquiv p) := rfl
@[simp] theorem ix_inr (x : Vec 5 S × Vec 6 S) (p) : ix x (.inr p) = x.2 (finProdFinEquiv p) := rfl
theorem ix_add [Add S] (x y : Vec 5 S × Vec 6 S) : ix (x + y) = ix x + ix y := by funext i; cases i <;> rfl
theorem sum_ix {M : Type} [AddCommMonoid M] (f : Ix 6 5 → M) :
    ∑ i, f i = ∑ i, f (.inl (finProdFinEquiv.symm i)) + ∑ i, f (.inr (finProdFinEquiv.symm i)) := by
  rw [Fintype.sum_sum_type, ← finProdFinEquiv.symm.sum_comp fun p => f (.inl p),
    ← finProdFinEquiv.symm.sum_comp fun p => f (.inr p)]
def vq : Vec 6 Fq ≃+ Vq 6 where
  toFun w p := w (finProdFinEquiv p)
  invFun g i := g (finProdFinEquiv.symm i)
  left_inv w := by funext i; simp
  right_inv g := by funext p; simp
  map_add' _ _ := rfl
abbrev abar (A : Mat) : (Ix 6 5 → ℤ) →+ Vq 6 := Abar (k := 6) (l := 5) A
theorem vq_image (A : Mat) (x : Pair) : vq (Common.image A x) = abar A (ix x) := by
  funext ⟨r, i⟩
  rw [abar, F3.Ring.Abar_apply]
  show Mat.app A (modq x.1) (finProdFinEquiv (r, i)) + modq x.2 (finProdFinEquiv (r, i)) = _
  have h1 : (finProdFinEquiv (r, i) : Fin (6 * 256)).divNat = r := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, i))
  have h2 : (finProdFinEquiv (r, i) : Fin (6 * 256)).modNat = i := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, i))
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [Mat.app, h1, h2, ringMul]
  exact (Fintype.sum_prod_type fun c : Fin 5 × Fin 256 =>
    Smoothing.nega (A r c.1) i c.2 * ((x.1 (finProdFinEquiv c) : ℤ) : Fq)).symm
theorem image_eq_iff (A : Mat) (x : Pair) (w : Vec 6 Fq) : Common.image A x = w ↔ abar A (ix x) = vq w := by
  rw [← vq_image, vq.apply_eq_iff_eq]
theorem image_add (A : Mat) (x y : Pair) : Common.image A (x + y) = Common.image A x + Common.image A y :=
  vq.injective (by rw [map_add, vq_image, vq_image, vq_image, ix_add, map_add])
attribute [local instance 2000] Classical.propDecidable in
theorem tsum_coset (A : Mat) (w : Vec 6 Fq) (f : (Ix 6 5 → ℤ) → ℝ≥0∞) :
    ∑' x : Pair, (if Common.image A x = w then f (ix x) else 0) = ∑' z, if abar A z = vq w then f z else 0 := by
  rw [← ix.tsum_eq]; exact tsum_congr fun x => by rw [image_eq_iff]

theorem wP_apply [Inhabited α] {f : α → ℝ≥0∞} (h0 : ∑' x, f x ≠ 0) (h1 : ∑' x, f x ≠ ∞) (x : α) :
    wP f x = f x * (∑' x, f x)⁻¹ := F3.Hint.split_wP_apply f h0 h1 x
theorem total_of_prop {p : PMF α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, p x = c * f x) :
    c * ∑' x, f x = 1 := by rw [← ENNReal.tsum_mul_left, ← tsum_congr h, p.tsum_coe]
theorem eq_wP [Inhabited α] {p : PMF α} {f : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ x, p x = c * f x) :
    p = wP f ∧ ∑' x, f x ≠ 0 ∧ ∑' x, f x ≠ ∞ := by
  have t := total_of_prop h
  have h0 : ∑' x, f x ≠ 0 := fun e => by simp [e] at t
  have c0 : c ≠ 0 := fun e => by simp [e] at t
  have h1 : ∑' x, f x ≠ ∞ := fun e => by simp [e, c0] at t
  refine ⟨PMF.ext fun x => ?_, h0, h1⟩
  rw [wP_apply h0 h1, h, mul_comm, ENNReal.eq_inv_of_mul_eq_one_left t]
theorem given_apply {p : PMF α} {E : α → Prop} (h : ∃ x, E x ∧ p x ≠ 0) (x : α) :
    given p E x = (∑' y, if E y then p y else 0)⁻¹ * if E x then p x else 0 := by
  have h' : ∃ x ∈ {x | E x}, x ∈ p.support := h
  rw [given, dif_pos h', PMF.filter_apply, mul_comm]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
theorem bind_pair_apply (p : PMF α) (k : α → PMF β) (x : α) (y : β) :
    (p.bind fun x => (k x).map (x, ·)) (x, y) = p x * k x y := by
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y] <;> simp +contextual [eq_comm]
  · intro x' hx; rw [PMF.map_apply]; simp [Ne.symm hx]
theorem map_inj_apply {f : α → β} (hf : Function.Injective f) (p : PMF α) (x : α) : p.map f (f x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x fun y hy => if_neg fun e => hy (hf e).symm, if_pos rfl]

def weight (s₁ s₂ : ℝ) (m : RealPair) (x : Pair) : ℝ := rho (blk 6 5 s₁ s₂) fun i => ((ix x i : ℤ) : ℝ) - ix m i
theorem weight_pos (s₁ s₂ m x) : 0 < weight s₁ s₂ m x := exp_pos _
theorem pair_apply (p : PMF α) (q : PMF β) (x : α × β) : (do pure (← p, ← q) : PMF (α × β)) x = p x.1 * q x.2 :=
  bind_pair_apply p (fun _ => q) x.1 x.2
theorem gaussAt_prop {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) :
    ∃ c : ℝ≥0∞, ∀ x, gaussAt s₁ s₂ m x = c * .ofReal (weight s₁ s₂ m x) := by
  have g : ∀ {s : ℝ}, 0 < s → ∀ u, ∃ c : ℝ≥0∞, ∀ y : ℤ, gauss s u y = c * .ofReal (exp (-(y - u) ^ 2 / (2 * s ^ 2))) :=
    fun {s} hs u => ⟨(ENNReal.ofReal (Gauss.theta s u))⁻¹, fun y => by
      rw [Gauss.gauss_apply hs.ne', ENNReal.ofReal_div_of_pos (Gauss.theta_pos' hs.ne' u), ENNReal.div_eq_inv_mul]; rfl⟩
  choose c₁ e₁ using fun i => g h₁ (m.1 i)
  choose c₂ e₂ using fun i => g h₂ (m.2 i)
  refine ⟨(∏ i, c₁ i) * ∏ i, c₂ i, fun x => ?_⟩
  rw [gaussAt, pair_apply, each_apply, each_apply]
  simp only [e₁, e₂, prod_mul_distrib]
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => (exp_pos _).le),
    ← exp_sum, ← exp_sum, ← exp_add]
  refine congrArg _ (congrArg _ (congrArg _ ?_))
  simp only [nsq, sum_ix, ix_inl, ix_inr, F3.Ring.blk_inl, F3.Ring.blk_inr, Equiv.apply_symm_apply, neg_add, add_div,
    ← sum_neg_distrib, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp
theorem gaussAt_eq {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) :
    gaussAt s₁ s₂ m = wP (fun x => .ofReal (weight s₁ s₂ m x)) ∧ ∑' x, ENNReal.ofReal (weight s₁ s₂ m x) ≠ 0 ∧
      ∑' x, ENNReal.ofReal (weight s₁ s₂ m x) ≠ ∞ := let ⟨_, h⟩ := gaussAt_prop h₁ h₂ m; eq_wP h
theorem gaussAt_ne_zero {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) (x : Pair) : gaussAt s₁ s₂ m x ≠ 0 := by
  obtain ⟨e, h0, h1⟩ := gaussAt_eq h₁ h₂ m
  rw [e, wP_apply h0 h1]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (weight_pos ..)).ne' (ENNReal.inv_ne_zero.2 h1)

end Shared.Gauss.Numbers
