import Rime.Mldsa87.Proof.Figures.Defs
import Rime.Proof.Figures.Bridge
open Common Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
open Rime.Constants (wP_apply eq_wP given_apply map_inj_apply map_equiv_apply pair_apply)
variable {α β S : Type}

def ix : Vec 7 S × Vec 8 S ≃ (Ix 8 7 → S) where
  toFun x := Sum.elim (fun p => x.1 (finProdFinEquiv p)) fun p => x.2 (finProdFinEquiv p)
  invFun z := (fun i => z (.inl (finProdFinEquiv.symm i)), fun i => z (.inr (finProdFinEquiv.symm i)))
  left_inv x := by ext i <;> simp
  right_inv z := by funext i; cases i <;> simp
@[simp] theorem ix_inl (x : Vec 7 S × Vec 8 S) (p) : ix x (.inl p) = x.1 (finProdFinEquiv p) := rfl
@[simp] theorem ix_inr (x : Vec 7 S × Vec 8 S) (p) : ix x (.inr p) = x.2 (finProdFinEquiv p) := rfl
theorem ix_add [Add S] (x y : Vec 7 S × Vec 8 S) : ix (x + y) = ix x + ix y := by funext i; cases i <;> rfl
theorem ix_zero [Zero S] : ix (0 : Vec 7 S × Vec 8 S) = 0 := by funext i; cases i <;> rfl
theorem ix_sum [AddCommMonoid S] {κ : Type} (s : Finset κ) (f : κ → Vec 7 S × Vec 8 S) :
    ix (∑ k ∈ s, f k) = ∑ k ∈ s, ix (f k) := by
  induction s using Finset.induction_on with
  | empty => simpa using ix_zero
  | insert a s h ih => rw [sum_insert h, sum_insert h, ix_add, ih]
theorem sum_ix {M : Type} [AddCommMonoid M] (f : Ix 8 7 → M) :
    ∑ i, f i = ∑ i, f (.inl (finProdFinEquiv.symm i)) + ∑ i, f (.inr (finProdFinEquiv.symm i)) := by
  rw [Fintype.sum_sum_type, ← finProdFinEquiv.symm.sum_comp fun p => f (.inl p),
    ← finProdFinEquiv.symm.sum_comp fun p => f (.inr p)]
def vq : Vec 8 Fq ≃+ Vq 8 where
  toFun w p := w (finProdFinEquiv p)
  invFun g i := g (finProdFinEquiv.symm i)
  left_inv w := by funext i; simp
  right_inv g := by funext p; simp
  map_add' _ _ := rfl
abbrev abar (A : Mat) : (Ix 8 7 → ℤ) →+ Vq 8 := Abar (k := 8) (l := 7) A
theorem vq_image (A : Mat) (x : Pair) : vq (image A x) = abar A (ix x) := by
  funext ⟨r, i⟩
  rw [abar, Ring.Abar_apply]
  show Mat.app A (modq x.1) (finProdFinEquiv (r, i)) + modq x.2 (finProdFinEquiv (r, i)) = _
  have h1 : (finProdFinEquiv (r, i) : Fin (8 * 256)).divNat = r := congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (r, i))
  have h2 : (finProdFinEquiv (r, i) : Fin (8 * 256)).modNat = i := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (r, i))
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [Mat.app, h1, h2, ringMul]
  exact (Fintype.sum_prod_type fun c : Fin 7 × Fin 256 =>
    Smoothing.nega (A r c.1) i c.2 * ((x.1 (finProdFinEquiv c) : ℤ) : Fq)).symm
theorem image_eq_iff (A : Mat) (x : Pair) (w : Vec 8 Fq) : image A x = w ↔ abar A (ix x) = vq w := by
  rw [← vq_image, vq.apply_eq_iff_eq]
theorem image_surjective (A : Mat) : Function.Surjective (image A) := fun w => by
  obtain ⟨z, hz⟩ := Ring.Abar_surjective (k := 8) (l := 7) A (vq w)
  exact ⟨ix.symm z, (image_eq_iff ..).2 (by rw [Equiv.apply_symm_apply]; exact hz)⟩
theorem image_add (A : Mat) (x y : Pair) : image A (x + y) = image A x + image A y :=
  vq.injective (by rw [map_add, vq_image, vq_image, vq_image, ix_add, map_add])
attribute [local instance 2000] Classical.propDecidable in
theorem tsum_coset (A : Mat) (w : Vec 8 Fq) (f : (Ix 8 7 → ℤ) → ℝ≥0∞) :
    ∑' x : Pair, (if image A x = w then f (ix x) else 0) = ∑' z, if abar A z = vq w then f z else 0 := by
  rw [← ix.tsum_eq]; exact tsum_congr fun x => by rw [image_eq_iff]

def weight (s₁ s₂ : ℝ) (m : RealPair) (x : Pair) : ℝ := rho (blk 8 7 s₁ s₂) fun i => ((ix x i : ℤ) : ℝ) - ix m i
theorem weight_pos (s₁ s₂ m x) : 0 < weight s₁ s₂ m x := exp_pos _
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
  simp only [nsq, sum_ix, ix_inl, ix_inr, Ring.blk_inl, Ring.blk_inr, Equiv.apply_symm_apply, neg_add, add_div,
    ← sum_neg_distrib, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp
theorem gaussAt_eq {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) :
    gaussAt s₁ s₂ m = wP (fun x => .ofReal (weight s₁ s₂ m x)) ∧ ∑' x, ENNReal.ofReal (weight s₁ s₂ m x) ≠ 0 ∧
      ∑' x, ENNReal.ofReal (weight s₁ s₂ m x) ≠ ∞ := let ⟨_, h⟩ := gaussAt_prop h₁ h₂ m; eq_wP h
theorem gaussAt_map {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) :
    (gaussAt s₁ s₂ m).map ix = DG (blk 8 7 s₁ s₂) (ix m) := by
  obtain ⟨c, h⟩ := gaussAt_prop h₁ h₂ m
  refine (eq_wP (c := c) fun z => ?_).1
  rw [map_equiv_apply, h, weight, Equiv.apply_symm_apply]
theorem gaussAt_apply {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) (x : Pair) :
    gaussAt s₁ s₂ m x = DG (blk 8 7 s₁ s₂) (ix m) (ix x) := by rw [← gaussAt_map h₁ h₂, map_inj_apply ix.injective]
theorem gaussAt_ne_zero {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) (x : Pair) : gaussAt s₁ s₂ m x ≠ 0 := by
  obtain ⟨e, h0, h1⟩ := gaussAt_eq h₁ h₂ m
  rw [e, wP_apply h0 h1]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (weight_pos ..)).ne' (ENNReal.inv_ne_zero.2 h1)
attribute [local instance 2000] Classical.propDecidable in
theorem onCoset_eq {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (A : Mat) (m : RealPair) (w : Vec 8 Fq) :
    let f := fun x => if image A x = w then ENNReal.ofReal (weight s₁ s₂ m x) else 0
    onCoset A (gaussAt s₁ s₂ m) w = wP f ∧ ∑' x, f x ≠ 0 ∧ ∑' x, f x ≠ ∞ := by
  intro f
  obtain ⟨c, h⟩ := gaussAt_prop h₁ h₂ m
  obtain ⟨x, hx⟩ := image_surjective A w
  refine eq_wP (c := (∑' y, if image A y = w then gaussAt s₁ s₂ m y else 0)⁻¹ * c) fun y => ?_
  rw [onCoset, given_apply ⟨x, hx, gaussAt_ne_zero h₁ h₂ m x⟩, mul_assoc]
  refine congrArg _ ?_
  by_cases e : image A y = w
  · simp only [f, if_pos e, h]
  · simp only [f, if_neg e, mul_zero]
attribute [local instance 2000] Classical.propDecidable in
theorem onCoset_map {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (A : Mat) (m : RealPair) (w : Vec 8 Fq) :
    (onCoset A (gaussAt s₁ s₂ m) w).map ix = Hybrids.cond (DG (blk 8 7 s₁ s₂) (ix m)) (abar A · = vq w) := by
  obtain ⟨x, hx⟩ := image_surjective A w
  refine (eq_wP (c := (∑' y, if image A y = w then gaussAt s₁ s₂ m y else 0)⁻¹) fun z => ?_).1
  rw [map_equiv_apply, onCoset, given_apply ⟨x, hx, gaussAt_ne_zero h₁ h₂ m x⟩, image_eq_iff, gaussAt_apply h₁ h₂,
    Equiv.apply_symm_apply]
theorem width_pos {h V : ℕ} (hh : 0 < h) (hV : 0 < V) : 0 < √(h * (32 * V) : ℝ) ∧ 0 < √(h * V : ℝ) :=
  ⟨sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity)⟩

abbrev sig (V : ℕ) : Ix 8 7 → ℝ := blk 8 7 √((1 : ℕ) * (32 * V) : ℝ) √((1 : ℕ) * V : ℝ)
def shiftOf (D : ℕ) (c : Challenge) (N : Pair) : Ix 8 7 → ℝ := fun i => -ix (centre D c N) i
theorem nsq_shift {D V : ℕ} (hD : 0 < D) (hV : 0 < V) (c : Challenge) (N : Pair) :
    nsq (sig V) (shiftOf D c N) = 2 * (energy c N : ℝ) / (64 * D ^ 2 * V : ℕ) := by
  have h1 : √((1 : ℕ) * (32 * V) : ℝ) ^ 2 = 32 * V := by rw [sq_sqrt (by positivity)]; simp
  have h2 : √((1 : ℕ) * V : ℝ) ^ 2 = V := by rw [sq_sqrt (by positivity)]; simp
  simp only [nsq, sum_ix, shiftOf, ix_inl, ix_inr, Ring.blk_inl, Ring.blk_inr, Equiv.apply_symm_apply, centre,
    div_pow, h1, h2, energy]
  push_cast
  rw [mul_add, add_div, mul_sum, sum_div, ← mul_assoc, mul_sum, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp <;> ring
theorem inner_shift {D V : ℕ} (hD : 0 < D) (hV : 0 < V) (c : Challenge) (N x : Pair) :
    ∑ i, ((ix x i : ℤ) : ℝ) * shiftOf D c N i / sig V i ^ 2 = 2 * D * (cross c N x : ℝ) / (64 * D ^ 2 * V : ℕ) := by
  have h1 : √((1 : ℕ) * (32 * V) : ℝ) ^ 2 = 32 * V := by rw [sq_sqrt (by positivity)]; simp
  have h2 : √((1 : ℕ) * V : ℝ) ^ 2 = V := by rw [sq_sqrt (by positivity)]; simp
  simp only [sum_ix, shiftOf, ix_inl, ix_inr, Ring.blk_inl, Ring.blk_inr, Equiv.apply_symm_apply, centre,
    h1, h2, cross, dot]
  push_cast
  rw [mul_add, add_div, mul_sum, sum_div, ← mul_assoc, mul_sum, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp <;> ring
theorem good_omega {A : Mat} (hA : Good A) {V : ℕ} (hV : 0 < V) :
    GaussianHints.Good (abar A) (fun i => 941 / √(V : ℝ) * sig V i) (2 ^ (-110 : ℤ)) := by
  have e : (fun i => 941 / √(V : ℝ) * sig V i) = blk 8 7 (√32 * 941) 941 := by
    have hv : 0 < √(V : ℝ) := sqrt_pos.2 (by positivity)
    funext i; cases i <;> simp only [Ring.blk_inl, Ring.blk_inr, Nat.cast_one, one_mul]
    · rw [sqrt_mul (by norm_num)]; field_simp
    · field_simp
  rw [e]; exact hA
end Rime.Mldsa87.Constants
