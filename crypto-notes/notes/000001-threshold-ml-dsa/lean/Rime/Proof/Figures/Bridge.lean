import Common.Laws
import Common.Tools.GaussTheta
import Rime.Proof.Figures.Spec
import Rime.Proof.Lemmas.Gaussian.HintSplitR2
open Common Rime.Lemmas Rime.Lemmas.GaussianHints
noncomputable section
namespace Rime.Constants
open Classical Finset Shared.Games Real
open scoped ENNReal
open Rime.Lemmas.Ring (Ix Vq Abar blk)
open Rime.Lemmas.Hybrids (wP DG nsq rho SR)
variable {α β S : Type}

def ix : Vec 5 S × Vec 6 S ≃ (Ix 6 5 → S) where
  toFun x := Sum.elim (fun p => x.1 (finProdFinEquiv p)) fun p => x.2 (finProdFinEquiv p)
  invFun z := (fun i => z (.inl (finProdFinEquiv.symm i)), fun i => z (.inr (finProdFinEquiv.symm i)))
  left_inv x := by ext i <;> simp
  right_inv z := by funext i; cases i <;> simp
@[simp] theorem ix_inl (x : Vec 5 S × Vec 6 S) (p) : ix x (.inl p) = x.1 (finProdFinEquiv p) := rfl
@[simp] theorem ix_inr (x : Vec 5 S × Vec 6 S) (p) : ix x (.inr p) = x.2 (finProdFinEquiv p) := rfl
theorem ix_add [Add S] (x y : Vec 5 S × Vec 6 S) : ix (x + y) = ix x + ix y := by funext i; cases i <;> rfl
theorem ix_zero [Zero S] : ix (0 : Vec 5 S × Vec 6 S) = 0 := by funext i; cases i <;> rfl
theorem ix_sum [AddCommMonoid S] {κ : Type} (s : Finset κ) (f : κ → Vec 5 S × Vec 6 S) :
    ix (∑ k ∈ s, f k) = ∑ k ∈ s, ix (f k) := by
  induction s using Finset.induction_on with
  | empty => simpa using ix_zero
  | insert a s h ih => rw [sum_insert h, sum_insert h, ix_add, ih]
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
  rw [abar, Ring.Abar_apply]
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
    wP f x = f x * (∑' x, f x)⁻¹ := split_wP_apply f h0 h1 x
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
theorem after_apply {p : PMF α} {k : α → PMF β} {y : β} (h : p.bind k y ≠ 0) (x : α) :
    after p k (· = y) x = (p.bind k y)⁻¹ * (p x * k x y) := by
  have hs : (∑' z : α × β, if z.2 = y then (p.bind fun x => (k x).map (x, ·)) z else 0) = p.bind k y := by
    rw [ENNReal.tsum_prod', PMF.bind_apply]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single y fun b hb => if_neg hb, if_pos rfl, bind_pair_apply]
  obtain ⟨a, ha⟩ : ∃ a, p a * k a y ≠ 0 := by
    by_contra hn; push Not at hn; exact h (by rw [PMF.bind_apply]; simp [hn])
  have hex : ∃ z : α × β, z.2 = y ∧ (p.bind fun x => (k x).map (x, ·)) z ≠ 0 := ⟨(a, y), rfl, by rwa [bind_pair_apply]⟩
  rw [after, PMF.map_apply, tsum_eq_single (x, y)]
  · rw [if_pos rfl, given_apply hex, hs, if_pos rfl, bind_pair_apply]
  · rintro ⟨a, b⟩ hz
    split_ifs with e
    · obtain rfl : x = a := e
      rw [given_apply hex, if_neg fun e' => hz (by simp_all), mul_zero]
    · rfl
theorem map_inj_apply {f : α → β} (hf : Function.Injective f) (p : PMF α) (x : α) : p.map f (f x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x fun y hy => if_neg fun e => hy (hf e).symm, if_pos rfl]
theorem map_equiv_apply (e : α ≃ β) (p : PMF α) (y : β) : p.map e y = p (e.symm y) := by
  rw [← map_inj_apply e.injective, e.apply_symm_apply]
theorem moment_map_equiv (a : ℝ) (e : α ≃ β) (p q : PMF α) : moment a (p.map e) (q.map e) = moment a p q := by
  unfold moment; rw [← e.tsum_eq]; simp only [map_inj_apply e.injective]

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
  simp only [nsq, sum_ix, ix_inl, ix_inr, Ring.blk_inl, Ring.blk_inr, Equiv.apply_symm_apply, neg_add, add_div,
    ← sum_neg_distrib, sum_div]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine sum_congr rfl fun i _ => ?_ <;> field_simp
theorem gaussAt_eq {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) :
    gaussAt s₁ s₂ m = wP (fun x => .ofReal (weight s₁ s₂ m x)) ∧ ∑' x, ENNReal.ofReal (weight s₁ s₂ m x) ≠ 0 ∧
      ∑' x, ENNReal.ofReal (weight s₁ s₂ m x) ≠ ∞ := let ⟨_, h⟩ := gaussAt_prop h₁ h₂ m; eq_wP h
theorem gaussAt_map {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) :
    (gaussAt s₁ s₂ m).map ix = DG (blk 6 5 s₁ s₂) (ix m) := by
  obtain ⟨c, h⟩ := gaussAt_prop h₁ h₂ m
  refine (eq_wP (c := c) fun z => ?_).1
  rw [map_equiv_apply, h, weight, Equiv.apply_symm_apply]
theorem gaussAt_apply {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) (x : Pair) :
    gaussAt s₁ s₂ m x = DG (blk 6 5 s₁ s₂) (ix m) (ix x) := by rw [← gaussAt_map h₁ h₂, map_inj_apply ix.injective]
theorem gaussAt_ne_zero {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (m : RealPair) (x : Pair) : gaussAt s₁ s₂ m x ≠ 0 := by
  obtain ⟨e, h0, h1⟩ := gaussAt_eq h₁ h₂ m
  rw [e, wP_apply h0 h1]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (weight_pos ..)).ne' (ENNReal.inv_ne_zero.2 h1)
attribute [local instance 2000] Classical.propDecidable in
theorem onCoset_eq {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (A : Mat) (m : RealPair) (w : Vec 6 Fq) :
    let f := fun x => if Common.image A x = w then ENNReal.ofReal (weight s₁ s₂ m x) else 0
    onCoset A (gaussAt s₁ s₂ m) w = wP f ∧ ∑' x, f x ≠ 0 ∧ ∑' x, f x ≠ ∞ := by
  intro f
  obtain ⟨c, h⟩ := gaussAt_prop h₁ h₂ m
  obtain ⟨x, hx⟩ := image_surjective A w
  refine eq_wP (c := (∑' y, if Common.image A y = w then gaussAt s₁ s₂ m y else 0)⁻¹ * c) fun y => ?_
  rw [onCoset, given_apply ⟨x, hx, gaussAt_ne_zero h₁ h₂ m x⟩, mul_assoc]
  refine congrArg _ ?_
  by_cases e : Common.image A y = w
  · simp only [f, if_pos e, h]
  · simp only [f, if_neg e, mul_zero]
attribute [local instance 2000] Classical.propDecidable in
theorem onCoset_map {s₁ s₂ : ℝ} (h₁ : 0 < s₁) (h₂ : 0 < s₂) (A : Mat) (m : RealPair) (w : Vec 6 Fq) :
    (onCoset A (gaussAt s₁ s₂ m) w).map ix = Hybrids.cond (DG (blk 6 5 s₁ s₂) (ix m)) (abar A · = vq w) := by
  obtain ⟨x, hx⟩ := image_surjective A w
  refine (eq_wP (c := (∑' y, if Common.image A y = w then gaussAt s₁ s₂ m y else 0)⁻¹) fun z => ?_).1
  rw [map_equiv_apply, onCoset, given_apply ⟨x, hx, gaussAt_ne_zero h₁ h₂ m x⟩, image_eq_iff, gaussAt_apply h₁ h₂,
    Equiv.apply_symm_apply]
theorem width_pos {h V : ℕ} (hh : 0 < h) (hV : 0 < V) : 0 < √(h * (32 * V) : ℝ) ∧ 0 < √(h * V : ℝ) :=
  ⟨sqrt_pos.2 (by positivity), sqrt_pos.2 (by positivity)⟩

abbrev sig (V : ℕ) : Ix 6 5 → ℝ := blk 6 5 √((1 : ℕ) * (32 * V) : ℝ) √((1 : ℕ) * V : ℝ)
def shiftOf (D : ℕ) (c : Challenge) (N : Pair) : Ix 6 5 → ℝ := fun i => -ix (centre D c N) i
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
theorem good_omega {A : Mat} (hA : Good A) (s : Shape) (hV : 0 < s.V) :
    GaussianHints.Good (abar A) (fun i => s.ω * sig s.V i) eps := by
  have e : (fun i => s.ω * sig s.V i) = blk 6 5 (√32 * 1183) 1183 := by
    have hv : 0 < √(s.V : ℝ) := sqrt_pos.2 (by positivity)
    funext i; cases i <;> simp only [Ring.blk_inl, Ring.blk_inr, Shape.ω, Nat.cast_one, one_mul]
    · rw [sqrt_mul (by norm_num)]; field_simp
    · field_simp
  rw [e]; exact hA
end Rime.Constants
