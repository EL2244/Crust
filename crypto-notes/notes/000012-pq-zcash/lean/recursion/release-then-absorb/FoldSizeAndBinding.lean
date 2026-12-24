import Mathlib
open Finset
namespace FoldSizeBinding

/-! ## Arithmetic of level cuts and closed nodes -/
noncomputable def f (L S : ℝ) : ℝ := min S (2 * √(L * S))

theorem step_ge {L S X k : ℝ} (hL : 0 ≤ L) (hX : 0 ≤ X) (hk : 0 ≤ k) (h : S ≤ k * X) :
    2 * √(L * S) ≤ X + k * L := by
  have : √(L * S) ≤ (X + k * L) / 2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h hL, sq_nonneg (X - k * L)]
  linarith

theorem f_zero (L : ℝ) : f L 0 = 0 := by simp [f]

theorem f_mono {L : ℝ} (hL : 0 ≤ L) : Monotone (f L) := by
  intro a b h
  unfold f
  gcongr

theorem f_concave {L : ℝ} (hL : 0 ≤ L) : ConcaveOn ℝ (Set.Ici 0) (f L) := by
  have h1 : ConcaveOn ℝ (Set.Ici (0:ℝ)) (fun S => S) := concaveOn_id (convex_Ici 0)
  have h2 : ConcaveOn ℝ (Set.Ici (0:ℝ)) (fun S => (2 * √L) • √S) :=
    (Real.strictConcaveOn_sqrt.concaveOn).smul (by positivity)
  have := h1.inf h2
  convert this using 1
  funext S
  simp [f, Real.sqrt_mul hL, mul_assoc]

theorem f_subadd {L a b : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    f L (a + b) ≤ f L a + f L b := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    simp [h1, h2, f_zero]
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y → x / (x + y) * f L (x + y) ≤ f L x := by
    intro x y hx hy hxy
    have := (f_concave hL).2 (show x + y ∈ Set.Ici (0:ℝ) from hxy.le)
      (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_refl (0:ℝ)) (show 0 ≤ x / (x + y) by positivity)
      (show 0 ≤ y / (x + y) by positivity) (by field_simp)
    simp only [smul_eq_mul, mul_zero, add_zero, f_zero] at this
    rwa [div_mul_cancel₀ _ hxy.ne'] at this
  have h1 := key a b ha hb h
  have h2 := key b a hb ha (by linarith)
  rw [add_comm b a] at h2
  have : a / (a + b) * f L (a + b) + b / (a + b) * f L (a + b) = f L (a + b) := by field_simp
  linarith

/-- A level cut in batches, each left alone or folded with all k names written. -/
theorem level {ι : Type*} (s : Finset ι) {L : ℝ} (hL : 0 ≤ L) (S out : ι → ℝ)
    (hS : ∀ i ∈ s, 0 ≤ S i)
    (h : ∀ i ∈ s, S i ≤ out i ∨ ∃ k X, 0 ≤ k ∧ 0 ≤ X ∧ S i ≤ k * X ∧ X + k * L ≤ out i) :
    f L (∑ i ∈ s, S i) ≤ ∑ i ∈ s, out i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [f_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    refine (f_subadd hL (hS a (mem_insert_self _ _))
      (sum_nonneg fun i hi => hS i (mem_insert_of_mem hi))).trans (add_le_add ?_ ?_)
    · rcases h a (mem_insert_self _ _) with h | ⟨k, X, hk, hX, h1, h2⟩
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans ((step_ge hL hX hk h1).trans h2)
    · exact ih (fun i hi => hS i (mem_insert_of_mem hi)) (fun i hi => h i (mem_insert_of_mem hi))

theorem f_big {L x : ℝ} (hL : 0 < L) (hx : 1 ≤ x) : f L (4 * L * x) = 4 * L * √x := by
  have h1 : √(L * (4 * L * x)) = 2 * L * √x := by
    rw [show L * (4 * L * x) = (2 * L) ^ 2 * x by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have h2 : √x ≤ x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  unfold f
  rw [h1, min_eq_right] <;> nlinarith

theorem f_small {L S : ℝ} (hS : 0 ≤ S) (h : S ≤ 4 * L) : f L S = S := by
  unfold f
  apply min_eq_left
  have : S / 2 ≤ √(L * S) := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

theorem iter_big {L S : ℝ} (hL : 0 < L) (h : 4 * L ≤ S) (r : ℕ) :
    (f L)^[r] S = 4 * L * (S / (4 * L)) ^ ((1 / 2 : ℝ) ^ r) := by
  have hx : 1 ≤ S / (4 * L) := (one_le_div (by positivity)).2 h
  induction r with
  | zero => simp; field_simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, f_big hL (Real.one_le_rpow hx (by positivity)),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith), pow_succ]

theorem iter_small {L S : ℝ} (hS : 0 ≤ S) (h : S ≤ 4 * L) (r : ℕ) : (f L)^[r] S = S :=
  Function.iterate_fixed (f_small hS h) r

/-- r levels, each mapping content c i to at least f (c i). -/
theorem tower {L : ℝ} (hL : 0 ≤ L) (c : ℕ → ℝ) (r : ℕ) (h : ∀ i < r, f L (c i) ≤ c (i + 1)) :
    (f L)^[r] (c 0) ≤ c r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (f_mono hL (ih fun i hi => h i (by omega))).trans (h r (by omega))

/-- A closed node hands on V = U+L bits, an object of U bits and its commitment of L bits, and
absorbs strictly more than V. Then V >= 4L, so the object has U >= 3L bits. -/
theorem size_law_closed {L V : ℝ} (hL : 0 < L) (c : ℕ → ℝ) (r : ℕ) (hV : 0 ≤ V)
    (h : ∀ i < r, f L (c i) ≤ c (i + 1)) (hout : c r ≤ V) (hin : V < c 0) :
    4 * L ≤ V ∧ ∀ S0, 0 ≤ S0 → S0 ≤ c 0 → 4 * L * (S0 / (4 * L)) ^ ((1 / 2 : ℝ) ^ r) ≤ V := by
  have ht := (tower hL.le c r h).trans hout
  have hb : 4 * L ≤ c 0 := by
    by_contra hn
    rw [iter_small (by linarith) (by linarith)] at ht
    linarith
  rw [iter_big hL hb] at ht
  have hx : 1 ≤ c 0 / (4 * L) := (one_le_div (by positivity)).2 hb
  constructor
  · have := Real.one_le_rpow hx (show (0:ℝ) ≤ (1 / 2) ^ r by positivity)
    nlinarith
  · intro S0 h0 h1
    refine le_trans ?_ ht
    gcongr

/-- The bound 4L is tight: above it, one level absorbs more than it hands on. -/
theorem size_law_tight {L V : ℝ} (hL : 0 < L) (hV : 4 * L < V) : ∃ S, V < S ∧ f L S ≤ V := by
  refine ⟨V ^ 2 / (4 * L), by rw [lt_div_iff₀ (by positivity)]; nlinarith, (min_le_right _ _).trans ?_⟩
  have : L * (V ^ 2 / (4 * L)) = (V / 2) ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_sq (by linarith)]; linarith

/-- When one commitment is recomputed: X + (k-1)L < kX with k ≥ 2 forces X > L and more than 2L bits. -/
theorem size_law_two {L X k : ℝ} (hL : 0 ≤ L) (hk : 2 ≤ k) (h : X + (k - 1) * L < k * X) :
    L < X ∧ 2 * L < X + (k - 1) * L := by
  have : L < X := by nlinarith
  exact ⟨this, by nlinarith⟩

end FoldSizeBinding
#print axioms FoldSizeBinding.level
#print axioms FoldSizeBinding.size_law_closed
#print axioms FoldSizeBinding.size_law_tight
#print axioms FoldSizeBinding.size_law_two
