import Whiteout.Proof.General.Games
/-! # Deferred nonces: means and convolution -/

open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Deferred
noncomputable def Ex {α : Type} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' a, p a * f a

lemma Ex_pure {α : Type} (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  unfold Ex
  rw [tsum_eq_single a (fun b hb => by simp [PMF.pure_apply, hb])]; simp

lemma Ex_bind {α β : Type} (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind g) f = Ex p fun a => Ex (g a) f := by
  unfold Ex
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

lemma Ex_map {α β : Type} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [PMF.map, Ex_bind]; congr 1; funext a; exact Ex_pure _ _

lemma Ex_mono {α : Type} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) :
    Ex p f ≤ Ex p g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · exact mul_le_mul_right (h a ha) _

lemma Ex_mul {α : Type} (p : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
    Ex p (fun a => c * f a) = c * Ex p f := by
  unfold Ex; rw [← ENNReal.tsum_mul_left]; congr 1; funext a; ring

lemma Pr_eq {α : Type} (p : PMF α) (E : α → Prop) : Pr p E = Ex p fun a => if E a then 1 else 0 := by
  unfold Pr Ex
  rw [PMF.toOuterMeasure_apply]; congr 1; funext a
  by_cases h : E a <;> simp [Set.indicator, h]

noncomputable def val {S : Type} (step : S → PMF S) (f : S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0 => f
  | k + 1 => fun s => Ex (step s) (val step f k)

lemma run_val {S : Type} (step : S → PMF S) (f : S → ℝ≥0∞) (init : PMF S) (n k : ℕ) :
    Ex (run step init n) (val step f k) = Ex init (val step f (n + k)) := by
  induction n generalizing k with
  | zero => simp [run]
  | succ n ih =>
    rw [run, Ex_bind]
    have := ih (k + 1)
    rw [show n + 1 + k = n + (k + 1) by ring, ← this]; rfl

section
set_option linter.unusedSectionVars false
variable {C Z : Type} [Fintype C] [DecidableEq C] [AddCommGroup Z]
noncomputable def S (μ : C → Z → ℝ≥0∞) (F : (C → Z) → ℝ≥0∞) : ℝ≥0∞ := ∑' u, (∏ c, μ c (u c)) * F u
noncomputable def δ0 : Z → ℝ≥0∞ := fun x => if x = 0 then 1 else 0
noncomputable def glue (c : C) (x : Z) (v : {j // j ≠ c} → Z) : C → Z := (Equiv.funSplitAt c Z).symm (x, v)

omit [Fintype C] [AddCommGroup Z] in
lemma glue_self (c : C) (x : Z) (v : {j // j ≠ c} → Z) : glue c x v c = x := by
  simp [glue, Equiv.funSplitAt, Equiv.piSplitAt]

omit [Fintype C] [AddCommGroup Z] in
lemma update_glue (c : C) (x y : Z) (v : {j // j ≠ c} → Z) :
    Function.update (glue c x v) c y = glue c y v := by
  funext j
  by_cases h : j = c
  · subst h; simp [glue_self]
  · simp [glue, Equiv.funSplitAt, Equiv.piSplitAt, h]

omit [AddCommGroup Z] in
lemma S_split (μ : C → Z → ℝ≥0∞) (c : C) (m : Z → ℝ≥0∞) (F : (C → Z) → ℝ≥0∞) :
    S (Function.update μ c m) F =
      ∑' v : {j // j ≠ c} → Z, (∏ j : {j // j ≠ c}, μ j (v j)) * ∑' x, m x * F (glue c x v) := by
  unfold S
  rw [← (Equiv.funSplitAt c Z).symm.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  congr 1; funext v
  rw [← ENNReal.tsum_mul_left]; congr 1; funext x
  change (∏ j, Function.update μ c m j (glue c x v j)) * F (glue c x v) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ c, Function.update_self, glue_self]
  have : ∏ j : {j // j ≠ c}, Function.update μ c m j (glue c x v j) = ∏ j : {j // j ≠ c}, μ j (v j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Function.update_of_ne j.2]
    simp [glue, Equiv.funSplitAt, Equiv.piSplitAt, j.2]
  rw [this]; ring

omit [AddCommGroup Z] in
lemma S_mono (μ : C → Z → ℝ≥0∞) {F F' : (C → Z) → ℝ≥0∞} (h : ∀ u, (∀ c, μ c (u c) ≠ 0) → F u ≤ F' u) :
    S μ F ≤ S μ F' := by
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases h0 : ∏ c, μ c (u c) = 0
  · simp [h0]
  · exact mul_le_mul_right (h u fun c hc => h0 (Finset.prod_eq_zero (Finset.mem_univ c) hc)) _

omit [AddCommGroup Z] in
lemma S_Ex {α : Type} (μ : C → Z → ℝ≥0∞) (p : PMF α) (F : α → (C → Z) → ℝ≥0∞) :
    S μ (fun u => Ex p fun a => F a u) = Ex p fun a => S μ (F a) := by
  unfold S Ex
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]; congr 1; funext a; congr 1; funext u; ring

lemma tsum_δ0 (f : Z → ℝ≥0∞) : ∑' x, δ0 x * f x = f 0 := by
  rw [tsum_eq_single 0 (fun b hb => by simp [δ0, hb])]; simp [δ0]

lemma S_δ0 (F : (C → Z) → ℝ≥0∞) : S (fun _ => δ0) F = F 0 := by
  unfold S
  rw [tsum_eq_single 0]
  · simp [δ0]
  · intro u hu
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hu
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simpa [δ0] using hc), zero_mul]

lemma S_const (μ : C → Z → ℝ≥0∞) (a : ℝ≥0∞) : S μ (fun _ => a) = (∏ c, ∑' x, μ c x) * a := by
  have key : ∀ A : Finset C, ∀ μ : C → Z → ℝ≥0∞, (∀ c, c ∉ A → μ c = δ0) →
      S μ (fun _ => a) = (∏ c ∈ A, ∑' x, μ c x) * a := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro μ h; obtain rfl : μ = fun _ => δ0 := funext fun c => h c (by simp); simp [S_δ0]
    | insert c A hc ih =>
      intro μ h
      have h1 := ih (Function.update μ c δ0) fun j hj => by
        by_cases e : j = c
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h j (by simp [e, hj])
      rw [S_split] at h1
      have h2 := S_split μ c (μ c) (fun _ => a)
      rw [Function.update_eq_self] at h2
      have h3 : ∏ j ∈ A, ∑' x, Function.update μ c δ0 j x = ∏ j ∈ A, ∑' x, μ j x :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (by rintro rfl; exact hc hj)]
      rw [h2, Finset.prod_insert hc, mul_assoc, ← h3, ← h1, ← ENNReal.tsum_mul_left]
      congr 1; funext v
      rw [tsum_δ0 (fun _ => a), ENNReal.tsum_mul_right]; ring
  exact key Finset.univ μ (by simp)
noncomputable def conv (m ν : Z → ℝ≥0∞) : Z → ℝ≥0∞ := fun y => ∑' x, m x * ν (y - x)

lemma tsum_conv (m ν f : Z → ℝ≥0∞) :
    ∑' y, conv m ν y * f y = ∑' x, m x * ∑' r, ν r * f (x + r) := by
  unfold conv
  simp only [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]; congr 1; funext x
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addLeft x).tsum_eq]
  congr 1; funext r; simp [mul_assoc]

lemma conv_ne_zero {m ν : Z → ℝ≥0∞} {y : Z} (h : conv m ν y ≠ 0) : ∃ x, m x ≠ 0 ∧ ν (y - x) ≠ 0 := by
  by_contra hn
  push Not at hn
  refine h (ENNReal.tsum_eq_zero.2 fun x => ?_)
  by_cases hx : m x = 0
  · simp [hx]
  · simp [hn x hx]

end
end Whiteout.General.Deferred
