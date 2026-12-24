import LowerBounds.Joint.Proof.Order

/-! # Rectangles

A rectangle is a set of outcomes that is a product of sets, one for each input. Given a rectangle the inputs are still
independent, so a bound for independent inputs holds on it. A short sum of pieces is additive on a rectangle, and the
ranges of its pieces add up to at most its width. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Var

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- `A` is closed under taking one input from another of its points. -/
def Rect (A : Finset (∀ i, X i)) : Prop := ∀ ω ∈ A, ∀ ω' ∈ A, ∀ i, update ω i (ω' i) ∈ A

omit [∀ i, Fintype (X i)] in
theorem Rect.piecewise {A : Finset (∀ i, X i)} (hA : Rect A) {b : ∀ i, X i} (hb : b ∈ A) (ω : ∀ i, X i)
    (h : ∀ i, ∃ a ∈ A, a i = ω i) (s : Finset ι) : s.piecewise ω b ∈ A := by
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert i s hi ih =>
    obtain ⟨a, ha, e⟩ := h i
    rw [Finset.piecewise_insert, ← e]
    exact hA _ ih a ha i

omit [∀ i, Fintype (X i)] in
theorem Rect.mem {A : Finset (∀ i, X i)} (hA : Rect A) {b : ∀ i, X i} (hb : b ∈ A) (ω : ∀ i, X i)
    (h : ∀ i, ∃ a ∈ A, a i = ω i) : ω ∈ A := by
  simpa using hA.piecewise hb ω h univ

/-- A bound on the hidden variances that holds for all independent inputs mapped into `A` holds on `A`. -/
theorem transfer {w : ∀ i, X i → ℝ} (hw : IsDist w) {A : Finset (∀ i, X i)} (hA : Rect A) (S : Finset ι)
    (F R : (∀ i, X i) → ℝ)
    (H : ∀ (w' : ∀ i, X i → ℝ) (r : ∀ i, X i → X i), IsDist w' → (∀ ω : ∀ i, X i, (fun i => r i (ω i)) ∈ A) →
      ∑ h ∈ S, ∑ ω, pw w' ω * (F (fun i => r i (ω i)) - avg w' h (fun ω => F (fun i => r i (ω i))) ω) ^ 2 ≤
        ∑ ω, pw w' ω * R (fun i => r i (ω i))) :
    ∃ G : ι → (∀ i, X i) → ℝ, (∀ h ω x, G h (update ω h x) = G h ω) ∧
      ∑ h ∈ S, ∑ ω ∈ A, pw w ω * (F ω - G h ω) ^ 2 ≤ ∑ ω ∈ A, pw w ω * R ω := by
  classical
  set s : ι → ℝ := fun i => ∑ x, if ∃ a ∈ A, a i = x then w i x else 0 with hs
  have t0 : ∀ i x, 0 ≤ (if ∃ a ∈ A, a i = x then w i x else 0) := fun i x => by
    split_ifs; exacts [hw.nonneg i x, le_rfl]
  by_cases hz : (∃ i, s i = 0) ∨ A = ∅
  · have : ∀ ω ∈ A, pw w ω = 0 := fun ω hω => by
      rcases hz with ⟨i, hi⟩ | hz
      · have := (sum_eq_zero_iff_of_nonneg fun x _ => t0 i x).1 hi (ω i) (mem_univ _)
        rw [if_pos ⟨ω, hω, rfl⟩] at this
        exact prod_eq_zero (mem_univ i) this
      · simp [hz] at hω
    refine ⟨fun _ _ => 0, fun _ _ _ => rfl, le_of_eq ?_⟩
    rw [sum_eq_zero fun h _ => sum_eq_zero fun ω hω => by rw [this ω hω, zero_mul],
      sum_eq_zero fun ω hω => by rw [this ω hω, zero_mul]]
  push Not at hz
  obtain ⟨hs0, b, hb⟩ := hz
  have sp : ∀ i, 0 < s i := fun i => lt_of_le_of_ne (sum_nonneg fun x _ => t0 i x) (hs0 i).symm
  set w' : ∀ i, X i → ℝ := fun i x => (if ∃ a ∈ A, a i = x then w i x else 0) / s i with hw'
  set r : ∀ i, X i → X i := fun i x => if ∃ a ∈ A, a i = x then x else b i with hr
  have hd : IsDist w' := ⟨fun i x => div_nonneg (t0 i x) (sp i).le, fun i => by
    simp only [hw']; rw [← sum_div]; exact div_self (sp i).ne'⟩
  have hrA : ∀ ω : ∀ i, X i, (fun i => r i (ω i)) ∈ A := fun ω => hA.mem hb _ fun i => by
    simp only [hr]; split_ifs with h; exacts [h, ⟨b, hb, rfl⟩]
  have key : ∀ Φ : (∀ i, X i) → (∀ i, X i) → ℝ, ∑ ω ∈ A, pw w ω * Φ ω ω =
      (∏ i, s i) * ∑ ω, pw w' ω * Φ (fun i => r i (ω i)) ω := fun Φ => by
    rw [mul_sum, ← sum_subset (subset_univ A)]
    · refine sum_congr rfl fun ω hω => ?_
      have e1 : (fun i => r i (ω i)) = ω := funext fun i => by simp only [hr]; rw [if_pos ⟨ω, hω, rfl⟩]
      have e2 : pw w ω = (∏ i, s i) * pw w' ω := by
        simp only [pw, ← prod_mul_distrib, hw']
        exact prod_congr rfl fun i _ => by rw [if_pos ⟨ω, hω, rfl⟩, mul_div_cancel₀ _ (sp i).ne']
      rw [e1, e2, mul_assoc]
    · intro ω _ hω
      have : ¬ ∀ i, ∃ a ∈ A, a i = ω i := fun h => hω (hA.mem hb ω h)
      obtain ⟨i, hi⟩ := not_forall.1 this
      have : pw w' ω = 0 := prod_eq_zero (mem_univ i) (by simp only [hw']; rw [if_neg hi, zero_div])
      rw [this, zero_mul, mul_zero]
  refine ⟨fun h => avg w' h fun ω => F (fun i => r i (ω i)), fun h ω x => avg_indep w' h _ ω x, ?_⟩
  rw [key fun a _ => R a, sum_congr rfl fun h _ =>
    key fun a ω => (F a - avg w' h (fun ω => F (fun i => r i (ω i))) ω) ^ 2, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (H w' r hd hrA) (prod_nonneg fun i _ => (sp i).le)

omit [∀ i, Fintype (X i)] in
/-- On a rectangle, a short value that is congruent to a sum of pieces is a sum of pieces over the integers. -/
theorem additive {A : Finset (∀ i, X i)} (hA : Rect A) {q W a : ℤ} (hq : 2 * W < q) (y : ι → (∀ i, X i) → ℤ)
    (hy : ∀ i, ∀ ω ∈ A, ∀ ω' ∈ A, ω i = ω' i → y i ω = y i ω') (F : (∀ i, X i) → ℤ)
    (hF : ∀ ω ∈ A, F ω ≡ ∑ i, y i ω [ZMOD q]) (hI : ∀ ω ∈ A, a ≤ F ω ∧ F ω ≤ a + W) {b : ∀ i, X i} (hb : b ∈ A)
    {ω : ∀ i, X i} (hω : ω ∈ A) : F ω = F b + ∑ i, (F (update b i (ω i)) - F b) := by
  have key : ∀ s : Finset ι, F (s.piecewise ω b) = F b + ∑ i ∈ s, (F (update b i (ω i)) - F b) := by
    intro s
    have sup := hA.piecewise hb ω fun i => ⟨ω, hω, rfl⟩
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have su := hA b hb ω hω i
      have e1 : ∑ j, y j ((insert i s).piecewise ω b) - ∑ j, y j (s.piecewise ω b) =
          ∑ j, y j (update b i (ω i)) - ∑ j, y j b := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · subst hj
          rw [hy j _ (sup _) _ su (by simp), hy j _ (sup s) _ hb (by simp [Finset.piecewise, hi])]
        · rw [hy j _ (sup (insert i s)) _ (sup s) (by simp [Finset.piecewise, hj]),
            hy j _ su _ hb (update_of_ne hj _ _), sub_self, sub_self]
      have d := ((hF _ (sup (insert i s))).sub (hF _ (sup s))).sub ((hF _ su).sub (hF _ hb))
      rw [e1, sub_self] at d
      have i1 := hI _ (sup (insert i s)); have i2 := hI _ (sup s); have i3 := hI _ su; have i4 := hI _ hb
      have := Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.1 d) (by rw [abs_lt]; constructor <;> omega)
      rw [sum_insert hi]; omega
  simpa using key univ

omit [∀ i, Fintype (X i)] in
/-- The ranges of the pieces add up to at most the width. -/
theorem ranges {A : Finset (∀ i, X i)} (hA : Rect A) {q W a : ℤ} (hW : 0 ≤ W) (hq : 2 * W < q)
    (y : ι → (∀ i, X i) → ℤ) (hy : ∀ i, ∀ ω ∈ A, ∀ ω' ∈ A, ω i = ω' i → y i ω = y i ω') (F : (∀ i, X i) → ℤ)
    (hF : ∀ ω ∈ A, F ω ≡ ∑ i, y i ω [ZMOD q]) (hI : ∀ ω ∈ A, a ≤ F ω ∧ F ω ≤ a + W) :
    ∃ (lo : ι → (∀ i, X i) → ℤ) (r : ι → ℤ), (∀ h ω x, lo h (update ω h x) = lo h ω) ∧ (∀ h, 0 ≤ r h) ∧
      ∑ h, r h ≤ W ∧ ∀ h, ∀ ω ∈ A, lo h ω ≤ F ω ∧ F ω ≤ lo h ω + r h := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact ⟨fun _ _ => 0, fun _ => 0, fun _ _ _ => rfl, fun _ => le_rfl, by simpa using hW, by simp⟩
  set d : ∀ i, X i → ℤ := fun i x => F (update b i x) - F b with hd
  have add : ∀ ω ∈ A, F ω = F b + ∑ i, d i (ω i) := fun ω hω => additive hA hq y hy F hF hI hb hω
  choose mn mnA hmn using fun i => A.exists_min_image (fun ω => d i (ω i)) ⟨b, hb⟩
  choose mx mxA hmx using fun i => A.exists_max_image (fun ω => d i (ω i)) ⟨b, hb⟩
  refine ⟨fun h ω => F b + ∑ i ∈ univ.erase h, d i (ω i) + d h (mn h h), fun h => d h (mx h h) - d h (mn h h),
    fun h ω x => ?_, fun h => sub_nonneg.2 (hmn h _ (mxA h)), ?_, fun h ω hω => ?_⟩
  · beta_reduce
    rw [sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
  · have m1 := hA.mem hb (fun i => mx i i) fun i => ⟨_, mxA i, rfl⟩
    have m2 := hA.mem hb (fun i => mn i i) fun i => ⟨_, mnA i, rfl⟩
    have e1 := add _ m1; have e2 := add _ m2; have := hI _ m1; have := hI _ m2
    rw [sum_sub_distrib]; omega
  · have e := add ω hω
    rw [← add_sum_erase _ _ (mem_univ h)] at e
    have := hmn h ω hω; have := hmx h ω hω
    beta_reduce; omega

end LowerBounds.Joint.Var
