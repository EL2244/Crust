import Pingo.Engine.Proof.Shift
/-! Marginals of uniform draws given tests on independent parts. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Function Classical
open scoped ENNReal
variable {W X M : Type} [Fintype W] [Nonempty W]

/-- An involution on pairs redraws a part of a uniform value. -/
theorem mean_swap [Fintype X] [Nonempty X] (set : W → X → W) (get : W → X → X)
    (h1 : ∀ w x, set (set w x) (get w x) = w) (h2 : ∀ w x, get (set w x) (get w x) = x) (g : W → ℝ≥0∞) :
    mean (unif W) g = mean (unif W) fun w => mean (unif X) fun x => g (set w x) := by
  let e : W × X ≃ W × X := Involutive.toPerm (fun p => (set p.1 p.2, get p.1 p.2)) fun p => Prod.ext (h1 _ _) (h2 _ _)
  have h := mean_unif_equiv e fun p => g p.1
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-- A test on another part does not change the law of a value that reads one part. -/
theorem on_marginal (put : W → W → W) (inv : ∀ u w, put (put u w) (put w u) = u) {P Q : W → Prop} (f : W → M)
    (hP : ∀ u w, P (put u w) ↔ P u) (hQ : ∀ u w, Q (put u w) ↔ Q w) (hf : ∀ u w, f (put u w) = f u)
    (h : ∃ w, P w ∧ Q w) : (given (unif W) fun w => P w ∧ Q w).map f = (given (unif W) P).map f := by
  have key : ∀ g : M → ℝ≥0∞, (unif W).toOuterMeasure {w | P w ∧ Q w} * mean (given (unif W) fun w => P w ∧ Q w) (fun w => g (f w)) =
      (unif W).toOuterMeasure {w | P w} * mean (given (unif W) P) (fun w => g (f w)) * (unif W).toOuterMeasure {w | Q w} :=
    fun g => by
      rw [mul_mean_given, mul_mean_given, mean_swap put (fun u w => put w u) inv (fun u w => inv w u), ← mean_ind,
        ← mean_mul_const]
      refine mean_congr _ fun u _ => ?_
      rw [← mean_mul]
      refine mean_congr _ fun w _ => ?_
      simp only [hP, hQ, hf, ind]
      by_cases P u <;> by_cases Q w <;> simp [*]
  refine ext_mean fun g => ?_
  have one := key fun _ => 1
  simp only [mean_const, mul_one] at one
  refine (ENNReal.mul_right_inj (on_ne h) (event_ne_top _ _)).1 ?_
  rw [mean_map, mean_map, key, one]
  ring

theorem on_map {V : Type} [Fintype V] [Nonempty V] (g : W → V) (hg : (unif W).map g = unif V) (test : V → Prop) :
    (given (unif W) fun w => test (g w)).map g = given (unif V) test := by
  rw [← hg, Nunatak.Engine.Tools.givenMap]

theorem unif_coord {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (i : ι) :
    (unif (ι → β)).map (· i) = unif β := ext_mean fun g => by
  rw [mean_map, mean_swap (fun (w : ι → β) x => update w i x) (fun w _ => w i) (by simp) (by simp)]
  simp only [update_self, mean_const]

theorem unif_add' {β γ : Type} [Fintype β] [AddGroup β] (a : β) (f : β → γ) :
    (unif β).map (fun δ => f (a + δ)) = (unif β).map f := by
  conv_rhs => rw [← unif_map_add a, PMF.map_comp]
  rfl

end Pingo.Engine.Proof
