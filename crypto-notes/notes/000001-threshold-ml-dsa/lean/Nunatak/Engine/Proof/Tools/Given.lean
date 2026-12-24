import Nunatak.Engine.Proof.Tools.Statement
import Nunatak.Proof.Mask.Defer
/-! # Conditioning: proofs

Each claim compares means: conditioning on a test of mass `m` multiplies each mean by `m` into a mean over the passing values
(`mul_mean_given`), and a mass that is neither zero nor infinite cancels. -/
noncomputable section
namespace Nunatak.Engine.Tools
open Classical Function Common
open scoped ENNReal

theorem givenMap : GivenMap := by
  intro β γ p g test
  have hm : (p.map g).toOuterMeasure {y | test y} = p.toOuterMeasure {x | test (g x)} := by
    rw [PMF.toOuterMeasure_map_apply]; rfl
  by_cases h0 : p.toOuterMeasure {x | test (g x)} = 0
  · rw [given_of_null (by rw [hm]; exact h0), given_of_null h0]
  · have htop : p.toOuterMeasure {x | test (g x)} ≠ ⊤ := by
      rw [← mean_ind]; exact mean_ind_ne_top _ _
    refine ext_mean fun φ => ?_
    rw [mean_map]
    refine (ENNReal.mul_right_inj h0 htop).1 ?_
    have e1 := mul_mean_given (p.map g) test φ
    have e2 := mul_mean_given p (fun x => test (g x)) (fun x => φ (g x))
    rw [hm, mean_map] at e1
    rw [e1, e2]

theorem givenGiven : GivenGiven := by
  intro β p A B hAB
  have hAB' : p.toOuterMeasure {x | A x ∧ B x} ≠ ⊤ := by
    rw [← mean_ind]; exact mean_ind_ne_top _ _
  have e0 : p.toOuterMeasure {x | A x} * (given p A).toOuterMeasure {x | B x} = p.toOuterMeasure {x | A x ∧ B x} := by
    rw [← mean_ind (given p A), mul_mean_given, ← mean_ind]
    refine mean_congr _ fun x _ => ?_
    by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb, ind]
  refine ext_mean fun φ => ?_
  refine (ENNReal.mul_right_inj hAB hAB').1 ?_
  rw [mul_mean_given p (fun x => A x ∧ B x) φ, ← e0, mul_assoc, mul_mean_given, mul_mean_given]
  refine mean_congr _ fun x _ => ?_
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

theorem givenSplit : GivenSplit := by
  intro β γ p A f hA
  have key := congrArg (PMF.map fun x => (f x, x)) (Nunatak.bind_given_fiber (given p A) f)
  rw [PMF.map_bind] at key
  rw [← key]
  refine bind_congr_support _ fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  have hy' : (given p A).toOuterMeasure {x' | f x' = f x} ≠ 0 := event_ne_zero_iff.2 ⟨x, rfl, hx⟩
  have hpy : p.toOuterMeasure {x' | A x' ∧ f x' = f x} ≠ 0 :=
    event_ne_zero_iff.2 ⟨x, ⟨given_passes hA hx, rfl⟩, support_given_subset hx⟩
  have gg : given (given p A) (fun x' => f x' = f x) = given p (fun x' => A x' ∧ f x' = f x) :=
    givenGiven p A _ hpy
  rw [← gg, PMF.map, PMF.map]
  refine bind_congr_support _ fun x' hx' => ?_
  simp only [Function.comp_apply, given_passes hy' hx']

theorem givenImage : GivenImage := by
  intro β γ δ p Ψ μ y hμ
  subst hμ
  rw [givenMap p Ψ (fun z => z.1 = y), PMF.map_comp]
  rfl

end Nunatak.Engine.Tools
