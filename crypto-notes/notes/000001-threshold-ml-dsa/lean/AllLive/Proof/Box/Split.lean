import Common.Laws
import Common.Tools.Prog
/-! # A product of distributions splits into two products on complementary sets -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Function
open scoped ENNReal
variable {β : Type} {n : ℕ}

/-- The coordinates in `S`, with `d` elsewhere. -/
def keepOn (S : Finset (Fin n)) (d : β) (x : Fin n → β) : Fin n → β := fun i => if i ∈ S then x i else d
/-- The first argument in `S` and the second elsewhere. -/
def merge (S : Finset (Fin n)) (u v : Fin n → β) : Fin n → β := fun i => if i ∈ S then u i else v i
theorem each_split (p : Fin n → PMF β) (S : Finset (Fin n)) (d : β) :
    (each n p).map (fun x => (keepOn S d x, keepOn Sᶜ d x)) =
      (each n fun i => if i ∈ S then p i else PMF.pure d).bind fun u =>
        (each n fun i => if i ∈ S then PMF.pure d else p i).map (u, ·) := by
  ext ⟨u, v⟩
  rw [PMF.map_apply, PMF.bind_apply]
  simp only [PMF.map_apply]
  by_cases hu : ∀ i, i ∉ S → u i = d
  · by_cases hv : ∀ i, i ∈ S → v i = d
    · rw [tsum_eq_single (merge S u v) fun x hx => by
        rw [if_neg]; intro e; apply hx; funext i
        have e1 := congrFun (congrArg Prod.fst e) i; have e2 := congrFun (congrArg Prod.snd e) i
        simp only [keepOn, merge, Finset.mem_compl] at e1 e2 ⊢
        by_cases h : i ∈ S <;> simp_all]
      rw [if_pos (by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
          simp only [keepOn, merge, Finset.mem_compl] <;> by_cases h : i ∈ S <;> simp_all)]
      rw [tsum_eq_single u fun u' hu' => by
        rw [ENNReal.tsum_eq_zero.2 fun v' => by rw [if_neg fun e => hu' (congrArg Prod.fst e).symm], mul_zero]]
      rw [tsum_eq_single v fun v' hv' => by rw [if_neg fun e => hv' (congrArg Prod.snd e).symm]]
      rw [if_pos rfl, each_apply, each_apply, each_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ S
      · simp [merge, h, hv i h]
      · simp [merge, h, hu i h]
    · push_neg at hv; obtain ⟨i, hi, hvi⟩ := hv
      refine (ENNReal.tsum_eq_zero.2 fun x => ?_).trans (ENNReal.tsum_eq_zero.2 fun u' => ?_).symm
      · rw [if_neg]; intro e; apply hvi; have := congrFun (congrArg Prod.snd e) i; simp [keepOn, hi] at this; exact this
      · refine mul_eq_zero.2 (Or.inr (ENNReal.tsum_eq_zero.2 fun v' => ?_))
        by_cases e : (u, v) = (u', v')
        · rw [if_pos e, each_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [hi, if_true, PMF.pure_apply]
          rw [if_neg]; intro e'; apply hvi; rw [show v = v' from congrArg Prod.snd e]; exact e'
        · rw [if_neg e]
  · push_neg at hu; obtain ⟨i, hi, hui⟩ := hu
    refine (ENNReal.tsum_eq_zero.2 fun x => ?_).trans (ENNReal.tsum_eq_zero.2 fun u' => ?_).symm
    · rw [if_neg]; intro e; apply hui; have := congrFun (congrArg Prod.fst e) i; simp [keepOn, hi] at this; exact this
    · by_cases e : u = u'
      · subst e
        rw [each_apply, Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, if_false, PMF.pure_apply, if_neg hui]),
          zero_mul]
      · refine mul_eq_zero.2 (Or.inr (ENNReal.tsum_eq_zero.2 fun v' => ?_))
        rw [if_neg fun e' => e (congrArg Prod.fst e')]
end AllLive.Proof.Steps
