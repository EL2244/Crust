import Graupel.Proof.Delivery.IdealJoin
import Graupel.Proof.Delivery.IdealXFactor
open Graupel.Reshare
/-! # Graupel: the chance that the challenge at rank 0 is good -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

theorem find_zero (f : Fin 16 → Bool) : (List.finRange 16).find? f = some 0 ↔ f 0 = true := by
  constructor
  · intro h; exact List.find?_some h
  · intro h; simp [List.finRange_succ, List.find?_cons, h]
/-- The first of the 16 challenges is good with chance goodShare. -/
theorem rank0_chance : challengeDraw.toOuterMeasure {p | ∃ jc ∈ p, jc.1 = 0} = ENNReal.ofReal goodShare := by
  rw [challengeDraw, PMF.toOuterMeasure_map_apply]
  have e : (fun c : Fin 16 → Challenge => (firstGood c).map fun j => (j, c j)) ⁻¹' {p | ∃ jc ∈ p, jc.1 = 0} =
      {c | ∀ l : Fin 16, (if l = 0 then GoodChallenge (c l) else True)} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨jc, hjc, h0⟩ l
      obtain ⟨j, hj, rfl⟩ := Option.mem_map.1 hjc
      simp only at h0
      subst h0
      have := (find_zero _).1 hj
      by_cases hl : l = 0
      · subst hl; simpa using this
      · simp [hl]
    · intro h
      have h0 := h 0
      simp only [if_true] at h0
      refine ⟨(0, c 0), Option.mem_map.2 ⟨0, (find_zero _).2 (by simpa using h0), rfl⟩, rfl⟩
  rw [e]
  have ch := Range.chance_each 16 (fun _ => (unif Out).map sampleInBall)
    (fun (l : Fin 16) c => if l = 0 then GoodChallenge c else True)
  unfold Range.chance at ch
  rw [ch, Fin.prod_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false]
  have one : ∀ i : Fin 15, ((unif Out).map sampleInBall).toOuterMeasure {_c | True} = 1 := fun _ => by
    rw [Set.setOf_true]; exact outer_one _
  rw [Finset.prod_congr rfl fun i _ => one i, Finset.prod_const_one, mul_one, PMF.toOuterMeasure_map_apply, goodShare,
    ENNReal.ofReal_toReal (outer_ne_top _ _)]
  rfl

end Graupel.Luck.Ideal
