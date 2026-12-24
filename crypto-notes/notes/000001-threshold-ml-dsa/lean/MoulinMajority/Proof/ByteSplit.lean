import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
open Common
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
open scoped ENNReal

theorem split_law {α β : Type} (p : PMF α) (f : α → β) : p = (p.map f).bind fun b => given p (f · = b) := by
  ext a
  rw [PMF.bind_apply, tsum_eq_single (f a)]
  · by_cases ha : p a = 0
    · rw [ha]
      have : given p (f · = f a) a = 0 := by
        unfold given
        split_ifs with h
        · rw [PMF.filter_apply]; simp [ha]
        · exact ha
      rw [this, mul_zero]
    · have hs : ∃ x ∈ {x | f x = f a}, x ∈ p.support := ⟨a, rfl, (PMF.mem_support_iff _ _).2 ha⟩
      unfold given
      rw [dif_pos hs, PMF.filter_apply, PMF.map_apply]
      have e : (∑' b, if f a = f b then p b else 0) = ∑' b, ({x | f x = f a} : Set α).indicator p b := by
        refine tsum_congr fun b => ?_
        by_cases hb : f b = f a
        · simp [Set.indicator, hb]
        · simp [Set.indicator, hb, Ne.symm hb]
      rw [e, Set.indicator_of_mem (show a ∈ {x | f x = f a} from rfl)]
      have h0 : (∑' b, ({x | f x = f a} : Set α).indicator p b) ≠ 0 := by
        intro h
        exact ha (by have := (ENNReal.tsum_eq_zero.1 h) a; rwa [Set.indicator_of_mem (show a ∈ {x | f x = f a} from rfl)] at this)
      have h1 : (∑' b, ({x | f x = f a} : Set α).indicator p b) ≠ ⊤ :=
        ne_top_of_le_ne_top (PMF.tsum_coe_ne_top p) (ENNReal.tsum_le_tsum fun b => Set.indicator_le_self _ _ b)
      rw [mul_comm (p a), ← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
  · intro b hb
    unfold given
    split_ifs with h
    · rw [PMF.filter_apply, Set.indicator_of_notMem (show a ∉ {x | f x = b} from fun e => hb e.symm), zero_mul, mul_zero]
    · have : p.map f b = 0 := by
        rw [PMF.map_apply]; refine ENNReal.tsum_eq_zero.2 fun x => ?_
        split_ifs with e
        · exact (PMF.apply_eq_zero_iff _ _).2 fun hx => h ⟨x, e.symm, hx⟩
        · rfl
      rw [this, zero_mul]

end MoulinMajority.Byte
