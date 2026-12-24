import Flurry.Witness.Claims
import Flurry.Proof.LineProof
import Flurry.Proof.SetMass
import Common.Tools.RingRot
import Common.MLDSA
import Common.Basic
/-! # Joins: true sums and equal pair keys give the right key and responses -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function

theorem plain_rot (g : ZMod 512) (x : Cover) : plain (rot g x) = rot g (plain x) := by
  funext i
  simp only [plain, Negacyclic.rot_apply]
  split_ifs <;> rfl
theorem sums : Sums := by
  intro G D r pad
  have e (v : Party G → Cover) : ∑ j ∈ D, rot (r j) (v j + pad j) - ∑ j ∈ D, rot (r j) (pad j) = ∑ j ∈ D, rot (r j) (v j) := by
    simp only [Common.rot_add, sum_add_distrib, add_sub_cancel_right]
  refine ⟨fun t => ?_, fun b hb x => ?_⟩ <;> rw [e]
  · induction D using Finset.induction_on with
    | empty => rfl
    | insert j D hj ih =>
      rw [sum_insert hj, sum_insert hj, ← ih (by simp only [Common.rot_add, sum_add_distrib, add_sub_cancel_right, implies_true])]
      exact congrArg (· + plain (∑ j ∈ D, rot (r j) (ofPlain (t j)))) (plain_rot (r j) (ofPlain (t j)))
  · clear e
    induction D using Finset.induction_on with
    | empty => funext i; simp [lowPart]
    | insert j D hj ih => rw [sum_insert hj, sum_insert hj, low_add hb, ih, low_rot hb, low_full hb]
theorem rot_smul {n : ℕ} (g : ZMod 512) (x : Fq) (v : Vec n Fq) : rot g (x • v) = x • rot g v := Common.scale_smul _ x v

/-- The masks of a set cancel: each pair's mask is added at its lower party and taken away at its higher one. -/
theorem masks_cancel (G : Setting) (S : Finset (Party G)) (M : Party G → Party G → Share) :
    ∑ i ∈ S, signed S i (fun j => if j ∈ S.erase i then M (min i j) (max i j) else 0) = 0 := by
  unfold signed
  rw [sum_sub_distrib, sub_eq_zero]
  have h1 : ∀ i ∈ S, ∑ j ∈ S with i < j, (if j ∈ S.erase i then M (min i j) (max i j) else 0) =
      ∑ j ∈ S with i < j, M i j := fun i hi => sum_congr rfl fun j hj => by
    have hj' := mem_filter.1 hj
    rw [if_pos (mem_erase.2 ⟨hj'.2.ne', hj'.1⟩), min_eq_left hj'.2.le, max_eq_right hj'.2.le]
  have h2 : ∀ i ∈ S, ∑ j ∈ S with j < i, (if j ∈ S.erase i then M (min i j) (max i j) else 0) =
      ∑ j ∈ S with j < i, M j i := fun i hi => sum_congr rfl fun j hj => by
    have hj' := mem_filter.1 hj
    rw [if_pos (mem_erase.2 ⟨hj'.2.ne, hj'.1⟩), min_eq_right hj'.2.le, max_eq_left hj'.2.le]
  rw [sum_congr rfl h1, sum_congr rfl h2]
  simp_rw [sum_filter]
  conv_rhs => rw [sum_comm]

theorem joins : Joins := by
  intro G D S s u r g y c M hq ht htn hS F v
  have hF : ∑ i ∈ S, weight S i • F i = ∑ j ∈ D, rot (r j) (s j) := by
    have e : ∀ i ∈ S, weight S i • F i = ∑ j ∈ D, rot (r j) (weight S i • (padded G.T j (s j) (u j) i + u j i)) :=
      fun i _ => by simp only [F, ← sum_add_distrib, smul_sum, rot_smul, Common.rot_add]
    rw [sum_congr rfl e, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← Common.rot_sum]
    congr 1
    exact ((rebuilds G.N G.T j (s j) (u j) hq ht htn).1 S hS)
  simp only [sum_add_distrib, ← Common.scale_sum]
  rw [hF, masks_cancel, add_zero]
end Flurry.Wit
