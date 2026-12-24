import MoulinCores.Proof.Lift.Basics
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The ring form of the top, and the greedy choice of columns -/
noncomputable section
namespace MoulinCores
open Common Finset Function Classical Matrix

theorem Lift.unmask_sub (t ϱ : Bool) {v n : ℤ} (h : n ∣ v - ϱ.toNat) : n ∣ unmask t ϱ v - t.toNat := by
  obtain ⟨c, hc⟩ := h
  refine ⟨(1 - 2 * (xor t ϱ).toNat) * c, ?_⟩
  have : ((xor t ϱ).toNat : ℤ) + (1 - 2 * (xor t ϱ).toNat) * ϱ.toNat = t.toNat := by cases t <;> cases ϱ <;> rfl
  simp only [unmask]
  linear_combination (1 - 2 * ((xor t ϱ).toNat : ℤ)) * hc + this

theorem ringTop : RingTop := by
  intro e r r₂ B l J ϱ v last I top carry h₁ h₂ h₃
  have lt : top < 16 := by
    have : I < 2 ^ (e.b + 4) := ZMod.val_lt _
    exact Nat.div_lt_of_lt_mul (by rw [pow_add] at this; omega)
  have c1 : carry ≤ 1 := by
    have p : 0 < 2 ^ e.cuts.sum := by positivity
    have a := Nat.mod_lt (I % 2 ^ e.b / 2 ^ (e.b + 4 - r₂)) p
    have b := Nat.mod_lt (J / 2 ^ (r - r₂)) p
    rw [show carry = _ from Lift.ripple_eq _ _ _ _ zero_le_one]
    exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by omega))
  have a₀ := Lift.unmask_sub (top.testBit 0) _ (h₁ 0)
  have a₁ := Lift.unmask_sub (top.testBit 1) _ (h₁ 1)
  have a₂ := Lift.unmask_sub (top.testBit 2) _ (h₁ 2)
  have a₃ := Lift.unmask_sub (carry = 1) _ h₂
  have t : (top : ℤ) = (top.testBit 0).toNat + 2 * (top.testBit 1).toNat + 4 * (top.testBit 2).toNat + 8 * (top.testBit 3).toNat := by
    generalize top = n at lt; interval_cases n <;> rfl
  have c : ((decide (carry = 1)).toNat : ℤ) = carry := by generalize carry = n at c1; interval_cases n <;> rfl
  have e' : e.arc r r₂ B l J = ((top + carry + (J / 2 ^ (r - 4) : ℕ) : ℤ) : ZMod 16) := by
    rw [Engine.arc]; push_cast; rfl
  rw [e', ZMod.intCast_eq_intCast_iff_dvd_sub, Fin.sum_univ_three, t, ← c]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at a₀ a₁ a₂ ⊢
  norm_num at a₀ a₁ a₂ ⊢
  omega

namespace Lift
variable {e : Engine}
instance : Fact q.Prime := ⟨by norm_num⟩

/-- What the list of picked columns keeps, after the columns `seen`. -/
def Picked (bad : Finset (Fin e.dealers)) (seen c : List (Fin e.dealers)) : Prop := (∀ d ∈ c, d ∉ bad) ∧ c.Nodup ∧
  LinearIndepOn Fq e.modQᵀ {x | x ∈ c} ∧ ∀ d ∈ seen, d ∉ bad → e.modQᵀ d ∈ Submodule.span Fq (e.modQᵀ '' {x | x ∈ c})
theorem picked_fold (bad : Finset (Fin e.dealers)) (l seen c : List (Fin e.dealers)) (h : Picked bad seen c) : Picked bad (seen ++ l)
    (l.foldl (fun c d => if d ∉ bad ∧ e.modQᵀ d ∉ Submodule.span Fq (e.modQᵀ '' {x | x ∈ c}) then c ++ [d] else c) c) := by
  induction l generalizing seen c with
  | nil => simpa using h
  | cons d l ih =>
    rw [List.foldl_cons, List.append_cons]
    refine ih _ _ ?_
    split_ifs with x
    · have s : {y | y ∈ c ++ [d]} = insert d {y | y ∈ c} := by ext y; simp [or_comm]
      have n : d ∉ c := fun m => x.2 (Submodule.subset_span ⟨d, m, rfl⟩)
      refine ⟨fun y hy => ?_, ?_, s ▸ h.2.2.1.insert x.2, fun y hy hb => ?_⟩
      · rcases List.mem_append.1 hy with m | m
        exacts [h.1 y m, List.mem_singleton.1 m ▸ x.1]
      · exact List.nodup_append.2 ⟨h.2.1, List.nodup_singleton d, fun a ha b hb => List.mem_singleton.1 hb ▸ fun e => n (e ▸ ha)⟩
      · rcases List.mem_append.1 hy with m | m
        · exact Submodule.span_mono (Set.image_mono fun z hz => List.mem_append_left _ hz) (h.2.2.2 y m hb)
        · exact Submodule.subset_span ⟨y, List.mem_append_right _ m, rfl⟩
    · refine ⟨h.1, h.2.1, h.2.2.1, fun y hy hb => ?_⟩
      rcases List.mem_append.1 hy with m | m
      · exact h.2.2.2 y m hb
      · obtain rfl := List.mem_singleton.1 m
        exact by_contra fun n => x ⟨hb, n⟩
theorem picked (bad : Finset (Fin e.dealers)) : Picked bad (List.finRange _) (e.pick bad) :=
  picked_fold bad _ [] [] ⟨by simp, List.nodup_nil, by simpa using linearIndepOn_empty Fq e.modQᵀ, by simp⟩
theorem pick_indep (bad : Finset (Fin e.dealers)) : LinearIndependent Fq fun i => e.modQᵀ ((e.pick bad).get i) :=
  (picked bad).2.2.1.comp (fun i => ⟨(e.pick bad).get i, List.get_mem ..⟩)
    fun _ _ h => List.nodup_iff_injective_get.1 (picked bad).2.1 (congrArg Subtype.val h)
theorem pick_spans {bad : Finset (Fin e.dealers)} (h : (e.pick bad).length = e.lines) :
    e.Spans bad fun l => (e.pick bad).get (l.cast h.symm) :=
  ⟨fun _ => (picked bad).1 _ (List.get_mem ..), (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    ((pick_indep bad).comp (Fin.cast h.symm) (Fin.cast_injective _)))⟩
theorem pick_length {bad : Finset (Fin e.dealers)} (h : ∃ c, e.Spans bad c) : (e.pick bad).length = e.lines := by
  obtain ⟨c, hc, hu⟩ := h
  have ind : LinearIndependent Fq fun l => e.modQᵀ (c l) := linearIndependent_cols_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu)
  refine le_antisymm (by simpa using (pick_indep bad).fintype_card_le_finrank) ?_
  have s : e.modQᵀ '' {x | x ∈ e.pick bad} = Set.range fun i => e.modQᵀ ((e.pick bad).get i) := by
    ext y
    exact ⟨fun ⟨x, m, h⟩ => let ⟨i, hi⟩ := List.mem_iff_get.1 m; ⟨i, (congrArg e.modQᵀ hi).trans h⟩, fun ⟨i, h⟩ => ⟨_, List.get_mem .., h⟩⟩
  have := linearIndependent_le_span_aux' _ ind (Set.range fun i => e.modQᵀ ((e.pick bad).get i))
    (by rintro _ ⟨l, rfl⟩; exact s ▸ (picked bad).2.2.2 _ (List.mem_finRange _) (hc l))
  exact (by simpa using this : e.lines ≤ _).trans (by simpa using Fintype.card_range_le fun i => e.modQᵀ ((e.pick bad).get i))
end Lift

end MoulinCores
