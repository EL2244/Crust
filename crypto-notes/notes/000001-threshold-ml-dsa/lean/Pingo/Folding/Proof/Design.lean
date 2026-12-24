import Pingo.Folding.Statement.Design
import Pingo.Relation.Main

/-! # The relation of the design as a system -/
noncomputable section
namespace Pingo.Folding
open Finset Function Relation

/-- The place of an equation among the weights. -/
def place (ρ : Rule) : Fin 37 := .ofNat _ ρ.index
theorem place_bijective : Bijective place := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simpa using counts.2.1⟩
  have ha : a.index < 37 := counts.1.mapsTo (Set.mem_univ a)
  have hb : b.index < 37 := counts.1.mapsTo (Set.mem_univ b)
  refine counts.1.injOn (Set.mem_univ a) (Set.mem_univ b) ?_
  simpa [place, Fin.ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg Fin.val e
/-- The equation at each place. -/
def rule : Fin 37 ≃ Rule := (Equiv.ofBijective place place_bijective).symm

variable {F : Type} [Field F]

/-- The system of the relation. -/
def relationSystem (r : Coin.Row) (P : Public) (s : Shared F) (x : F) (μ : Fin 9 → F × F) : System F 37 9 where
  gap j := (rule j).sign * residue r P s (rule j)
  claim := claimOf r P s x
  weighs w := by
    have d : dot (2 ^ 9) (claimOf r P s x w).X (claimOf r P s x w).Y = ∑ p, X P s x p * Y P s (fun ρ => w (place ρ)) p := by
      rw [dot, show 2 ^ 9 = 512 from rfl, sum_range]
      exact sum_congr rfl fun p _ => by simp [claimOf, place]
    rw [d]
    refine (batch.2 F r P s (fun ρ => w (place ρ)) x).trans ?_
    rw [← rule.sum_comp]
    exact sum_congr rfl fun j _ => by rw [show place (rule j) = j from rule.symm_apply_apply j]
  mask := μ

theorem fromRelation : FromRelation := by
  intro F _ r P s
  refine ⟨fun x μ => ⟨relationSystem r P s x μ, rfl, rfl, fun h ρ => ?_, fun h j => ?_⟩, fun x w => ⟨funext fun i => ?_, rfl⟩⟩
  · have e : ((rule (rule.symm ρ)).sign : F) * residue r P s (rule (rule.symm ρ)) = 0 := h (rule.symm ρ)
    rw [Equiv.apply_symm_apply] at e
    have hs : ((ρ.sign : ℤ) : F) ≠ 0 := by rcases batch.1 ρ with x | x <;> simp [x]
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hs)
  · show ((rule j).sign : F) * residue r P s (rule j) = 0
    rw [residue, h (rule j), sub_self, mul_zero]
  · obtain ⟨a, b, -⟩ := lastPlace F P s 0 x
    simp only [claimOf]
    generalize X P s x = U, X P s 0 = V at a b
    by_cases e : i = 436
    · rw [e, update_self, dif_pos (by norm_num)]
      exact b
    · rw [update_of_ne e]
      split_ifs with h
      · rw [a, Pi.add_apply, Pi.single_eq_of_ne (fun z => e (congrArg Fin.val z)), add_zero]
      · rfl

end Pingo.Folding
