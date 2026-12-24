import Aggregate.Outer.Statement.FieldInstances
import Aggregate.Outer.Statement.Streams
/-! # Lists as points, and elements named by their limbs

This module reads a finite list as a point or a table that is zero past its end. It also names each element of E_2 and
E_4 by its limbs in K, lowest limb first, as section 1 of specs/aggregate-proof-system.md fixes. It proves that these
namings are bijections, so every pair or quadruple of words is exactly one element. -/
open Aggregate.Iop.Fields

namespace Aggregate.Reader
open Aggregate.Iop

/-- `pt l` reads the list `l` as a point or a table indexed by natural numbers. Entry `i` is element `i` of `l`, or zero
if `i` lies past the end of `l`. The result does not record the length of `l`. -/
def pt {E : Type} [Zero E] (l : List E) : ℕ → E := fun i => l.getD i 0

theorem exists_word (k : K) : ∃ w : Word, word w = k := by
  obtain ⟨w, h1, h2⟩ := word_bijOn.surjOn (Set.mem_univ k)
  exact ⟨⟨w, h1⟩, h2⟩

theorem card_word : Nat.card Word = 2 ^ 64 := Nat.card_eq_fintype_card.trans (Fintype.card_fin _)

theorem of2_bijective : Function.Bijective fun p : Word × Word => of2 p.1 p.2 := by
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_word (limb2 z 0)
    obtain ⟨b, hb⟩ := exists_word (limb2 z 1)
    refine ⟨(a, b), ?_⟩
    show of2 a b = z
    rw [of2, ha, hb]
    exact (limbs2 z).symm
  · rw [card_E2, Nat.card_prod, card_word]
    norm_num

theorem of4_bijective :
    Function.Bijective fun v : Fin 4 → Word => of4 (v 0) (v 1) (v 2) (v 3) := by
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨fun z => ?_, ?_⟩
  · choose v hv using fun l : ℕ => exists_word (limb4 z l)
    refine ⟨fun l => v l, ?_⟩
    show of4 (v 0) (v 1) (v 2) (v 3) = z
    rw [of4, hv, hv, hv, hv]
    exact (limbs4 z).symm
  · rw [card_E4, Nat.card_fun, card_word, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num

/-- `e2` is the bijection from a pair of words to an element of E_2, built from `Fields.of2`. The first word is limb 0 and
the second is limb 1, as in section 1 of specs/aggregate-proof-system.md. -/
noncomputable def e2 : Word × Word ≃ E2 := Equiv.ofBijective _ of2_bijective
/-- `e4` is the bijection from four words to an element of E_4, built from `Fields.of4`. Word `l` of the argument is limb
`l`, lowest first, as in section 1 of specs/aggregate-proof-system.md. -/
noncomputable def e4 : (Fin 4 → Word) ≃ E4 := Equiv.ofBijective _ of4_bijective

theorem e2_apply (a b : Word) : e2 (a, b) = of2 a b := rfl
theorem e4_apply (v : Fin 4 → Word) : e4 v = of4 (v 0) (v 1) (v 2) (v 3) := rfl

end Aggregate.Reader
