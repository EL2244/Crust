import Aggregate.Outer.Statement.FieldInstances
import Aggregate.Outer.Statement.Streams
/-! # Limb naming for the check on words

The general bound for the outer proof's check on words leaves three choices open: the length of lists, the naming of
E_2 and E_4 elements by limbs, and the group law on the outer hash's output values. This module names elements by their limbs, lowest first. -/
open Aggregate.Iop.Fields

open Classical

namespace Aggregate.Iop.CompileOuter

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

/-- The naming of elements of E_2 by pairs of words, as in section 3 of specs/aggregate-proof-system.md. The first word is
limb 0 and the second is limb 1, so the pair (a, b) names `Fields.of2 a b`. It is a bijection because `of2_bijective`
holds. -/
noncomputable def lowFirst2 : Word × Word ≃ E2 := Equiv.ofBijective _ of2_bijective

/-- The naming of elements of E_4 by four words, lowest limb first. The words v 0 to v 3 name `Fields.of4 (v 0) (v 1) (v
2) (v 3)`. It is a bijection because `of4_bijective` holds. -/
noncomputable def lowFirst4 : (Fin 4 → Word) ≃ E4 := Equiv.ofBijective _ of4_bijective

theorem lowFirst_limbs : (∀ a b : Word, lowFirst2 (a, b) = of2 a b) ∧
    ∀ v : Fin 4 → Word, lowFirst4 v = of4 (v 0) (v 1) (v 2) (v 3) :=
  ⟨fun a b => Equiv.ofBijective_apply _ of2_bijective (a, b),
    fun v => Equiv.ofBijective_apply _ of4_bijective v⟩

end Aggregate.Iop.CompileOuter
