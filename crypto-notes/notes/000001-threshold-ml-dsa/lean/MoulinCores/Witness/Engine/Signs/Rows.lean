import MoulinCores.Witness.Engine.Signs.RowsTools
import MoulinCores.Witness.Engine.First.Honest.Plan

/-! # The premises of the signing runs are met on the rows 17 of 25 and 13 of 25

The supply is that of `Witness/Engine/Supply`, with 31 runs of the set-up and one of them for each party. The three hashes of the set-up are constant. Under the label of a
seed the keyed function writes the key, one of three numbers for the name, the set and the number of a key of pages into one digest, so streams repeat across
batches. Under all other labels it ignores its key. The KEM is a toy. So, by reading, the bounds are void on this supply. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Finset Function Classical SeedEngine Run.Frame Bytewise MoulinCores.Witness Run.Witness

theorem wide_second : Wide chained := by
  have e : chained.cellError = 77801 := by decide +kernel
  refine ⟨(by norm_num : 5 ≤ 11), fun i => ?_⟩
  have := eight_short (eight.seat i).2
  rw [e]
  change eight.above _ + 16 * (2 * 196 + 17) + _ ≤ _ ∧ _ + 16 * (2 * 196 + 17) + _ + eight.below _ < 8380417
  omega
theorem wide_first : Wide (Tagged.row Tagged.chains.dev) := by
  have e : (Tagged.row Tagged.chains.dev).cellError = 61421 := by decide +kernel
  refine ⟨(by norm_num : 5 ≤ 11), fun i => ?_⟩
  have := twelve_short (twelve.seat i).2
  rw [e]
  change twelve.above _ + 16 * (2 * 196 + 13) + _ ≤ _ ∧ _ + 16 * (2 * 196 + 13) + _ + twelve.below _ < 8380417
  omega

/-- **The second kind.** On the row 17 of 25 beside 8, at the widths of its chains and with batches of up to 128, the premises of the bounds and of the runs hold
together. -/
theorem second_fits : second.most = 128 ∧ second.tagged = false ∧ second.rings.Ok (bits 252) ∧ Furnished second chains :=
  ⟨rfl, rfl, second_supplied.2.2.1, furnished second_supplied.1 wide_second (by norm_num : 0 < 128)
    ⟨_, (exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 17) (by simp)).choose_spec.2⟩ (.refl _) second_supplied.2.2.2⟩
/-- **The first kind.** The same holds on the row 13 of 25 beside 12, with tags, all 25 holders as the panel and a tag key whose elements are zero. -/
theorem first_fits : first.most = 128 ∧ first.tagged ∧ (∀ c, (univ : Finset _) ⊆ first.preparers c) ∧ Wire.First.Ok first.rings (fun _ => univ) (bits 252) ∧
    (∃ χ : first.Weights, First.Honest.Zero χ) ∧ Furnished first Tagged.chains :=
  ⟨rfl, rfl, fun _ x _ => mem_univ (α := Fin 25) x, first_supplied.2.2.2.2.1, ⟨(0, 0), rfl, rfl⟩, furnished first_supplied.1 wide_first (by norm_num : 0 < 128)
    ⟨_, (exists_subset_card_eq (s := (univ : Finset (Fin 25))) (n := 13) (by simp)).choose_spec.2⟩ (.refl _) first_supplied.2.2.2.2.2⟩

end MoulinCores.Run.Signs
