import MoulinTables.Witness.Wire.Rings
import MoulinTables.Witness.Rows

/-! # The premises of the claims on messages hold together on two rows -/
noncomputable section
namespace MoulinTables.Wire.Witness
open Common Finset
open MoulinTables.Witness (large small rows_ok)

/-- **On the rows 17 of 25 beside 8 and 3 of 4 beside 1** the profile is in bounds, rings as in proofs/frazil.md meet the premises at `2^-256`, and a set of `f`
parties exists. One slot takes `l = 260` or 256, and more slots take `l = 256`. -/
theorem premises_met : ∀ x ∈ [(large, 260, 1), (large, 256, 1), (large, 256, 9), (small, 260, 1), (small, 256, 2)], x.1.Ok ∧
    (∃ R : Rings x.1, R.Ok (MoulinCores.bits 256) ∧ AsInText R x.2.1 x.2.2) ∧ ∃ C' : Finset x.1.Party, #C' = x.1.f := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have some (p : Profile) (h : p.f ≤ p.N) : ∃ C' : Finset p.Party, #C' = p.f :=
    (exists_subset_card_eq (s := univ) (by simpa using h)).imp fun _ h => h.2
  rcases hx with rfl | rfl | rfl | rfl | rfl
  exacts [⟨rows_ok.1, rings_exist large 5 260 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), some _ (by decide)⟩,
    ⟨rows_ok.1, rings_exist large 8 256 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), some _ (by decide)⟩,
    ⟨rows_ok.1, rings_exist large 8 256 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), some _ (by decide)⟩,
    ⟨rows_ok.2.1, rings_exist small 5 260 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), some _ (by decide)⟩,
    ⟨rows_ok.2.1, rings_exist small 8 256 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), some _ (by decide)⟩]

end MoulinTables.Wire.Witness
