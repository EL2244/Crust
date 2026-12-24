import Pingo.Seeds.Statement.Toss
/-! # Names exist at each size -/
namespace Pingo.Seeds.Witness
open Finset Toss

/-- With `f + k` signers, each family of names can have `f` corrupt places. -/
theorem names_built (N : Type) (f k : ℕ) : ∃ D : Names N (f + k) f, ∀ n, #(D.corrupt n) = f :=
  have ⟨U, _, h⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (f + k)))) (n := f) (by simp)
  ⟨⟨fun _ => U, fun _ => ⟨U, h⟩, fun _ => subset_rfl⟩, fun _ => h⟩

end Pingo.Seeds.Witness
