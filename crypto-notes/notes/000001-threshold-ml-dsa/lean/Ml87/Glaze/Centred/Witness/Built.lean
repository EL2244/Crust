import Ml87.Glaze.Centred.Proof.Check.Table
import Ml87.Glaze.Centred.Game.Proof.Keys
import Ml87.Glaze.Centred.Game.Statement.Reductions
/-! # Each list that passes CheckList has a team -/
namespace Ml87.Glaze.Centred.Witness
open Finset _root_.Glaze.Game _root_.Glaze.Game.Centred

/-- In the setting of each list that passes CheckList, some listed set has the size of a listed row. Such lists exist by `TableFits`. -/
theorem team_built : ∀ ρ ∈ rows, ∀ L : Listing ρ, L.Checks → ∀ cut, Nonempty (Team (L.setting cut)) := by
  intro ρ h L ok cut
  have size (r) : 0 < ((L.setting cut).row r).T' ∧ ((L.setting cut).row r).T' ≤ ρ.N :=
    have s := rows_signers _ (sized_mem h r)
    ⟨s.1, s.2.1⟩
  obtain ⟨r, m, -⟩ := ok.2.2.1
  have j : Fin ρ.N := ⟨0, (size r).1.trans_le (size r).2⟩
  rcases e : L.sets with _ | ⟨S, rest⟩
  · obtain ⟨S, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Fin ρ.N))) (n := ((L.setting cut).row r).T') (by simpa using (size r).2)
    exact ⟨⟨S, ⟨1, r, none, []⟩, ⟨c, m, .inl e⟩, j⟩⟩
  · have s : S ∈ L.sets := e ▸ List.mem_cons_self
    obtain ⟨t, m, z, hz, c⟩ := ok.2.2.2.2 S s
    refine ⟨⟨S, ⟨1, t, none, []⟩, ⟨c.trans ?_, m, .inr s⟩, j⟩⟩
    show z.T' = ((ρ.find t).getD ρ.size).T'
    rw [Option.mem_def.1 hz, Option.getD_some]

end Ml87.Glaze.Centred.Witness
