import Ml87.Glaze.Joined.Proof.Check.Main
import Ml87.Glaze.Joined.Proof.Session.Parts
import Ml87.Glaze.Joined.Statement.Reductions
/-! # Each list that passes CheckList has a team -/
namespace Glaze.Game.Joined
open Finset

/-- In the setting of each list that passes CheckList, some listed set has the size of a listed row. Such lists exist by `TableFits`. -/
theorem _root_.Ml87.Glaze.Joined.Witness.team_built : ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more heavy, Nonempty (Team (L.setting cut more heavy)) := by
  intro ρ h L ok cut more heavy
  have on := (listSound ρ h L ok cut more heavy).1
  have size (r) : 0 < (lineAt ρ r).T' ∧ (lineAt ρ r).T' ≤ ρ.N :=
    have s := lines_sizes _ (on.2 r)
    ⟨s.1.trans_le s.2.1, s.2.2.1⟩
  have ⟨r, m⟩ := List.exists_mem_of_ne_nil _ ok.2.1
  have j : Party ρ := ⟨0, (size r).1.trans_le (size r).2⟩
  rcases e : L.sets with _ | ⟨S, rest⟩
  · obtain ⟨S, -, c⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := (lineAt ρ r).T') (by simpa using (size r).2)
    exact ⟨⟨S, ⟨1, r, 0, []⟩, ⟨c, m, .inl e⟩, j⟩⟩
  · have s : S ∈ L.sets := e ▸ List.mem_cons_self
    obtain ⟨t, m, c⟩ := ok.2.2.2.2 S s
    exact ⟨⟨S, ⟨1, t, 0, []⟩, ⟨c, m, .inr s⟩, j⟩⟩

end Glaze.Game.Joined
