import Refine.Graupel.Proof.OtherKeys
/-! # The crate graupel on other keys: the theorems of Statement.Start -/
namespace Refine.Graupel.Main
open _root_.Graupel
theorem any_start : AnyStart ∧ AnySetup := ⟨anyStart_of parties, anySetup⟩
theorem carried_seeded : CarriedSeeded := Refine.Graupel.carried_seeded parties
theorem seeded_at_release : SeededAtRelease := fun D C ε A qH qS M n hC hε hE hA =>
  let ⟨b, g, i, le, m⟩ := carried_seeded D C A qH qS M n hA
  ⟨g, i, le, m.trans (add_le_add (_root_.Graupel.unforgeable_at_release D.E D.F D.T D.N C ε _ qH M D.sizes.2.1 D.sizes.2.2 hC hε hE b) le_rfl)⟩
theorem seeded_from_standard : SeededFromStandard := fun x u =>
  ⟨fun y v => seededWith ((release_from_standard x u).1 y v).1, fun p q S a b => seededWith ((release_from_standard x u).2 p q S a b)⟩
theorem start_tied : StartTied := fun D => ⟨fun _ _ _ => rfl, seeded_won D⟩
end Refine.Graupel.Main
