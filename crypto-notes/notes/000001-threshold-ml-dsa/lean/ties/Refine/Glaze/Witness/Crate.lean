import Refine.Glaze.Statement.Crate
import Refine.Glaze.Witness.Carried
import Glaze.Game.Fixed.Series
import Glaze.Game.Proof.Closed
/-! # The premises of the joined claim hold together -/
namespace Refine.Glaze.Play
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

theorem crateMet : CrateMet := by
  intro ρ h
  obtain ⟨a, b, st⟩ := Fixed.Main.startsExist
  have f : ∀ ρ ∈ rows, ρ.T - 1 ≤ ρ.N := by simp [rows]
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Party ρ))) (n := ρ.T - 1) (by simpa using f ρ h)
  refine ⟨a, b, st, ⟨U, hU⟩, readable _ h, ?_, ?_, fun x κ p j => ?_, rfl, fun _ => .ret ([], []), fun _ => ⟨trivial, trivial⟩⟩
  rotate_left
  · exact (written_specified h (fun _ => True) le_rfl le_rfl (by norm_num [Numbers.total, Numbers.proved])).imp fun _ e => e.2
  · simpa [series, Setup.written] using Fixed.Main.newtonSteps ρ h a b st x κ p j
  show (Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 127 + (2 ^ 23 + 38) * 2 ^ 99) (2 * 2 ^ 99)).total ≤ 2 ^ 128
  norm_num [Numbers.total, Numbers.proved]

end Refine.Glaze.Play
