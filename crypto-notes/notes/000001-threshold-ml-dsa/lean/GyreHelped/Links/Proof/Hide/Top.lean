import GyreHelped.Links.Proof.Hide.Join
import GyreHelped.Links.Proof.Hide.Opens
import GyreHelped.Links.Proof.Hide.Moves
import GyreHelped.Links.Proof.Hide.Scrub
import GyreHelped.Links.Proof.Hide.Guess
import GyreHelped.Links.Proof.Hide.Erase
/-! # Real links hide their keys -/
namespace GyreHelped.Links
theorem hides : Hides := fun N κ B S =>
  letI : Hide.Slots := ⟨S⟩
  Hide.hides_of Hide.opens Hide.moves Hide.scrubs Hide.guesses Hide.seldom Hide.erases N κ B
end GyreHelped.Links
