import MoulinHelped.Sealed.OnBytes.Refused.Statement
/-! # A witness: one command splits the two wins

The adversary sends an honest member one command to move the key to an empty committee, and then returns a fixed output. The set-up meets Fits. The positive chance
rests on one chosen table of the oracles and a zero key. The split is shown at level 0 alone, since above it one command
need not agree a move. -/
namespace MoulinHelped.Sealed.OnBytes.Refused.Witness
open Common Common.Threshold
open MoulinMajority
open MoulinHelped.Sessions (types)
/-- For some set-up that meets Fits and Apart, the chance is 0 at level 0 in the game as it stands, and it is above 0 at each level on the
stricter win. -/
def Splits : Prop := ∃ (G : Setup) (N : Setting G Unit) (a : Forgery (types G Unit)) (i : Party G),
  (Fits N.form 1024 1024 3 (2 ^ 128 + 4 * 2 ^ 59) (2 ^ 59) ∧ N.Apart) ∧ let A := Refused.spoil i a.origin ⟨0, ∅, 0⟩ (.attempts []) a
  forgeryOnBytes N 0 A = 0 ∧ ∀ level, 0 < strict N level A
end MoulinHelped.Sealed.OnBytes.Refused.Witness
