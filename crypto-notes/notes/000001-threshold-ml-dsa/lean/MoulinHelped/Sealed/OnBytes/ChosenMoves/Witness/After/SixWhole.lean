import MoulinHelped.Proof.LinkCoreAll
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixEarly
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixLate
import MoulinHelped.Witness.Runs.KeyAlgLined
import MoulinHelped.Witness.Runs.RestFitsShare
/-! # The messages of all rounds of the batch -/
open MoulinMajority
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Six.Script
open MoulinHelped.Linking
variable {t : Task Tri}

def wholeB (t : Task Tri) (a b : ℕ → Sit → Message Tri) (n : ℕ) : Sit → Message Tri := if n < passAt t then a n else b (n - passAt t)
theorem whole_early {a b} (n) (u : n < passAt t) : wholeB t a b n = a n := if_pos u
theorem whole_late {a b} (n) : wholeB t a b (passAt t + n) = b n := by rw [wholeB, if_neg (by omega), Nat.add_sub_cancel_left]
end MoulinHelped.ByteMove.Six.Script
