import Rime.Counted.Hedged.Proof.Cert
import Rime.Counted.Proof.Chain.Join
import Rime.Counted.Proof.Lattice.Vals
import Rime.Counted.Proof.Library.Game.Answer
import Rime.Counted.Proof.Library.Game.Open
import Rime.Counted.Proof.Library.MainLow
import Rime.Counted.Proof.Library.Replies.Answer
import Rime.Counted.Proof.Library.Replies.Lead
import Rime.Counted.Proof.Outer.MarkReply
import Rime.Counted.Proof.Sums.IdSign
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.KeyGeneration.ShellText
import Rime.Witness.Live.KeyEval
import Rime.Witness.Live.SignBase
open Rime.Counted.Forgery
noncomputable section
namespace Rime.Counted.Join
variable (x : Caps)
def hedLast : Price := plus (shedded (Forgery.lifted certPrice)) { a := 30800, β := 31 }
def hed : Turning := ⟨2 ^ 23 + 2 ^ 20 + 2 ^ 13, 2, 10, 100, { hedRates x with op := { a := 22600, req := 1 } }, hedLast,
  { sign := 1, calls := 1 }, { key := 5, calls := 5 }⟩
theorem hed_holds : (hed x).Holds x (HedCert x) := ⟨_, _, hed_cert x,
  fun φ => by simp only [hed, Price.at, serving, Nat.mul_add]; omega, fun φ => by
  simp only [hed, hedLast, hedEnd, upper, plus, Price.at, serving, Nat.zero_max, Nat.add_zero, Nat.mul_add]
  omega⟩
end Rime.Counted.Join
