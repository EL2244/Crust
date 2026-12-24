import Rime.Counted.Proof.Chain.Join
import Rime.Counted.Proof.Forgery.Cert
import Rime.Counted.Proof.Outer.MarkCert
open Rime.Counted.Forgery Rime.Counted.Outer
noncomputable section
namespace Rime.Counted.Join
variable (x : Caps)
def mark : Marking := ⟨29600, 0, 5, 83, { a := 136600000, β := 651, call := 17, bit := 437994, long := 1, op := 1, req := 1 },
  { a := 66200000, β := 650, call := 8, bit := 437994, long := 1 }, { verify := 5, calls := 5 }⟩
def turn : Turning := ⟨2400, 1, 5, 83, { op := { a := 2150 }, req := { a := 630200, β := 1, req := 1 }, call := { a := 80, call := 1 }, bit₀ := 1, bit₁ := 1 },
  { a := 1106000 }, { sign := 1, calls := 1 }, { key := 5, calls := 5 }⟩
def eufLast : Price := plus (Forgery.lifted certPrice) { a := 25400, β := 5 }
def euf : Turning := ⟨2 ^ 23 + 2 ^ 20, 1, 5, 83, { eufRates x with op := { a := 3600, req := 1 } }, eufLast, { sign := 1, calls := 1 }, { key := 5, calls := 5 }⟩
theorem mark_holds : mark.Holds x := ⟨_, _, marker_cert x, fun φ => by simp only [mark, markMove, Price.at, serving]; omega,
  fun φ => by simp only [mark, markOut, Price.at, serving]; omega⟩
theorem turn_holds : turn.Holds x (RelabelCert x) := ⟨_, _, relabel_cert x, fun φ => by simp only [turn, Price.at, serving]; omega,
  fun φ => by simp only [turn, Price.at, serving]; omega⟩
theorem euf_holds : (euf x).Holds x (EufCert x) := ⟨_, _, euf_cert x, fun φ => by simp only [euf, Price.at, serving]; omega, fun φ => by
  simp only [euf, eufLast, eufEnd, upper, plus, Price.at, serving, Nat.zero_max, Nat.add_zero]
  omega⟩
end Rime.Counted.Join
