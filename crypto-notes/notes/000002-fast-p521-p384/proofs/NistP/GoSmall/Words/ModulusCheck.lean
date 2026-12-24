import NistP.GoSmall.Words.ModulusCode
import NistP.GoSmall.Words.ModulusModel
/-! # The table of word functions, with those that the proofs add -/
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Cert.Inv

/-- −1/m modulo 2^64. -/
def negInv (m : Nat) : W := -(Nat.repeat (fun i => i * (2 - BitVec.ofNat 64 m * i)) 6 1)

/-- As `newModulus` counts; the check compares with the code. -/
def passesFor (b : Nat) : Nat := ((129 * b - 110 + 55) / 56 + 59) / 60

def base : Nat := code.length
/-- The place behind `i` lists of repeated passes for P-384 and `j` for P-521. -/
def behind (i j : Nat) : Nat := base + 32 + i * (passesFor 384 + 1) + j * (passesFor 521 + 1)
def qp384 : Parts := ⟨p384, 1, passesFor 384, 384, negInv p384.m, code.isZero.id, code.sub.id, code.divsteps.id, code.setWords.id, code.enter.id, code.leave.id, code.exactX_p384m.id,
  code.modX_p384m.id, code.update_p384m.id, code.inRange_p384m.id, code.reduce_p384m.id, code.tail_p384m.id, code.pass_p384m.id, code.inverse_p384m.id,
  code.inversePublic_p384m.id, behind 0 0, behind 1 0⟩
def qn384 : Parts := ⟨n384, 2 ^ 383, passesFor 384, 384, negInv n384.m, code.isZero.id, code.sub.id, code.divsteps.id, code.setWords.id, code.enter.id, code.leave.id, code.exactX_n384m.id,
  code.modX_n384m.id, code.update_n384m.id, code.inRange_n384m.id, code.reduce_n384m.id, code.tail_n384m.id, code.pass_n384m.id, code.inverse_n384m.id,
  code.inversePublic_n384m.id, behind 2 0, behind 3 0⟩
def qp521 : Parts := ⟨p521, 1, passesFor 521, 521, negInv p521.m, code.isZero.id, code.sub.id, code.divsteps.id, code.setWords.id, code.enter.id, code.leave.id, code.exactX_p521m.id,
  code.modX_p521m.id, code.update_p521m.id, code.inRange_p521m.id, code.reduce_p521m.id, code.tail_p521m.id, code.pass_p521m.id, code.inverse_p521m.id,
  code.inversePublic_p521m.id, behind 4 0, behind 4 1⟩
def qn521 : Parts := ⟨n521, 2 ^ 575, passesFor 521, 521, negInv n521.m, code.isZero.id, code.sub.id, code.divsteps.id, code.setWords.id, code.enter.id, code.leave.id, code.exactX_n521m.id,
  code.modX_n521m.id, code.update_n521m.id, code.inRange_n521m.id, code.reduce_n521m.id, code.tail_n521m.id, code.pass_n521m.id, code.inverse_n521m.id,
  code.inversePublic_n521m.id, behind 4 2, behind 4 3⟩

def Parts.more (q : Parts) : Table := repeats 37 q.pass q.rests q.passes ++ stops q.pass q.stopping q.passes
def table : Table := code ++ some stepFn :: repeats 3 base (base + 1) 30 ++ qp384.more ++ qn384.more ++ qp521.more ++ qn521.more

/-- The text as arm64 has it, or as the others. -/
def textOn (arm : Bool) : Edge.Program := if arm then textArm else text
theorem textOn_false : textOn false = text := if_neg nofun
theorem textOn_true : textOn true = textArm := if_pos rfl

end NistP.GoSmall.Words.Modulus
