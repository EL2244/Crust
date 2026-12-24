import Faest.Spec.QGames
/-! A classical forger, rewritten to ask the random oracle only through the quantum register. -/
namespace Faest
variable {m : Nat} {S : Sig} {α : Type}

def xorPut (y : BitVec m) (w : Fin (2 ^ m)) : Fin (2 ^ m) := (BitVec.ofFin w ^^^ y).toFin
theorem xorPut_inv (y : BitVec m) (w) : xorPut y (xorPut y w) = w := by
  show ((BitVec.ofFin w ^^^ y) ^^^ y).toFin = w
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Measure bits `j - 1, …, 0` of the register. -/
def readBits (k : Nat → QProg S m (2 ^ m) α) : Nat → Nat → QProg S m (2 ^ m) α
  | 0, v => k v
  | j + 1, v => .measure (·.val.testBit j) fun b => readBits k j (2 * v + b.toNat)

/-- `Ctx.WSig`, with the length of an answer as a variable. -/
abbrev WS (m : Nat) : Sig := ⟨Ctx.WQ, fun | .ro _ => BitVec m | .sign _ => Option Bits⟩

/-- Ask every oracle query through the register, which holds `acc`. -/
def coherent : Prog (WS m) α → BitVec m → QProg (WS m) m (2 ^ m) α
  | .pure a, _ => .pure a
  | .unif n k, acc => .unif n fun i => coherent (k i) acc
  | .query (.sign msg) k, acc => .query (.sign msg) fun r => coherent (k r) acc
  | .query (.ro q) k, acc => .qquery (fun _ => q) xorPut (fun y w => ⟨rfl, xorPut_inv y w⟩)
      (readBits (fun v => coherent (k (BitVec.ofNat _ v ^^^ acc)) (BitVec.ofNat _ v)) m 0)

def Ctx.coherentForger (C : Ctx) (A : C.WForger) : C.QForger :=
  ⟨2 ^ C.P.M, fun pk => coherent (m := C.P.M) (A pk) 0⟩

end Faest
