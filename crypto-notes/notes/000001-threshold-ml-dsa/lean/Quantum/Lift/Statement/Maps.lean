import Quantum.Lift.Statement.Alone
/-! # Written forms of four maps of the solver with one oracle

The solver of Alone takes four maps by choice: parse, the test for a short string, the inverse of short, and the decoding of
answers in an unrolled circuit. Each is the inverse of a one-to-one map or the test for its range. Here each equals a written
map that reads its input place by place, and so does the test for a challenge, which the cells run at each query. Two
constants are chosen too: the point that an ended routine calls, and the challenge for an answer outside Ball, which the
published oracle never gives. No claim counts gates, so the cost is read from these definitions. -/
noncomputable section
namespace Quantum.Cells
open Classical Common Common.Ladder Function
/-- The 1,536 values of four bits in 768 bytes, the low half of each byte first. -/
def w1Decode (x : Bytes) : Vec 6 (ZMod 16) := fun i => (((x.getD (i.val / 2) 0).val / 16 ^ (i.val % 2) : ℕ) : ZMod 16)
/-- parse tests the length, cuts after 64 bytes and unpacks the rest. -/
def Parses : Prop := ∀ x, parse x = if x.length = 832 then some (x.take 64, w1Decode (x.drop 64)) else none
/-- A string is short if it has 48 bytes, and the inverse of short reads them. -/
def Shorts : Prop := ∀ x, (x ∈ Set.range two.short ↔ x.length = 48) ∧
  (x.length = 48 → invFun two.short x = fun i => x.getD i.val 0)
/-- Under a code with a decoder, a routine of an unrolled circuit goes on by the decoder. -/
def Decodes : Prop := ∀ (Q β V : Type) (R : Q → Type) (enc : (x : Q) → R x → V) (dec : (x : Q) → V → Option (R x)),
  (∀ x r v, dec x v = some r ↔ enc x r = v) →
  ∀ x (k : R x → Prog Q R β) v, Unrolled.onward enc (.ask x k) v = (dec x v).elim (.ask x k) k
/-- A vector is a challenge if each coefficient is -1, 0 or 1 and 49 are not 0. -/
def Counts : Prop := ∀ c : Fin 256 → ℤ,
  c ∈ Ball ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ (Finset.univ.filter fun i => c i ≠ 0).card = 49
/-- A code of challenges in bits under exclusive or: for each coefficient, whether it is not 0 and whether it is -1. -/
def bits (c : Challenge) : Fin 256 → ZMod 2 × ZMod 2 := fun i => (if c.1 i = 0 then 0 else 1, if c.1 i = -1 then 1 else 0)
def signs (v : Fin 256 → ZMod 2 × ZMod 2) : Fin 256 → ℤ := fun i => if (v i).1 = 0 then 0 else if (v i).2 = 0 then 1 else -1
attribute [local irreducible] Ball in
/-- Its decoder tests for a challenge, as in Counts, and refuses the pair of bits that no coefficient has. -/
def unbits (v : Fin 256 → ZMod 2 × ZMod 2) : Option Challenge :=
  if h : signs v ∈ Ball ∧ ∀ i, v i ≠ (0, 1) then some ⟨signs v, h.1⟩ else none
/-- The code is one to one, as Alone asks, and unbits decodes it, as Decodes asks. -/
def Bits : Prop := Injective bits ∧ ∀ c v, unbits v = some c ↔ bits c = v
def Maps : Prop := Parses ∧ Shorts ∧ Decodes ∧ Counts ∧ Bits
end Quantum.Cells
