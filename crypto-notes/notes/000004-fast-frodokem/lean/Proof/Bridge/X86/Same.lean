import Proof.Bridge.Same
import Proof.Model.X86.Execute

/-! # States of the two models of x86-64, and the offsets of instructions -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core FrodoAsm.X86

/-- The two states hold the same registers, memory and zero flag. -/
structure Rel (s : X86State) (t : State) : Prop where
  gpr : ∀ r : BitVec 4, s.registers r = t.reg r.toNat
  vec : ∀ (r : BitVec 5) (l : Nat), l < 8 →
    (s.vregs r).extractLsb' (64 * l) 64 = t.reg (Loc.v r.toNat l)
  k : ∀ r : BitVec 3, s.opmasks r = t.reg (Loc.k r.toNat)
  zf : s.zf = (t.reg Loc.zf != 0)
  mem : s.memory = t.mem

/-- The offsets of the instructions of a code, read one after another. -/
inductive starts (mc : List Byte) : Nat → Prop
  | first : starts mc 0
  | next {o i n} : starts mc o → Isa.X86.decode (mc.drop o) = some (i, n) → o + n < mc.length →
      starts mc (o + n)

end FrodoAsm.Bridge.X86
