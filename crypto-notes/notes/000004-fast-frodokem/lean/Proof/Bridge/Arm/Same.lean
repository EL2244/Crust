import Proof.Bridge.Same
import Proof.Model.Arm.Step

/-! # Equal states of the shared model of aarch64 and the working model -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core FrodoAsm.Arm

/-- The two states hold the same registers, zero flag and memory. -/
structure Rel (s : ArmState) (t : State) : Prop where
  gpr : ∀ r : BitVec 5, s.registers r = t.reg (if r = 31 then A64.spLoc else A64.xLoc r.toNat)
  vec : ∀ (r : BitVec 5) (l : Nat), l < 2 →
    (s.vregs r).extractLsb' (64 * l) 64 = t.reg (Loc.v r.toNat l)
  z : s.z = (t.reg A64.zLoc != 0)
  mem : s.memory = t.mem

end FrodoAsm.Bridge.Arm
