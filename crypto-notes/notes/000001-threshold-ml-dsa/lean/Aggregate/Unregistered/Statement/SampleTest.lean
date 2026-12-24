import Aggregate.Honest.Statement.RegistrationTest

/-! # The hash of a list on machine words. This file imports no library. -/

namespace Aggregate.Honest.Reg

/-- The hash at the tag 1 of a list, which is hashed after its count of words and with the length 0 in the state. -/
def counted (salt : List UInt64) (dom : Nat) (m : List UInt64) : List UInt64 :=
  let s := chain (m.length / 16) (m.length.toUInt64 :: m) ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, salt.getD 0 0,
    salt.getD 1 0, salt.getD 2 0, salt.getD 3 0, salt.getD 4 0, salt.getD 5 0, (1 : Nat).toUInt64 ^^^ (dom * 2 ^ 16).toUInt64,
    salt.getD 6 0⟩
  [s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6]

end Aggregate.Honest.Reg
