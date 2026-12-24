import Mathlib.Algebra.BigOperators.Group.Finset.Basic
/-! A sum over the 16,368 orbits of the slot characters, evaluated by the kernel. -/
namespace EitherOrderSigning.ManyMessageSet.Slots
/-- 2 ^ 20 (1 + min(1, q / (128 m))) rounded up, where m / (4 q) ≤ sin(π r / q) -/
def fac (r : ℕ) : ℕ :=
  let mn (a b : ℕ) := cond (Nat.ble a b) a b
  let t := mn r (Nat.sub 8380417 r)
  Nat.add 1048576 (mn 1048576 (Nat.add (Nat.div 68652376064 (mn (Nat.mul 12 t) (Nat.add 8380417 (Nat.mul 6 t)))) 1))
/-- 2 ^ 30 times the product of the first n factors on the orbit of z, rounded up -/
noncomputable def orbit (z n : ℕ) : ℕ :=
  Nat.rec 1073741824 (fun j a => Nat.add (Nat.shiftRight (Nat.mul a (fac (Nat.mod (Nat.mul z (Nat.mod (Nat.pow 1753 j) 8380417)) 8380417))) 20) 1) n
noncomputable def orbits (k n : ℕ) : ℕ := Nat.rec 0 (fun a s => Nat.add s (orbit (Nat.mod (Nat.pow 10 (Nat.add k a)) 8380417) 256)) n
end EitherOrderSigning.ManyMessageSet.Slots
