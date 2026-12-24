import Potluck.Spec.SingleStatement
/-! # The single-signer bound in closed form (proved in `Potluck/Single/Closed.lean`) -/
namespace Faest

/-- `preBound`, with `ε` in the place of all the statistical terms. -/
noncomputable def Ctx.preBoundWith (C : Ctx) (strong : Bool) (A : C.PreForger) (η ε : Rat) : Rat :=
  C.advTree η (Single.treeAdv C strong A)
    + (1 + η) * (C.advOW (Single.inverter C strong A) + Single.binding C strong A + ε)

/-- The constant is 9 (FAEST-EM) or 25 for `Q` queries to each hash. It is 8 or 17 if the budgets,
which are fixed in advance, add up to `Q`. -/
def PreUnforgeableClosed : Prop := ForAllPre fun _ C strong A q qs qp η =>
  ∀ Q : Nat, qs + qp ≤ 2 ^ 64 → (∀ t, q t ≤ Q) →
    let bound (c : Rat) := C.preBoundWith strong A η (c * (Q + 1024 * (qs + qp + 1) : Nat) / 2 ^ C.P.lam)
    probROM (C.preGame strong A) ≤ bound (if C.P.em then 9 else 25) ∧
    (q .H0 + q .H1 + q .H20 + q .H21 + q .H22 + q .H23 ≤ Q →
      probROM (C.preGame strong A) ≤ bound (if C.P.em then 8 else 17))

end Faest
