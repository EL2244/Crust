import Model.QL.Defs
namespace E2E.QM
open MM Fields Classical Skel Skel.Q

/-- From the functionality with seeds to the ideal pool, for q calls of H and m other calls. -/
def StmtHidQ : Prop := ∀ (R : HReg) (E : Env) (n q m : Nat) (T : QF R), Bud T q m → ∀ e : Rat, 0 < e →
  succF2 E n (T.den liftH2) ≤ (1 + e) ^ q * (win2 E n T +
    (((1 + e⁻¹) * (4 * q) + (q + 98 * m + 3 : Nat)) * (((n : Rat) + 1) / 2 ^ 323) + m * (1 / 2 ^ 339))) + ((n : Rat) + 1) ^ 2 / 2 ^ 307
/-- The bound on collisions that coll needs. -/
def cb4 (q : Nat) : Rat := 4 * ((q + 4 : Nat) : Rat) ^ 3
/-- Matrices with a point for two late shifts, fresh values at the points, and collisions. -/
def restQ (q m : Nat) : Rat :=
  1 / 2 ^ 2800 + (reL (1 / 2 ^ 226) (1 / 2 ^ 512) 32 (q + 98 * m + 3) (3 * m) + cb4 (q + 99 * m + 2) * (1 / 2 ^ 512))
def δQ (H : AnaL) (n q m : Nat) : Rat := H.δ n (96 * m) + restQ q m
def StmtFQ : Prop := ∀ (R : HReg) (H : AnaL), H.Holds → ∀ (n q m : Nat) (T : Env → QF R), (∀ E, Bud (T E) q m) →
  δQ H n q m ≤ envLaw.E (fun E => win2 E n (T E)) →
  (envLaw.E (fun E => win2 E n (T E)) - δQ H n q m) ^ (H.b + 1) ≤ H.C n * succKLq (koQ H n T) ^ H.b

end E2E.QM
