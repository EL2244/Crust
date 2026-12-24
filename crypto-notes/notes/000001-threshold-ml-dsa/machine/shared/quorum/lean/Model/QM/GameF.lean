import Model.QL.Defs
import Model.PW.Defs
namespace E2E.QM
open MM Fields Classical Skel Skel.Q

abbrev QFH (R : HReg) := QP R QH AH (Bytes × Bytes)
def BudH {R : HReg} (T : QFH R) (q m : Nat) : Prop := T.Budget QH.isHash 1 q ∧ T.Budget QH.isMsg 0 m
/-- The caller of the functionality with the call chalIx. -/
noncomputable def twoQ {R : HReg} (E : Env) (T : QFH R) : QF R := (T.via (PW.low E) (fun _ => []) {}).map Prod.fst
/-- The loss at a pool inside the factor, and that of keys that meet. -/
def hidL (e : Rat) (n u q m : Nat) : Rat :=
  ((1 + e⁻¹) * (4 * u) + (q + 101 * m + 3 : Nat)) * (((n : Rat) + 1) / 2 ^ 325) + (128 * m : Nat) * (1 / 2 ^ 339)
def meetL (n : Nat) : Rat := ((n : Rat) + 1) ^ 2 / 2 ^ 308
/-- From the functionality of the online phase over two pools to the ideal pool of seeds, for q calls of H, u of them in superposition, and m other calls. -/
def StmtHidQ : Prop := ∀ (R : HReg) (E : Env) (n q m : Nat) (T : QFH R), BudH T q m → Bud (twoQ E T) q m ∧ ∀ u, T.Budget (fun _ => 0) 1 u → ∀ e : Rat, 0 < e →
  succFH E n (T.den liftHH) ≤ (1 + e) ^ u * ((1 + e) ^ u * (win2 E n (twoQ E T) + hidL e n u q m) + meetL n + hidL e n u q m) + meetL n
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
