import Moulin.QStmt
import SelfTarget.Swap
import SelfTarget.PermStmt
/-! Forms of the term for SelfTargetMSIS, and the bounds of Moulin with a form in the place of this term. -/
namespace Threshold.Moulin.OneOracle
open Skel Skel.Q
open E2E (Y Mat Sb Sol advMLWE succSTM)
open E2E.QM (advMLWEq succSTMq)
open Target (Turn Solver zeta still)

abbrev Solve := Sb → Mat → List Fields.Fq → Prog Bytes Y Sol
/-- The term and the claims on queries, for a solver with two oracles and q queries. -/
structure Form where
  term : Nat → Solve → Rat
  calls : Nat → Solve → Prop
/-- The form with two oracles. -/
noncomputable def dual : Form := ⟨fun _ B => succSTM B, fun q B => ∀ sb M t, (B sb M t).Budget (fun _ => 1) q⟩
/-- B has the meaning of a solver that reads the table of SampleInBall at most u times. -/
def reads (u : Nat) (B : Solve) : Prop := ∀ M t, Quant.Uses u fun sb => (.ofProg (B sb M t) : QP still Bytes Y Sol)
/-- The form with one oracle, for the solver T B, the factor F and the loss l. -/
noncomputable def std (T : Turn) (F : Rat) (l : Nat → Rat) : Form :=
  ⟨fun q B => F * Target.succ zeta (T B) + l q, fun q B => dual.calls q B ∧ reads (3 * q) B ∧ ∀ A, (T B A).Budget (fun _ => 1) (q + 1)⟩

/-- The same for quantum solvers on the spare tables t and t', with q calls, s of them in superposition. -/
structure FormQ : Type 1 where
  term : Nat → (B : QRed) → (B.X → B.V) → (B.X' → B.V) → Rat
  calls : Nat → Nat → QRed → Prop
noncomputable def dualQ : FormQ := ⟨fun _ B t t' => succSTMq (B.solve t t'), fun s q B => ∀ t t' E M v,
  ((B.dist t t' E M v).Budget (fun _ => 1) 1 q ∧ (B.solve t t' E M v).Budget (fun _ => 1) 1 q) ∧
    (B.dist t t' E M v).Budget (fun _ => 0) 1 s ∧ (B.solve t t' E M v).Budget (fun _ => 0) 1 s⟩
/-- The solver, which draws the table that succSTMq hands over. -/
noncomputable def one (B : QRed) (t : B.X → B.V) (t' : B.X' → B.V) : Quant.QRed :=
  ⟨Bytes, some, B.R, fun _ _ => .ret false, fun sb M v => .coin E2E.xaLaw fun xa => B.solve t t' ⟨xa, sb⟩ M v⟩
noncomputable def stdQ (U : Quant.QRed → Solver) (F : Rat) (l : Nat → Rat) : FormQ :=
  ⟨fun q B t t' => F * Target.succ zeta (U (one B t t')).den + l q, fun s q B => dualQ.calls s q B ∧ ∀ t t', Target.ReadsQ (6 * q) (one B t t') ∧
    ∀ A, ((U (one B t t')).run A).Budget (fun _ => 1) 1 (2 * q + 1) ∧ ((U (one B t t')).run A).Budget (fun _ => 0) 1 (2 * s)⟩

variable (φ : Form) (ψ : FormQ)
/-- The conclusions of Secure, Hidden and SecureQ, for the chance x. -/
def Bounded (x : Rat) (B : Red) (γ : Rat) (q n k r g : Nat) : Prop :=
  let all := q + 2 ^ 33 * (n + 1)
  x ≤ 21 / 20 * (g * (153 / 100 * (advMLWE B.dist + φ.term all B.solve) + 1 / 2 ^ 195 + seeds all n) + advKem k r B.kem + delta γ all n (k * r)) ∧
  φ.calls all B.solve ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
def BoundedH (x : Rat) (B : Red) (γ : Rat) (q n k r g : Nat) : Prop :=
  let all := q + 2 ^ 33 * (n + 1)
  x ≤ 21 / 20 * (g * (153 / 100 * (advMLWE B.dist + φ.term all B.solve) + 1 / 2 ^ 195 + seeds all n) + (g * tieLoss all + n / 2 ^ 384) +
    advKem k r B.kem + delta γ all n (k * r)) ∧ φ.calls all B.solve ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
def BoundedQ (x : Rat) (B : QRed) (γ : Rat) (s q n k r g : Nat) : Prop :=
  let all := q + 2 ^ 32 * (n + 1)
  (Large fun z => Large fun z' => x ≤ 21 / 20 * (21 / 20 * g * (159 / 100 * ((tabs B.l B.v z).E fun t => (tabs B.l B.v' z').E fun t' =>
    advMLWEq (B.dist t t') + ψ.term all B t t') + 1 / 2 ^ 194) + advKem k r B.kem + deltaQ γ q all n (k * r) g)) ∧
  ψ.calls s all B ∧ Prog.Budget (fun | .ek _ => 0 | _ => 1) B.kem (2 ^ 9 * n)
end Threshold.Moulin.OneOracle
