import Target.Std
/-! Terms for bounds in which the standard form takes the place of the form with two oracles. -/
namespace MlDsa.Target
open Skel Skel.Q Quant
open Problems (Y Mat Sb Sol)

/-- T and U turn solvers of the form with two oracles into solvers of the standard form. -/
abbrev Turn := (Sb → Mat → List Modular.Fq → Prog Bytes Y Sol) → Wide → Prog Pt Ball ((Nat → Int) × Octets)
variable (T : Turn) (U : QRed → Solver) (F : Rat) (ζ q : Nat)
/-- The term of the standard form, for a solver with q queries. -/
noncomputable def term (B : Red) : Rat := F * succ ζ (T B.solve) + loss q
noncomputable def termQ (B : QRed) : Rat := F * succ ζ (U B).den + lossQ q
/-- Queries of the given solvers, which the solver made by T answers, and queries of the solver made by T. -/
def Calls (B : Red) : Prop := (∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) q) ∧ ∀ A, (T B.solve A).Budget (fun _ => 1) (q + 1)
def CallsQ (B : QRed) : Prop := (∀ M t, (B.dist M t).Budget (fun _ => 1) 1 q) ∧ (∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) ∧
  ∀ A, ((U B).run A).Budget (fun _ => 1) 1 (2 * q + 1)
end MlDsa.Target
