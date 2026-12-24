import Model.Problems
namespace E2E
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (coef toq ofInts matVec)

/-- z as a flat vector. -/
def sigFlat (σ : Bytes) (n : Nat) : Int := Sig.Encode.sigZ σ (n / 256) (n % 256)
/-- 2γ₂ w_1 − (A z − c t), row i. -/
def slack (A : Mat) (t : List Fq) (c : Sig.NP Int) (z : Nat → Int) (w1 : Nat → Nat → Int) (i : Nat) : Sig.Assemble.Rq :=
  ofInts (fun j => 523776 * w1 i j) - (matVec A (polysQ z) i - toq c * polyQ (t.getD · 0) 0 i)
/-- The solution that the signature σ gives, for μ and the w_1 of the verifier: e is the slack, centred modulo q. -/
def solOf (E : Env) (k : Key) (σ : Bytes) (w1 : Nat → Nat → Int) (μ : Y) : Sol :=
  ⟨bytesOf μ, w1, sigFlat σ, fun n => Sig.cmod
    (coef (slack (E.xa k.ρ) k.t (E.sib (Sig.Encode.sigC σ)) (sigFlat σ) w1 (n / 256)) (n % 256)) 8380417⟩
/-- From a claimed forgery to a claimed solution. -/
noncomputable def readOff (E : Env) (k : Key) (o : Bytes × Bytes) : Prog Bytes Y Sol :=
  match sigW1 E k o.2 with
  | some w1 => (muProg k o.1).map (solOf E k o.2 w1)
  | none => Prog.fail
/-- **The solver.** SelfTargetMSIS at ML-DSA-65's bound ζ: a forgery, read directly as a solution (proofs/moulin-majority.md,
section 2). -/
noncomputable def stmOf (B : Env → Key → Prog Bytes Y (Bytes × Bytes)) (sb : Sb) (A : Mat) (t : List Fq) : Prog Bytes Y Sol :=
  .coin xaLaw fun xa => .coin (unifT Rho) fun ρ =>
    (B (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, t⟩).bind (readOff (Env.plant ⟨xa, sb⟩ ρ A) ⟨ρ, t⟩)

end E2E
