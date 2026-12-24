import Quant.Tower
import Quant.Q.Closed
import Signer.Stmt
/-! Quantum solvers whose own oracle consists of random polynomials. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Quant
open Problems (Y matLaw keyLaw flatT tOf unifT Sb)

/-- The first 64 bytes of an element. -/
def bytes {n : Nat} (a : (tower n).T) : Y := fun i => Fin.ofNat 256 (num n a / 256 ^ i.val)
/-- Inputs of H are asked, and all other points are answered by f. -/
def supply {X : Type} (inH : X → Option Bytes) (f : X → Y) (_ : Unit) (p : X) : Prog Bytes Y (Y × Unit) :=
  match inH p with
  | some x => .ask x fun y => .ret (y, ())
  | none => .ret (f p, ())
/-- The least level from 9 on whose field has more than m elements. -/
def grade (m : Nat) : Nat := max 9 (m.log2.log2 + 1)
/-- One polynomial with k uniform coefficients for each level below n. A point with the number m is answered at the level grade m. -/
noncomputable def graded {X : Type} (c : X → Nat) (k : Nat) : Nat → Dist (X → Y)
  | 0 => .pure fun _ _ => 0
  | n + 1 => (graded c k n).bind fun f => (iid (unifT (tower n).T) k).map fun cs p =>
      if grade (c p) = n then bytes (FinSum.peval cs (ofNum n (c p))) else f p
variable (B : QRed) (D : Dist (B.X → Y))
/-- f is drawn from D. -/
noncomputable def sampled (inH : B.X → Option Bytes) {α : Type} (T : QP B.R B.X Y α) : Prog Bytes Y α :=
  .coin D fun f => ((T.den id).via (supply inH f) ()).map (·.1)
/-- The meaning of B with a function from D in place of its own random oracle. dist and short ask no query. -/
noncomputable def QRed.sampled : Red where
  dist M t := (Signer.sampled B D (fun _ => none) (B.dist M t)).out ⟨Unit, .pure (), fun _ _ => .zero⟩
  solve sb M t := Signer.sampled B D B.inH (B.solve sb M t)
  short M := (Signer.sampled B D (fun _ => none) (B.short M)).out ⟨Unit, .pure (), fun _ _ => .zero⟩
/-- zs lists the points that B can name on instances of the three problems. -/
def Reach (zs : List B.X) : Prop := (∀ x ∈ B.R.pts, x ∈ zs) ∧
  ∀ M, matLaw.Supp M → Cov zs (B.short M) ∧ (∀ s, keyLaw.Supp s → Cov zs (B.dist M (tOf M s))) ∧
    ∀ t, flatT.Supp t → Cov zs (B.dist M t) ∧ ∀ sb, (unifT Sb).Supp sb → Cov zs (B.solve sb M t)
/-- A number for each list and for each point of the hash functions. An entry of L bits takes 2 L + 1 bits. -/
def code : List Nat → Nat
  | [] => 0
  | v :: l => 2 ^ (v.log2 + 1) * (2 * (v + 2 ^ (v.log2 + 1) * code l) + 1)
def number (p : XQ) : Nat := code ((if p.1 = .shake128 then 0 else if p.1 = .shake256 then 1 else 2) :: p.2.2 :: p.2.1)
end MlDsa.Signer
