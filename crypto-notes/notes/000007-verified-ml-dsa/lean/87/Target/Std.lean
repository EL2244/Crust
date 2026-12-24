import Quant.Stmt
/-! SelfTargetMSIS in the form of Kiltz, Lyubashevsky and Schaffner (ePrint 2017/916, Section 4.5.1): one oracle, onto the challenges. -/
namespace MlDsa.Target
open Skel Skel.Q Classical Quant
open Problems (Y Mat Sb unifT polysQ succSTM)
open Modular (Fq)

/-- The challenges: 256 coefficients modulo 3, of which 60 are not 0. The coefficient 2 stands for -1. -/
abbrev Tern := Fin 256 → Fin 3
abbrev Ball := {c : Tern // (List.finRange 256).countP (c · ≠ 0) = 60}
noncomputable instance {α : Type} [FinSum.FinT α] (p : α → Prop) : FinSum.FinT {a // p a} where
  elems := (FinSum.univ α).filterMap fun a => if h : p a then some ⟨a, h⟩ else none
  nodup := List.Pairwise.filterMap _ (fun a a' n b hb b' hb' e => n (by grind)) FinSum.nodup_univ
  complete a := List.mem_filterMap.2 ⟨a.1, FinSum.mem_univ _, dif_pos a.2⟩
def Ball.coef (c : Ball) (j : Fin 256) : Int := if c.1 j = 2 then -1 else (c.1 j).val
/-- A matrix in R_q^(8 × 8), by row, column and coefficient, and an input of the oracle: a vector in R_q^8 and a message. -/
abbrev Wide := Fin 8 → Fin 8 → Fin 256 → Fq
abbrev Pt := (Fin 8 → Fin 256 → Fq) × Octets
/-- [I | A] y, for y of 16 polynomials. -/
noncomputable def image (A : Wide) (y : Nat → Int) (i : Fin 8) (j : Fin 256) : Fq :=
  (polysQ y i + FinSum.lsum (List.finRange 8) fun l => .ofCoeffs (fun n => A i l (.ofNat 256 n)) * polysQ y (8 + l)).coeff j
/-- The chance to find y and M with all coefficients of y at most ζ in size and H([I | A] y, M) = c, the last polynomial of y. -/
noncomputable def succ (ζ : Nat) (B : Wide → Prog Pt Ball ((Nat → Int) × Octets)) : Rat := (unifT Wide).E fun A =>
  (((B A).bind fun (y, M) => .ask (image A y, M) fun c =>
    .ret (decide ((∀ n < 256 * 16, (y n).natAbs ≤ ζ) ∧ ∀ j : Fin 256, y (256 * 15 + j) = c.coef j))).out
      ⟨_, .pure [], lazy (FinSum.univ Ball)⟩).Pr id
/-- A quantum solver, and its meaning in this game. -/
structure Solver : Type 1 where
  R : Reg Pt Ball
  run : Wide → QP R Pt Ball ((Nat → Int) × Octets)
noncomputable def Solver.den (B : Solver) (A : Wide) := (B.run A).den id

/-- The bound ζ of ML-DSA-87, and the losses for q queries. -/
def zeta : Nat := 769537
def loss (q : Nat) : Rat := (q + 2) / 2 ^ 528
def lossQ (q : Nat) : Rat := 5 * (2 * (q : Rat) + 1) ^ 2 / 2 ^ 528
/-- A solver B of the form with two oracles that asks q queries to H gives a solver of the standard form, at the factor F. -/
def Tight (F : Rat) (red : (Sb → Mat → List Fq → Prog Bytes Y Problems.Sol) → Wide → Prog Pt Ball ((Nat → Int) × Octets)) : Prop :=
  ∀ B q, (∀ sb M t, (B sb M t).Budget (fun _ => 1) q) →
    succSTM B ≤ F * succ zeta (red B) + loss q ∧ ∀ A, (red B A).Budget (fun _ => 1) (q + 1)
def TightQ (F : Rat) (red : QRed → Solver) : Prop :=
  ∀ (B : QRed) q, (∀ sb M t, (B.solve sb M t).Budget (fun _ => 1) 1 q) →
    succSTM B.den.solve ≤ F * succ zeta (red B).den + lossQ q ∧ ∀ A, ((red B).run A).Budget (fun _ => 1) 1 (2 * q + 1)
end MlDsa.Target
