import Moulin.QRedDef
import Moulin.QTwo
import Model.TT.Main
/-! The solvers call H in superposition no more often than the adversary calls the three functions. -/
namespace Threshold.Moulin
open Skel Skel.Q E2E E2E.RO E2E.QM Classical
variable {X Z Q A Q' A' α β τ : Type} {n : Nat}

abbrev Few {R : Reg X Z} (T : QP R Q A α) (n : Nat) : Prop := T.Budget (fun _ => 0) 1 n
theorem few_via {R : Reg X Z} {T : QP R Q A α} (h : Few T n) (i : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Z) (t : τ) : Few (T.via i ov t) n :=
  QP.Budget.via ov (fun _ _ => budget_zero _) h t
theorem few_end {R : Reg X Z} {T : QP R Q A α} (h : Few T n) (f : α → Prog Q A β) : Few (T.bind fun x => .ofProg (f x)) n :=
  h.bind (m := 0) fun _ => .ofProg (budget_zero _)
theorem few_two {R : HReg} (E : Env) {T : QFH R} (h : Few T n) : Few (twoQ E T) n := (few_via h ..).map _
theorem few_forger {R : HReg} (U cap H named) {B : QM.QAdv R α} (h : ∀ E, Few (B E) n) (fin) (sb M) :
    Few (forgerQ U cap H named B fin sb M) n := fun _ _ _ _ _ _ _ _ _ _ =>
  few_end (few_via (few_two _ ((few_via (few_end (few_via (h _) ..) _) ..).bind (m := 0) fun r => by
    split
    · trivial
    · exact .ofProg (budget_zero _))) ..) _
theorem few_solvers {R : HReg} {B : QForger R} (h : ∀ sb M, Few (B sb M) n) (E M u) : Few (mlweQ B E M u) n ∧ Few (stmQ B E M u) n :=
  ⟨few_end (few_via (h _ _) ..) _, (few_via (h _ _) ..).map _⟩
theorem few_adv (code room W U) {G : Reg XQ Y} (A : QAdv G) {q : Nat} (hq : A.Budget Cmd.isXof 1 q) (E : Env) :
    (advQ code room W U A E).Budget (fun _ => 0) 1 0 q := fun _ _ =>
  Two.redQ_budget (Nat.le_refl 1) (fun _ _ => (S2.Emb.zero_bud _).mono (Nat.zero_le _)) hq _
theorem few_sim {K : Kem1} {R : S2.Reg' K} (cd U cap c g g₂ named) {A : S2.Adv2 R α} (h : ∀ E, (A E).Budget (fun _ => 0) 1 0 n) (E) :
    Few (S2.Sp.simE cd U cap c g g₂ named A E) n := (S2.Sp.few_run cd U cap c g g₂ named E (h E) _).map _
end Threshold.Moulin
