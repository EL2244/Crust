import Moulin.QRedDef
import Moulin.QTwo
/-! The solvers call H in superposition no more often than the adversary calls the three functions. -/
namespace Threshold.Moulin
open Skel Skel.Q E2E E2E.RO E2E.QM Classical
variable {X Z Q A Q' A' α β τ : Type} {n : Nat}

abbrev Few {R : Reg X Z} (T : QP R Q A α) (n : Nat) : Prop := T.Budget (fun _ => 0) 1 n
theorem few_via {R : Reg X Z} {T : QP R Q A α} (h : Few T n) (i : τ → Q → Prog Q' A' (A × τ)) (ov : τ → Table X Z) (t : τ) : Few (T.via i ov t) n :=
  QP.Budget.via ov (fun _ _ => budget_zero _) h t
theorem few_end {R : Reg X Z} {T : QP R Q A α} (h : Few T n) (f : α → Prog Q A β) : Few (T.bind fun x => .ofProg (f x)) n :=
  h.bind (m := 0) fun _ => .ofProg (budget_zero _)
theorem few_run {K : Kem1} {R : S2.Reg' K} (cd U cap c g g₂ named E) {T : QP2 R (RCmd K) (RAns K) α} (h : T.Budget (fun _ => 0) 1 0 n) (z) :
    Few (S2.Sp.runE cd U cap c g g₂ named E T z) n := by
  induction T generalizing n z with
  | ret x => trivial
  | coin d k ih => exact fun x hx => ih x (h x hx) z
  | meas I k ih => exact fun o => ih o (h o) z
  | qry' u k ih => exact fun _ => ih h.2 z
  | qry u k ih => exact ⟨h.1, ih h.2 z⟩
  | ask q k ih =>
    rw [S2.Sp.runE]
    exact QP.Budget.mono (n := 0 + n) (QP.Budget.bind (QP.Budget.ofProg (budget_zero _)) fun r => ih r.1 (h.2 r.1) r.2) (by omega)
theorem few_forger {R : HReg} (U cap H named) {B : QM.QAdv R α} (h : ∀ E, Few (B E) n) (fin) (sb M) :
    Few (forgerQ U cap H named B fin sb M) n := fun _ _ _ _ _ _ _ _ _ _ =>
  few_end (few_via ((few_via (few_end (few_via (h _) ..) _) ..).bind (m := 0) fun r => by
    split
    · trivial
    · exact .ofProg (budget_zero _)) ..) _
theorem few_solvers {R : HReg} {B : QForger R} (h : ∀ sb M, Few (B sb M) n) (E M u) : Few (mlweQ B E M u) n ∧ Few (stmQ B E M u) n :=
  ⟨few_end (few_via (h _ _) ..) _, (few_via (h _ _) ..).map _⟩
theorem few_adv (code room W U) {G : Reg XQ Y} (A : QAdv G) {q : Nat} (hq : A.Budget Cmd.isXof 1 q) (E : Env) :
    (advQ code room W U A E).Budget (fun _ => 0) 1 0 q := fun _ _ =>
  Two.redQ_budget (Nat.le_refl 1) (fun _ _ => (S2.Emb.zero_bud _).mono (Nat.zero_le _)) hq _
theorem few_sim {K : Kem1} {R : S2.Reg' K} (cd U cap c g g₂ named) {A : S2.Adv2 R α} (h : ∀ E, (A E).Budget (fun _ => 0) 1 0 n) (E) :
    Few (S2.Sp.simE cd U cap c g g₂ named A E) n := (few_run cd U cap c g g₂ named E (h E) _).map _
end Threshold.Moulin
