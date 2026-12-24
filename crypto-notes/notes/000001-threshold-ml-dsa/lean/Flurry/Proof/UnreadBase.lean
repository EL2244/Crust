import Flurry.Proof.Base
import Common.MLDSA
import Common.Basic
/-! # Unread and Laws: the steps that neither open nor reveal are the same in both codes -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q σ : Type} {R : Q → Type}

/-- Open and Reveal are the only steps that write a cell or draw a piece or a nonce. -/
def Call.writes : Call G → Bool | .open .. | .reveal .. => true | _ => false

/-- Two codes that differ in Open and Reveal alone take the same steps elsewhere. -/
theorem step_other (c : Code G σ R) (o : Mem G → ℕ → Key G → Act σ R Seed)
    (r : Mem G → ℕ → Key G → Token G → Request G → Act σ R Seed) (rho : Rho) (A : Mat) (x : Call G)
    (hx : x.writes = false) : step { c with «open» := o, reveal := r } rho A x = step c rho A x := by
  cases x <;> first | (simp [Call.writes] at hx; done) | rfl

theorem opened_eq (A : Mat) (w w' : Prop) :
    guard (opened (G := G) A w) = { guard (opened (G := G) A w') with
      «open» := (guard (opened (G := G) A w)).open, reveal := (guard (opened (G := G) A w)).reveal } := rfl

theorem redrawn_eq (A : Mat) (b : Bool) (p p' : PMF Pair) (n n' : ℕ → PMF Pair) :
    guard (redrawn (G := G) A b p n) = { guard (redrawn (G := G) A b p' n') with
      «open» := (guard (redrawn (G := G) A b p n)).open, reveal := (guard (redrawn (G := G) A b p n)).reveal } := rfl

theorem step_opened_other (A : Mat) (rho : Rho) (x : Call G) (hx : x.writes = false) (w w' : Prop) :
    step (guard (opened (G := G) A w)) rho A x = step (guard (opened (G := G) A w')) rho A x := by
  rw [opened_eq A w w', step_other _ _ _ rho A x hx]

theorem step_redrawn_other (A : Mat) (rho : Rho) (x : Call G) (hx : x.writes = false) (p p' : PMF Pair)
    (n n' : ℕ → PMF Pair) (b : Bool) :
    step (guard (redrawn (G := G) A b p n)) rho A x = step (guard (redrawn (G := G) A b p' n')) rho A x := by
  rw [redrawn_eq A b p p' n n', step_other _ _ _ rho A x hx]
end Flurry
