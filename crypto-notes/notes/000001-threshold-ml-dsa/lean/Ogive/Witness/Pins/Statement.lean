import Ogive.Witness.Statement
/-! # What keeps the wins and the budget from being narrow -/
noncomputable section
namespace Ogive.Witness
open Classical Common Finset

/-- **New messages.** A message that no List holds is unopened, whatever else was listed. A message is unapproved if its honest approvers and u number under T, whoever helped. -/
def Fresh : Prop := ∀ f (Γ : Setting) (log : List (Entry f Γ)) msg, ((∀ e ∈ log, e.r.msg ≠ msg) → Unopened log msg) ∧
  ∀ s : Finset Γ.Party, (∀ e ∈ log, e.r.msg = msg → e.i ∈ e.r.approvers → e.i ∈ s) → #s + 1 < Γ.T → Unapproved log msg
/-- **The win on approvals can be won:** for T of 2 or more, if the piece is always zero and passes the key check, the forger wins each run. -/
def WonApproved : Prop := ∀ Γ : Setting, 2 ≤ Γ.T → Γ.D.piece = pure (some 0) →
  (Γ.ρ.Passes 0 → (Three.game Unapproved).chance (forger (Γ := Γ) (.deal 0)) = 1) ∧
  ∀ slots, Γ.ρ.Checked 0 → (Pairs.game Unapproved).chance (forger (f := .pairs slots) (Γ := Γ) (.deal 0)) = 1
/-- **The budget bars no move.** An output and a draw cost nothing, each call of an oracle costs exactly one call, and each move of each kind exactly one move. -/
def Budget : Prop := ∀ f (Γ : Setting) (Q : Type) (R : Ora f Γ ⊕ Q → Type) (q n : ℕ),
  (∀ o : Rho × Mat → Forgery, Counted (R := R) (fun a => .ret (o a)) q n) ∧
  (∀ (β : Type) (p : PMF β) (k : Rho × Mat → β → Prog _ R Forgery), (∀ b, Counted (k · b) q n) → Counted (fun a => .draw p (k a)) q n) ∧
  (∀ z (k : Rho × Mat → R (.inl z) → Prog _ R Forgery), (Counted (fun a => .ask (.inl z) (k a)) (q + 1) n ↔ ∀ y, Counted (k · y) q n) ∧
    ¬ Counted (fun a => .ask (.inl z) (k a)) 0 n) ∧
  ∀ m (k : Rho × Mat → R (.inr m) → Prog _ R Forgery), (Counted (fun a => .ask (.inr m) (k a)) q (n + 1) ↔ ∀ y, Counted (k · y) q n) ∧
    ¬ Counted (fun a => .ask (.inr m) (k a)) q 0
end Ogive.Witness
