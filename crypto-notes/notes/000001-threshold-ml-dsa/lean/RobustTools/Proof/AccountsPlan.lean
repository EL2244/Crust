import RobustTools.Statement.Accounts
/-! The middle game for the view of accounts: true messages beside simulated answers. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Checks Accounting
open scoped ENNReal

namespace Account
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {Q : Type} {R : Q → Type}
  (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))
/-- The log after a message. -/
def proved (L : G.Log) (j : H) (st : G.Dg) (S : G.Statement) (h : H → G.Hand) (t : Option G.Talk) : G.Log :=
  { L with proved := update L.proved j (update (L.proved j) st (some (S, h, t))), foul := L.foul ∨ L.Fouls (.prove j st S h) }
/-- True messages from the masks `w`, and simulated answers. -/
def mid (w : G.Masks) : (x : Q ⊕ G.Act) → G.Log → Prog Q R (Two R Act.Ans x × G.Log)
  | .inr (.prove j st S h), L => (fun t => (t, proved L j st S h t)) <$> Checks.prove S hash (masked w j st S j (h j)) st
  | x, L => ideal hash x L
/-- A test, with 1 at a foul. -/
def score {α : Type} (F : α → ℝ≥0∞) (r : α × G.Log) : ℝ≥0∞ := if r.2.foul then 1 else F r.1
end Account
open Account

/-- From the honest steps to the middle game, for each table of masks. -/
def HopVeils : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α) (w : G.Masks)
    (F : α → ℝ≥0∞), (∀ a, F a ≤ 1) →
  mean (unif G.veils.Table) (fun ω => mean (E.law (A.via (real hash w ω))) F) ≤ mean (E.law (A.serve (mid hash w) .start)) (score F)
/-- One message from uniform masks has the distribution of the simulated one, under each host. -/
def OneMessage : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q σ : Type) (R : Q → Type)
    (host : (x : Q) → σ → PMF (R x × σ)) (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (L : G.Log) (j : H) (st : G.Dg)
    (S : G.Statement) (h : H → G.Hand) (s : σ), ¬ L.Fouls (.prove j st S h) → ∀ φ : Option G.Talk × σ → ℝ≥0∞,
  mean (unif G.Masks) (fun w => mean (lawWith host (Checks.prove S hash (masked w j st S j (h j)) st) s) φ) =
    mean (lawWith host (talk S hash (fun t => sample (drawn S t)) (depth S + 2) st []) s) φ
/-- From the middle game to the simulation. -/
def HopMasks : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ G.Act) (Two R Act.Ans) α)
    (F : α → ℝ≥0∞), (∀ a, F a ≤ 1) →
  mean (unif G.Masks) (fun w => mean (E.law (A.serve (mid hash w) .start)) (score F)) ≤
    mean (E.law (A.serve (ideal hash) .start)) (score F)
/-- `Δ` is affine: the first half of `DeltaForm`. -/
def DeltaAffine : Prop := ∀ (G : Checks) (S : G.Statement) (t : G.Talk) (c : G.Rg), G.Ok → Straight S → Affine (G.forms c) (delta S t c)

theorem accounts_of (h₁ : HopVeils) (h₂ : HopMasks) : Accounts := fun H _ f G ok Q R E hash α A F hF => by
  rw [add_zero, mean_bind, mean_unif_prod]
  exact (mean_mono _ fun w _ => h₁ H f G ok Q R E hash α A w F hF).trans (h₂ H f G ok Q R E hash α A F hF)
end RobustTools.Proof
