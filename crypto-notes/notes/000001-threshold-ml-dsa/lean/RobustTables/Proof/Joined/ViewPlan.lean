import RobustTables.Proof.Joined.Plan
/-! The middle game for the view of joined accounts: true messages beside simulated answers. -/
noncomputable section
namespace RobustTables.Groups
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Used Straight Sound Stops talk)
open RobustTools.Accounting (masked drawn)
open scoped ENNReal

namespace Account
variable {H : Type} [Fintype H] {f : ℕ} {G : Accounting H f} {Q : Type} {R : Q → Type}
  (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins))
/-- The log after a message. -/
def proved (L : Log G) (j : H) (st : G.Dg) (S : Statement G.toChecks) (h : H → G.Hand) (t : Option G.Talk) : Log G :=
  { L with proved := update L.proved j (update (L.proved j) st (some (S, h, t))), foul := L.foul ∨ L.Fouls (.prove j st S h) }
/-- The log after an answer. -/
def answered (L : Log G) (j : H) (sm : G.Sm) (l : H) (y : G.Masks → H → G.veils.Vals) (m : G.veils.Vals) : Log G :=
  { L with
    said := L.said.note j sm l m, first := update L.first j (update (L.first j) sm (some y)), foul := L.foul ∨ L.Fouls (.answer j sm l y) }
theorem proved_proved (L : Log G) (j st S h t j' st') :
    (proved L j st S h t).proved j' st' = if j' = j ∧ st' = st then some (S, h, t) else L.proved j' st' := by
  by_cases a : j' = j
  · subst a
    by_cases b : st' = st
    · subst b; simp [proved]
    · simp [proved, b]
  · simp [proved, a]
theorem answered_first (L : Log G) (j sm l y m j' sm') :
    (answered L j sm l y m).first j' sm' = if j' = j ∧ sm' = sm then some y else L.first j' sm' := by
  by_cases a : j' = j
  · subst a
    by_cases b : sm' = sm
    · subst b; simp [answered]
    · simp [answered, b]
  · simp [answered, a]
/-- True messages from the masks `w`, and simulated answers. -/
def mid (w : G.Masks) : (x : Q ⊕ Act G) → Log G → Prog Q R (Two R Act.Ans x × Log G)
  | .inr (.prove j st S h), L => (fun t => (t, proved L j st S h t)) <$> prove S hash (masked w j st (spread S) j (h j)) st
  | x, L => ideal hash x L
/-- A test, with 1 at a foul. -/
def score {α : Type} (F : α → ℝ≥0∞) (r : α × Log G) : ℝ≥0∞ := if r.2.foul then 1 else F r.1
end Account
open Account

/-- From the honest steps to the middle game, for each table of masks. -/
def HopVeils : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α) (w : G.Masks)
    (F : α → ℝ≥0∞), (∀ a, F a ≤ 1) →
  mean (unif G.veils.Table) (fun ω => mean (E.law (A.via (real hash w ω))) F) ≤ mean (E.law (A.serve (mid hash w) .start)) (score F)
/-- One message from uniform masks has the distribution of the simulated one, under each host. -/
def OneMessage : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q σ : Type) (R : Q → Type)
    (host : (x : Q) → σ → PMF (R x × σ)) (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (L : Log G) (j : H) (st : G.Dg)
    (S : Statement G.toChecks) (h : H → G.Hand) (s : σ), ¬ L.Fouls (.prove j st S h) → ∀ φ : Option G.Talk × σ → ℝ≥0∞,
  mean (unif G.Masks) (fun w => mean (lawWith host (prove S hash (masked w j st (spread S) j (h j)) st) s) φ) =
    mean (lawWith host (talk (spread S) hash (fun t => sample (drawn (spread S) t)) (depth (spread S) + 2) st []) s) φ
/-- From the middle game to the simulation. -/
def HopMasks : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Accounting H f), G.Fine → ∀ (Q : Type) (R : Q → Type) (E : Env Q R)
    (hash : ℕ → G.Dg → G.Part → Prog Q R (G.Dg × G.Coins)) (α : Type) (A : Prog (Q ⊕ Act G) (Two R Act.Ans) α)
    (F : α → ℝ≥0∞), (∀ a, F a ≤ 1) →
  mean (unif G.Masks) (fun w => mean (E.law (A.serve (mid hash w) .start)) (score F)) ≤
    mean (E.law (A.serve (ideal hash) .start)) (score F)

theorem accounts_of (h₁ : HopVeils) (h₂ : HopMasks) : JoinedAccounts := fun H _ f G ok Q R E hash α A F hF => by
  rw [add_zero, mean_bind, mean_unif_prod]
  exact (mean_mono _ fun w _ => h₁ H f G ok Q R E hash α A w F hF).trans (h₂ H f G ok Q R E hash α A F hF)
end RobustTables.Groups
