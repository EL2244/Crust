import Quantum.Statement.Rules
import Ml87.Common.OracleGames.Statement.TellBoth
import Common.Prog
-- A copy of `Quantum.Statement.HideForms` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Further forms of one-way to hiding -/
noncomputable section
namespace Quantum
open Classical Common

/-- Hide on the player of an adversary with routines of at most j calls. -/
def HidePlayer : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o (j q d h : ℕ) (μ : ℝ),
  A.Caps o j q d h → Hide.Resists (Hide.playerLaw o (A.shadow ())) μ (2 * √(j * d * q * μ)) (h * μ)
/-- Hide both ways on the player of an adversary whose routines read at most j stems, for sets of whole stems. -/
def HideStems : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o stem (j q d h : ℕ) (μ : ℝ),
  A.Meets o (Stems o stem · [] j) q d h →
  Hide.ResistsOn stem (Hide.playerLaw o (A.shadow ())) μ (2 * √(j * d * q * μ)) (h * μ) ∧
  Hide.Returns stem (Hide.playerLaw o (A.shadow ())) μ (2 * √(j * d * q * μ)) (h * μ)
/-- The rules Resists and Both for an adversary on flagged calls, at c = 2 sqrt(j d q) and m = h. -/
def FlaggedHide : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit (Bool × Q) (fun c => R c.2) α) o β (j q d h : ℕ),
  A.Meets (Tell.asks o) (Stems (Tell.asks o) (Prod.map id β) · [] j) q d h →
  Tell.Resists o (A.shadow ()) (2 * √(j * d * q)) h β ∧ Tell.Both o (A.shadow ()) (2 * √(j * d * q)) h β
end Quantum
