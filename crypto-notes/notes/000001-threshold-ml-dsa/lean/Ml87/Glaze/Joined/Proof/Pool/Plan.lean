import Ml87.Glaze.Joined.Proof.Pool.Defs
-- A copy of `Glaze.Joined.Proof.Pool.Plan` at the constants of ML-DSA-87.
/-! # The hops from the pool to the check -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Glaze.Game.Hybrid (Paid Ends odds)
open Finset hiding image
open scoped ENNReal

/-- The bound on all calls, from the cost `m` of the caller. -/
def calls (N Qa m : ℕ) : ℝ := m + 2 ^ 15 + Qa * N ^ 2
/-- A claim for all callers of the upper layer that cost at most `m`. -/
def Callers (claim : ∀ (Γ : Setting) (_ : PMF (Option Trial)) (_ : Finset (Party Γ.ρ)) (_Qa : ℕ) (_ : Prog (Mid Γ) Mid.Ans Prop) (_Q : ℝ), Prop) : Prop :=
  ∀ Γ ν C Qa D m, Γ.OnLines → #C < Γ.ρ.T → Paid cost D m → claim Γ ν C Qa D (calls Γ.ρ.N Qa m)
/-- A claim for the game itself. -/
def Games (claim : ∀ (Γ : Setting) (ν : PMF (Option Trial)) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_ : Adversary (pooled Γ ν) (Forgery (types Γ))), Prop) : Prop :=
  ∀ Γ ν C n A, Γ.OnLines → Γ.Sound n.R → #C < Γ.ρ.T → Counted₂ n A → claim Γ ν C n A
variable {Γ : Setting} {α : Type}
/-- Some flag is up. -/
def End.Bad (e : End Γ α) : Prop := e.1.1.2.clash ∨ e.2.2.1.dup ∨ e.2.2.2.early ∨ e.2.2.2.reused ∨ e.2.2.2.tied

/-- The game is the caller over the layers. -/
def Layered : Prop := Games fun _ ν C n A => advantage₂ n C A ≤ odds (run ν C n.Qa false false false (caller ν C n.Qa n.Qs A)) (·.1.1.1)
/-- What the caller costs. -/
def Costs : Prop := Games fun _ ν C n A => Paid cost (caller ν C n.Qa n.Qs A) (n.q + 2 ^ 10 * n.qM)
/-- Pads of honest pairs are private. -/
def Private : Prop := Callers fun Γ ν C Qa D Q => odds (run ν C Qa false false false D) (·.1.1.1) ≤
  odds (run ν C Qa true false false D) (·.1.1.1) + (2 * Γ.ρ.N.choose 2 + 2) * Q / 2 ^ 256
/-- The toss is set when a list is complete. -/
def Tosses : Prop := Callers fun _ ν C Qa D _ => odds (run ν C Qa true false false D) (·.1.1.1) ≤
  odds (run ν C Qa true true false D) fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused
/-- The shares in the scores are dealt apart from the session, and ties are masks alone. -/
def Split : Prop := Callers fun Γ ν C Qa D _ => ∀ E : (Prop × Up Γ) × SecSt Γ × TossSt Γ → Prop,
  odds (run ν C Qa true true false D) (fun e => E (e.1.1, e.2.2)) = odds (run ν C Qa true true true D) fun e => E (e.1.1, e.2.2)
def Clash : Prop := Callers fun _ ν C Qa D Q => odds (run ν C Qa true true true D) (·.1.1.2.clash) ≤ Q ^ 2 / 2 ^ 384
def Dup : Prop := Callers fun _ ν C Qa D Q => odds (run ν C Qa true true true D) (·.2.2.1.dup) ≤ 4 * Q ^ 2 / 2 ^ 513
def Reused : Prop := Callers fun _ ν C Qa D Q => odds (run ν C Qa true true true D) (·.2.2.2.reused) ≤ 2 * Q ^ 2 / 2 ^ 513
def Tied : Prop := Callers fun Γ ν C Qa D _ => odds (run ν C Qa true true true D) (·.2.2.2.tied) ≤ Γ.ρ.T * Qa / (2 * (prime : ℝ) ^ 4)
def Early : Prop := Callers fun Γ ν C Qa D Q => odds (run ν C Qa true true true D) (·.2.2.2.early) ≤ 2 * Q ^ 2 / 2 ^ 513 + (Γ.ρ.N + 1) * Q / 2 ^ 256
/-- With no flag up, the run is the simulator over the check. -/
def Simulated : Prop := Games fun _ ν C n A =>
  odds (run ν C n.Qa true true true (caller ν C n.Qa n.Qs A)) (fun e => e.1.1.1 ∧ ¬ e.Bad) ≤ advantage n C (realize ν C n.Qa n.Qs A)
/-- The calls of the simulator. -/
def Counts : Prop := Games fun _ ν C n A => Counted n.realized (realize ν C n.Qa n.Qs A)

end Glaze.Game.Joined.Hybrid
