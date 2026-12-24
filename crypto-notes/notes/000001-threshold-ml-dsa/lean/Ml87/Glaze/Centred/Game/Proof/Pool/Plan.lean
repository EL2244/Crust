import Ml87.Glaze.Centred.Game.Proof.Pool.Defs
-- A copy of `Glaze.Centred.Game.Proof.Pool.Plan` at the constants of ML-DSA-87.
/-! # The hops from the pool to the check -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Classical
open Finset hiding image

/-- The chance of an event. -/
def odds {β : Type} (p : PMF β) (E : β → Prop) : ℝ := (mean p fun b => ind (E b)).toReal
/-- The bound on all calls, from the cost `m` of the caller. -/
def calls (N Qa m : ℕ) : ℝ := m + 2 ^ 15 + Qa * N ^ 2
/-- A claim for all callers of the upper layer that cost at most `m`. -/
def Callers (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_Qa _Qr : ℕ) (_ : Prog (Mid Γ) Mid.Ans Prop) (_Q : ℝ), Prop) : Prop :=
  ∀ Γ C Qa Qr D m, Γ.ρ ∈ rows → #C < Γ.ρ.T → Paid cost D m → claim Γ C Qa Qr D (calls Γ.ρ.N Qa m)
/-- A claim for the game itself. -/
def Games (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr : ℕ)
    (_ : Adversary (scheme₂ Γ) (Forgery (types Γ))), Prop) : Prop :=
  ∀ Γ C n Qr A, Γ.ρ ∈ rows → Γ.Δ.OnRows → #C < Γ.ρ.T → Counted₂ n A → claim Γ C n Qr A
variable {Γ : Setting} {α : Type}
/-- Some flag is up. -/
def End.Bad (e : End Γ α) : Prop := e.1.1.2.clash ∨ e.2.2.2.early ∨ e.2.2.2.reused ∨ e.2.2.2.total ∨ e.2.2.2.unready

/-- The game is the caller over the layers. -/
def Layered : Prop := Games fun _ C n Qr A =>
  advantage₂ C n Qr A ≤ odds (run C n.Qa Qr false false false (caller C n.Qa n.Qs Qr A)) (·.1.1.1)
/-- What the caller costs. -/
def Costs : Prop := Games fun _ C n Qr A => Paid cost (caller C n.Qa n.Qs Qr A) (n.q + 2 ^ 10 * n.qM)
/-- Pads of honest pairs are private. -/
def Private : Prop := Callers fun Γ C Qa Qr D Q => odds (run C Qa Qr false false false D) (·.1.1.1) ≤
  odds (run C Qa Qr true false false D) (·.1.1.1) + (2 * Γ.ρ.N.choose 2 + 2) * Q / 2 ^ 256
/-- The toss is set when a list is complete. -/
def Tossed : Prop := Callers fun _ C Qa Qr D _ => odds (run C Qa Qr true false false D) (·.1.1.1) ≤
  odds (run C Qa Qr true true false D) fun e => e.1.1.1 ∨ e.2.2.2.early ∨ e.2.2.2.reused
/-- The shares in the scores are dealt apart from the coins. -/
def Split : Prop := Callers fun Γ C Qa Qr D _ => ∀ E : (Prop × Up Γ) × SecSt Γ × TossSt Γ → Prop,
  odds (run C Qa Qr true true false D) (fun e => E (e.1.1, e.2.2)) = odds (run C Qa Qr true true true D) fun e => E (e.1.1, e.2.2)
def Clash : Prop := Callers fun _ C Qa Qr D Q => odds (run C Qa Qr true true true D) (·.1.1.2.clash) ≤ Q ^ 2 / 2 ^ 513
def Reused : Prop := Callers fun _ C Qa Qr D Q => odds (run C Qa Qr true true true D) (·.2.2.2.reused) ≤ 2 * Q ^ 2 / 2 ^ 513
def Total : Prop := Callers fun _ C Qa Qr D _ => odds (run C Qa Qr true true true D) (·.2.2.2.total) ≤ Qa / (prime : ℝ) ^ 4
def Early : Prop := Callers fun Γ C Qa Qr D Q => odds (run C Qa Qr true true true D) (·.2.2.2.early) ≤
  2 * Q ^ 2 / 2 ^ 513 + (Γ.ρ.N + 1) * Q / 2 ^ 256
def Unready : Prop := Callers fun Γ C Qa Qr D Q => odds (run C Qa Qr true true true D) (·.2.2.2.unready) ≤
  7 * Q ^ 2 / 2 ^ 513 + (Γ.ρ.N + 1) * Q / 2 ^ 256 + 2 * Qr / (prime : ℝ) ^ 3
/-- With no flag up, the run is the simulator over the check. -/
def Simulated : Prop := Games fun _ C n Qr A =>
  odds (run C n.Qa Qr true true true (caller C n.Qa n.Qs Qr A)) (fun e => e.1.1.1 ∧ ¬ e.Bad) ≤ advantage n C (realize C n.Qa n.Qs Qr A)
/-- The calls of the simulator. -/
def Counts : Prop := Games fun _ C n Qr A => Counted n.realized (realize C n.Qa n.Qs Qr A)

end Glaze.Game.Hybrid
