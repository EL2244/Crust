import Ml87.Pingo.Statement.Ramp
import Ml87.Fips204.ReadsOn.Statement
/-! # Pingo at ML-DSA-87 where SampleInBall reads on

The bounds in the game on attempts hold for every run that agrees with the model's up to a short answer of H (`Ml87/Fips204/ReadsOn`). -/
noncomputable section
namespace Ml87.Pingo.ReadsOn
open Finset _root_.Pingo _root_.ReadsOn
open Common Coin Ramp
open _root_.JointTest (accepting solving)

/-- The run whose chance is `Test.forgery`. -/
def run (T : Test) (N : Test.Counts) (deal : PMF (T.Known × Pair)) (A : T.Player (Bytes × Sig)) : Common.P Prop := do
  let ((msg, s), k, _, l) ← T.play N deal A
  pure ((← accepts call 75 k.pub.pk msg s) ∧ msg ∉ l)
/-- The step, for q calls of H and m calls of the game. The call that steers an attempt makes 130 calls, and the verifier makes 4. -/
def Step : Prop := ∀ (T : Test) N deal (A : T.Player (Bytes × Sig)) (q m : ℕ), A.Calls q m →
  Within alone (run T N deal A) (T.forgery N deal A + (q + 130 * m + 4 : ℕ) / 2 ^ 331)
/-- `Ends` for each such run, with the term added. -/
def EndsOn {Γ : Family} (C : Finset (Party Γ)) (h : Handed Γ) (listed : Team Γ → Prop) (deal : PMF (Dealt Γ × Pair))
    (last : (h.Open → KeyOnly.Public → Common.P (Bytes × Sig)) → ℝ) : Prop :=
  ∀ (a s q m : ℕ) pass (R α : ℝ) (A : (test Γ C h listed).Player (Bytes × Sig)), (∀ d ∈ deal.support, pass d → ListedPass listed d) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → a ≤ 2 ^ 72 → 2 ≤ α → α ≤ 2 ^ 28 → A.Calls q m →
  Within alone (run (test Γ C h listed) ⟨a, s, 2 ^ 18⟩ (given deal pass) A)
    (bound Γ.row a s q m R α (last ((test Γ C h listed).forger ⟨a, s, 2 ^ 18⟩ A)) + (q + 130 * m + 4 : ℕ) / 2 ^ 331)
/-- Each bound in the form `Ends` passes to these runs, among them the bounds on stock pieces, on coverings and by the lift. -/
def Carries : Prop := ∀ (Γ : Family) C (h : Handed Γ) listed deal last, Ends C h listed deal last → EndsOn C h listed deal last
/-- The bound of `Ml87.Pingo.OnRamp`. -/
def Lead : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (ϱ : ℚ × ℚ) (shape : Shape) (C U : Finset (Fin ρ.N)),
  ((ρ, b), ϱ) ∈ rampRows → C ⊆ U → #U = ρ.f → let K := rampAt ρ ϱ; let deal := K.deal ρ shape; let o := handed b K shape U C
  EndsOn C o (fun _ => True) deal fun B =>
    (1 + 2⁻¹ ^ 14) * (advantage U (errors ϱ) (accepting B) + World.rom.stmsis87 (solving (deal.map fun d => K.seen U d.1) B))
/-- `EndsOn` gives back `Ends` with the term added. -/
def Back : Prop := ∀ (Γ : Family) C (h : Handed Γ) listed deal last, EndsOn C h listed deal last →
  ∀ (a s q m : ℕ) pass (R α : ℝ) (A : (test Γ C h listed).Player (Bytes × Sig)), (∀ d ∈ deal.support, pass d → ListedPass listed d) →
  (deal.toOuterMeasure {d | pass d}).toReal * R = 1 → a ≤ 2 ^ 72 → 2 ≤ α → α ≤ 2 ^ 28 → A.Calls q m →
  (test Γ C h listed).forgery ⟨a, s, 2 ^ 18⟩ (given deal pass) A ≤
    bound Γ.row a s q m R α (last ((test Γ C h listed).forger ⟨a, s, 2 ^ 18⟩ A)) + (q + 130 * m + 4 : ℕ) / 2 ^ 331
/-- The run has the model's chance. -/
def Same : Prop := ∀ (T : Test) N deal (A : T.Player (Bytes × Sig)), Pr (run T N deal A) = T.forgery N deal A
end Ml87.Pingo.ReadsOn
