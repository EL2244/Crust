import ExactSeeds.Statement.Online
/-! # The plan of the proof for the online game, with one proposition for each step -/
noncomputable section
namespace ExactSeeds.Online
open Classical Finset Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- A program that asks for steps of attempts, under fixed functions in place of the hash and of ExpandA. -/
abbrev Driver := Prog (Empty ⊕ Ask) (Two (fun _ => Unit) Ask.Reply)
/-- It starts at most `N` attempts. -/
def Driver.Starts {α : Type} (P : Driver α) (N : ℕ) : Prop := P.Calls (Sum.elim (fun _ => false) Ask.isAttempt) N
/-- Its result and the last state, with attempts answered by `core`. -/
def run {α δ : Type} (S : Setting) (core : Core Empty (fun _ => Unit) δ) (P : Driver α) : PMF (α × State δ) :=
  law (P.serve (host S (fun y => call y) core) ⟨[], []⟩)
/-- The mean of a test on the result and the log. -/
def value {α δ : Type} (S : Setting) (core : Core Empty (fun _ => Unit) δ) (P : Driver α) (g : α → Log → ℝ≥0∞) : ℝ≥0∞ :=
  mean (run S core P) fun r => g r.1 r.2.log
/-- The true answers, where each attempt draws a nonce of its own. -/
def detached (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) : Core Empty (fun _ => Unit) Truth :=
  { real (fixedHash H) S a s with make := fun j _ => (real (fixedHash H) S a s).make j none }
/-- The simulated answers, with the stock signer under the key `s`. -/
def signed (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) : Core Empty (fun _ => Unit) Plan :=
  simulated (fixedHash H) S L a (image a.2 s) (Stock.sign (fixedHash H) 55 (L + 1) a s)
/-- The terms of one message. -/
def oneTerm (S : Setting) (A : Mat) : ℝ≥0∞ := .ofReal (fine A / 2 + 3 * wide S.B A + 1 / 2 ^ 299)
/-- The terms of one guess. -/
def guessTerm (S : Setting) (L : ℕ) (A : Mat) : ℝ≥0∞ := .ofReal ((L + 1) / 2 ^ 3600 + fine A / 2 + wide S.B A)

/-- Carried parts may be drawn afresh, at `2 ε_k` for each attempt. -/
def Detach : Prop := ∀ (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (α : Type) (P : Driver α) (N : ℕ)
    (g : α → Log → ℝ≥0∞), P.Starts N → (∀ x l, g x l ≤ 1) →
  value S (real (fixedHash H) S a s) P g ≤
    value S (detached H S a s) P g + .ofReal (N * if S.carry then 2 * kept a.2 else 0)
/-- One attempt on a nonce of its own, against any driver. -/
def OneMessage : Prop := ∀ (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (α : Type) (P : Driver α)
    (g : α → Log → ℝ≥0∞), size s.1 ≤ 4 → size s.2 ≤ 4 → S.σ.delta < 1 → P.Starts 1 → (∀ x l, g x l ≤ 1) →
  value S (detached H S a s) P g ≤ .ofReal S.theta * (value S (signed H S L a s) P g + oneTerm S a.2)
/-- All attempts on nonces of their own. -/
def Fresh : Prop := ∀ (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (α : Type) (P : Driver α) (N : ℕ)
    (g : α → Log → ℝ≥0∞), size s.1 ≤ 4 → size s.2 ≤ 4 → S.σ.delta < 1 → P.Starts N → (∀ x l, g x l ≤ 1) →
  value S (detached H S a s) P g ≤ .ofReal S.theta ^ N * (value S (signed H S L a s) P g + N * oneTerm S a.2)
/-- The driver outputs an answer of the stock signer that no release gave. -/
def Guessed (r : (Bytes × Sig) × State Plan) : Prop :=
  (∃ x ∈ r.2.attempts, x.hidden.sig = some r.1.2 ∧ x.msg = r.1.1) ∧ (r.1.1, some r.1.2) ∉ r.2.log
/-- A guess among `N` simulated attempts. -/
def GuessAmong (N : ℕ) : Prop := ∀ (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair)
    (P : Driver (Bytes × Sig)), size s.1 ≤ 4 → size s.2 ≤ 4 → P.Starts N →
  (run S (signed H S L a s) P).toOuterMeasure {r | Guessed r} ≤ N * guessTerm S L a.2
end ExactSeeds.Online
