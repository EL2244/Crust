import Quantum.Extract.Statement
/-! # Early extraction, in the form of Don, Fehr, Majenz and Schaffner (Eurocrypt 2022, Corollary 4.8)

An algorithm queries a random oracle H from C to Y, outputs values t₁, .., t_l in the course of its run, and ends with an
output that names points x₁, .., x_l. The game extracts a point from each tᵢ at the moment it is output, and queries H at
each named point after the run. The simulator is the one of Quantum.Extract.Statement, which differs from theirs. The output
is classical here, and Gentle covers any later measurement. -/
noncomputable section
namespace Quantum.Extract
open Classical Common
variable {C T Y α β : Type} {S : Regs}

/-- inl c queries the oracle, and inr t outputs the value t. -/
abbrev Rounds (S : Regs) (C T Y : Type) := Tree S (C ⊕ T) (Two (fun _ => Y) fun _ => Unit)
abbrev Alone : Empty → Type := fun _ => Unit
/-- Queries the oracle at each listed point. -/
def opens : List C → (List (C × Y) → Player S C T Y Alone β) → Player S C T Y Alone β
  | [], k => k []
  | x :: xs, k => .ask (.hash x) fun y => opens xs fun l => k ((x, y) :: l)
/-- A routine of a layer, on the calls of the game. -/
def routine (f : Prog (C ⊕ T) (Two (fun _ => Y) fun _ => Unit) β) : Code C T Y Alone β :=
  f.via fun | .inl c => call (Call.hash c) | .inr _ => pure ()
/-- The game, which returns the output, the values tᵢ and the named points with their hashes. -/
def early (named : α → List C) : Rounds S C T Y α → List T → Player S C T Y Alone (α × List T × List (C × Y))
  | .ret a, ts => opens (named a) fun l => .ret (a, ts, l)
  | .draw p k, ts => .draw p fun b => early named (k b) ts
  | .ask (.inl c) k, ts => .ask (.hash c) fun y => early named (k y) ts
  | .ask (.inr t) k, ts => .ask (.extract t) fun _ => early named (k ()) (t :: ts)
  | .act m op k, ts => .act m op fun i => early named (k i) ts
  | .layer l f k, ts => .layer l (fun x => routine (f x)) (early named k ts)
def prob (E : α → Prop) (p : Prog Empty Alone α) : ℝ := Textbook.pr (fixed (fun _ => ()) p) E
/-- With n = q + h + l queries in all, the runs with the true oracle and with the simulator are within 8 n sqrt(l γ). A
named point, or any other point queried classically, has the mark tᵢ and differs from the point extracted from tᵢ with
chance at most 8 n² (n γ' + l γ). The published values are 8 l n sqrt(2 γ), and 8 l (n - l + 1) sqrt(2 γ) +
40 e² (n + 1)³ γ' + 2/|Y|. The second bound here is not always the smaller one: it trades the root term for 8 n² l γ. -/
def Early : Prop := ∀ (C T Y α : Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
  (A : Rounds S C T Y α) ψ (named : α → List C) (q d h l : ℕ) (γ γ' : ℝ), mass ψ = 1 →
  A.Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) q d h → A.Caps Sum.isRight (Law.Plain Sum.isLeft · 1) q d l →
  (∀ a, (named a).length ≤ l) → Rare mark γ → Apart mark γ' → let n : ℝ := q + h + l; let G := early named A []
  (∀ E, |prob E (real G ψ) - prob E (simulated mark G ψ)| ≤ 8 * n * √(l * γ)) ∧
  prob (fun r => Missed mark r.2.1 r.2.2) (simulated mark (logged G [] []) ψ) ≤ 8 * n ^ 2 * (n * γ' + l * γ)
end Quantum.Extract
