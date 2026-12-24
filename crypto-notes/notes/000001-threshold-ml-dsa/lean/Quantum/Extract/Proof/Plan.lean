import Quantum.Extract.Statement
/-! # The steps of the proofs on extraction

All bounds come from one fact. On one cell, swap = 1 - v v* for v = (empty) - (uniform), so for the projection P on a set of
values of share μ the operator (swap - 1) P has norm sqrt(2 μ). A query at the cell c is swap, a map that is diagonal in
the table, and swap again. -/
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function
variable {C T Q Y α σ G : Type} {R : Q → Type} {S : Regs} [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
def share (P : Y → Prop) : ℝ := Textbook.pr (unif Y) P
def size (D : DB C Y) : ℕ := (Finset.univ.filter fun c => D c ≠ none).card
/-- A set of databases that an entry never leaves, and that a new value enters with share μ at most. -/
def Scarce (B : DB C Y → Prop) (n : ℕ) (μ : ℝ) : Prop := ∀ c (D : DB C Y), D c = none →
  (B D → ∀ y, B (update D c (some y))) ∧ (¬ B D → size D ≤ n → share (fun y => B (update D c (some y))) ≤ μ)
/-- The weight that a query moves into a scarce set. -/
def Enter : Prop := ∀ (C T Q Y : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (B : DB C Y → Prop) (n m : ℕ) (μ : ℝ) L (φ : (regs S C Y).Basis → ℂ), Scarce B n μ → Within m φ →
  (∀ l (f : S.X → Code C T Y R S.V), m + l.card ≤ n →
    √(mass (onDB (part B) *ᵥ (query L l f *ᵥ φ))) ≤ √(mass (onDB (part B) *ᵥ φ)) + l.card * (2 * √(2 * μ)) * √(mass φ)) ∧
  ∀ c, m + 1 ≤ n → √(∑ v, mass (onDB (part B) *ᵥ (look L c v *ᵥ φ))) ≤ √(mass (onDB (part B) *ᵥ φ)) + 2 * √(2 * μ) * √(mass φ)
/-- The label reads a cell only where its value lies in a set of share μ at most. -/
def Reads (lab : DB C Y → G) (μ : ℝ) : Prop := ∀ c, ∃ P : Y → Prop, share P ≤ μ ∧
  ∀ (D : DB C Y) y, ¬ P y → lab (update D c (some y)) = lab (update D c none)
/-- A query almost commutes with the measurement of such a label. -/
def Pass : Prop := ∀ (C T Q Y G : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] [Fintype G]
  (lab : DB C Y → G) (μ : ℝ) L (φ : (regs S C Y).Basis → ℂ), Reads lab μ →
  (∀ l (f : S.X → Code C T Y R S.V), √(∑ g, mass (query L l f *ᵥ (onDB (part (lab · = g)) *ᵥ φ) -
    onDB (part (lab · = g)) *ᵥ (query L l f *ᵥ φ))) ≤ l.card * (8 * √μ) * √(mass φ)) ∧
  ∀ c, √(∑ g, ∑ v, mass (look L c v *ᵥ (onDB (part (lab · = g)) *ᵥ φ) -
    onDB (part (lab · = g)) *ᵥ (look L c v *ᵥ φ))) ≤ 8 * √μ * √(mass φ)
/-- The player with its extractions left out. -/
def skip : Player S C T Y R α → Player S C T Y R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => skip (k b)
  | .ask (.extract _) k => skip (k none)
  | .ask (.hash c) k => .ask (.hash c) fun y => skip (k y)
  | .ask (.other x) k => .ask (.other x) fun r => skip (k r)
  | .act m op k => .act m op fun i => skip (k i)
  | .layer l f k => .layer l f (skip k)
/-- With no extraction the compressed oracle is exact. -/
def Exact : Prop := ∀ (C T Q Y α σ : Type) (R : Q → Type) (S : Regs) [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y]
  (mark : C → Y → T) (t : Player S C T Y R α) ψ o (j q d : ℕ) (host : (x : Q) → σ → PMF (R x × σ)) s,
  mass ψ = 1 → t.Caps (fun _ => false) (Slot o j) q d 0 → Still o host →
  lawWith host (real t ψ) s = lawWith host (simulated mark (skip t) ψ) s
def GentleStep : Prop := Pass → Stays → Exact → Gentle
def BindingStep : Prop := Enter → Stays → Sparse → Binding
end Quantum.Extract
