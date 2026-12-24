import Sylvanite.Proof.Math.Oracle.Basic
/-! A hidden uniform table that a program reveals piece by piece and places bets on. -/
open ENNReal
namespace Sylvanite.Hidden
variable {J : Type} (M : J → Type)

/-- The revealed part of the table. -/
abbrev Part := ∀ j, Option (M j)

variable {M}
/-- The table that agrees with `ρ` where it is defined and with `ω` elsewhere. -/
def fill (ρ : Part M) (ω : ∀ j, M j) (j : J) : M j := (ρ j).getD (ω j)

open Classical in
/-- `ρ` after the entries of `ω` in `A` are revealed. -/
noncomputable def show_ (ρ : Part M) (ω : ∀ j, M j) (A : Set J) : Part M :=
  fun j => if j ∈ A then some (ω j) else ρ j

/-- `ρ` is part of `ω`. -/
def Cons (ρ : Part M) (ω : ∀ j, M j) : Prop := ∀ j v, ρ j = some v → ω j = v

variable (M) in
inductive BQ
  | reveal (A : Set J)
  | bet (φ : (∀ j, M j) → Prop) (w : ℝ≥0∞)

abbrev BR : BQ M → Type
  | .reveal _ => Part M
  | .bet .. => Unit

variable (M) in
structure BS where
  ρ : Part M
  bad : Prop
  wt : ℝ≥0∞

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]

/-- Given what is revealed, `φ` has probability at most `w`. -/
def Valid (ρ : Part M) (φ : (∀ j, M j) → Prop) (w : ℝ≥0∞) : Prop :=
  Pr (PMF.uniformOfFintype (∀ j, M j)) (fun ω => φ (fill ρ ω)) ≤ w

open Classical in
/-- A valid bet costs `w` and raises the flag if it is true; other bets are ignored. -/
noncomputable def hb (ω : ∀ j, M j) : ∀ q : BQ M, BS M → PMF (BR q × BS M)
  | .reveal A, s => PMF.pure (show_ s.ρ ω A, { s with ρ := show_ s.ρ ω A })
  | .bet φ w, s => PMF.pure ((), if Valid s.ρ φ w then ⟨s.ρ, s.bad ∨ φ ω, s.wt + w⟩ else s)

/-- The flag is raised with probability at most the largest total weight. -/
def BetsLe (M : J → Type) [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)] : Prop :=
  ∀ (α : Type) (c : Comp (BQ M) BR α) (W : ℝ≥0∞),
    (∀ ω, ∀ o ∈ (c.run (hb ω) ⟨fun _ => none, False, 0⟩).support, o.2.wt ≤ W) →
    (Ex (PMF.uniformOfFintype (∀ j, M j)) fun ω =>
      Pr (c.run (hb ω) ⟨fun _ => none, False, 0⟩) fun o => o.2.bad) ≤ W

end Sylvanite.Hidden
