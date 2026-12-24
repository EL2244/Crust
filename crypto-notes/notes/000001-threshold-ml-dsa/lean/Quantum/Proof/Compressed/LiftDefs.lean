import Quantum.Proof.Compressed.DefineDefs

/-! # The compressed oracle as a rotation: definitions

A state on functions is mapped to amplitudes on databases by one real matrix for each cell, which depends on an angle. -/

open Classical Finset
open scoped ComplexConjugate

namespace Compressed

variable {C V B : Type} [Fintype C] [Fintype V] [Fintype B]

/-- One cell turned by the angle t. At t = 0 the cell holds the function's value. At t = pi/2 it
is compressed: the uniform part has moved to the empty symbol. -/
noncomputable def cell (V : Type) [Fintype V] (t : ℝ) : Option V → V → ℝ
  | none, _ => Real.sin t / √(Fintype.card V)
  | some u', u => (if u' = u then 1 else 0) - (1 - Real.cos t) / Fintype.card V

/-- The amplitude at the database D of the state f on functions, with cell c turned by θ c. -/
noncomputable def comp (θ : C → ℝ) (f : (C → V) → ℂ) (D : DB C V) : ℂ :=
  ∑ h : C → V, ((∏ c, cell V (θ c) (D c) (h c) : ℝ) : ℂ) * f h

/-- The angles θ, with the cells of T set to t. -/
noncomputable def turn (θ : C → ℝ) (T : Finset C) (t : ℝ) : C → ℝ :=
  fun c => if c ∈ T then t else θ c

/-- Recorded cells stand at 0 and the others at pi/2. -/
noncomputable def angle (Rc : DB C V) : C → ℝ := fun c => if Rc c = none then Real.pi / 2 else 0

/-- The rate at which the mean of om moves when the cells of T turn, as a sum over edges. -/
noncomputable def form (om : DB C V → ℝ) (T : Finset C) (φ : DB C V → ℂ) : ℝ :=
  ∑ E : DB C V, ∑ j ∈ T, if E j = none then
    ∑ u : V, (om E - om (E.put j u)) * (2 * (conj (φ E) * φ (E.put j u)).re) / √(Fintype.card V)
  else 0

/-- The squared parts of φ on the empty symbol, summed over the cells of T. -/
noncomputable def bot (T : Finset C) (φ : DB C V → ℂ) : ℝ :=
  ∑ E : DB C V, ∑ j ∈ T, if E j = none then ‖φ E‖ ^ 2 else 0

/-- The mean of f over the value of cell j. -/
noncomputable def avg (j : C) (f : (C → V) → ℂ) (h : C → V) : ℂ :=
  (∑ u : V, f (Function.update h j u)) / Fintype.card V

/-- The squared part of f that does not read cell j. -/
noncomputable def flat (j : C) (f : (C → V) → ℂ) : ℝ := ∑ h, ‖avg j f h‖ ^ 2

/-- The squared part of f that reads cell j. -/
noncomputable def rough (j : C) (f : (C → V) → ℂ) : ℝ := ∑ h, ‖f h - avg j f h‖ ^ 2

/-- The squared norm of a joint state of the program (index B) and the function. -/
noncomputable def nrm (Ψ : B → (C → V) → ℂ) : ℝ := ∑ b, ∑ h, ‖Ψ b h‖ ^ 2

/-- The chance of the database D. -/
noncomputable def rho (θ : C → ℝ) (Ψ : B → (C → V) → ℂ) (D : DB C V) : ℝ :=
  ∑ b, ‖comp θ (Ψ b) D‖ ^ 2

noncomputable def pot (om : DB C V → ℝ) (Rc : DB C V) (Ψ : B → (C → V) → ℂ) : ℝ :=
  ∑ D, om D * rho (angle Rc) Ψ D

noncomputable def occ (Rc : DB C V) (Ψ : B → (C → V) → ℂ) : ℝ :=
  ∑ b, ∑ c, if Rc c = none then rough c (Ψ b) else 0

variable {B' W L : Type} [Fintype B'] [Fintype W] {K : ℕ}

/-- D has at most m cells that Rc does not record. -/
def Loose (Rc D : DB C V) (m : ℕ) : Prop := Set.encard {c | D c ≠ none ∧ Rc c = none} ≤ m

/-- Each database met has at most m unrecorded cells. -/
def Thin (Rc : DB C V) (m : ℕ) (Ψ : B → (C → V) → ℂ) : Prop :=
  ∀ D, rho (angle Rc) Ψ D ≠ 0 → Loose Rc D m

/-- The state lies on functions that agree with the record. -/
def Agrees (Rc : DB C V) (Ψ : B → (C → V) → ℂ) : Prop :=
  ∀ b h, Ψ b h ≠ 0 → ∀ c u, Rc c = some u → h c = u

/-- The branch of a classical call at j that returns v. -/
noncomputable def cut (j : C) (v : V) (Ψ : B → (C → V) → ℂ) : B → (C → V) → ℂ :=
  fun b h => if h j = v then Ψ b h else 0

/-- A layer in the Fourier basis: a phase for each sector b and cell c. -/
noncomputable def phase (ph : B → C → V → ℂ) (Ψ : B → (C → V) → ℂ) : B → (C → V) → ℂ :=
  fun b h => (∏ c, ph b c (h c)) * Ψ b h

/-- An operator on the program's side. -/
noncomputable def app (A : Matrix B' B ℂ) (Ψ : B → (C → V) → ℂ) : B' → (C → V) → ℂ :=
  fun b' h => A.mulVec (fun b => Ψ b h) b'

/-- Schur's bound g on a set of edges (E, j, u), from E to E[j -> u], as a bilinear bound. -/
def Bil (Ed : DB C V → C → V → Prop) (g : ℝ) : Prop :=
  ∀ (x : DB C V → C → ℝ) (y : DB C V → ℝ), (∀ E j, 0 ≤ x E j) → (∀ D, 0 ≤ y D) →
    ∑ E, ∑ j, ∑ u, (if Ed E j u then x E j * y (E.put j u) / √(Fintype.card V) else 0) ≤
      g * √(∑ E, ∑ j, x E j ^ 2) * √(∑ D, y D ^ 2)

/-- The creation edges into the set A at unrecorded cells, among databases of at most s cells. -/
def Cre (A : DB C V → Prop) (Rc : DB C V) (s : ℕ) (E : DB C V) (j : C) (u : V) : Prop :=
  Rc j = none ∧ E j = none ∧ (E.put j u).AtMost s ∧ ¬ A E ∧ A (E.put j u)

/-- The removal edges into the set A have measure at most r^2. -/
def Rem (A : DB C V → Prop) (Rc : DB C V) (r : ℝ) : Prop :=
  ∀ E j, Rc j = none → E j = none → A E → (chance {u | ¬ A (E.put j u)} : ℝ) ≤ r ^ 2

def Rate (om : DB C V → ℝ) (Rc : DB C V) (s : ℕ) (G ρ : ℝ) : Prop :=
  ∀ (T : Finset C) (φ : DB C V → ℂ), (∀ j ∈ T, Rc j = none) → (∀ D, φ D ≠ 0 → D.AtMost s) →
    |form om T φ| ≤ 2 * √(∑ D, om D * ‖φ D‖ ^ 2) *
      (G * √(bot T φ) + ρ * T.card * √(∑ D, ‖φ D‖ ^ 2))

end Compressed
