import Quantum.Proof.Bridge
import Quantum.Statement.Rules
import Common.Oracle
import Common.Prog
/-! # The parts of the proof of SmallRangeRule

These statements are tools, and no claim names them. PolyBound is analysis. KernelPoly and Core are counting. Degree
reads a tree on a fixed table. Game joins them for a tree on the calls of the game SmallRange. -/
noncomputable section
namespace Quantum.Range
open Classical Common Polynomial
open scoped ENNReal

/-- The mean over a finite type. -/
def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω
/-- f is a sum of functions that each read at most D cells. -/
def Deg {𝕜 C : Type} [Field 𝕜] {V : C → Type} (D : ℕ) (f : ((c : C) → V c) → 𝕜) : Prop :=
  f ∈ Submodule.span 𝕜 {g : ((c : C) → V c) → 𝕜 | ∃ T : Finset C, T.card ≤ D ∧ ∀ u u', (∀ c ∈ T, u c = u' c) → g u = g u'}
/-- Q is a sum of functions that each read the relation among at most D cells. -/
def RelDeg {C : Type} (D : ℕ) (Q : (C → C → Prop) → ℝ) : Prop :=
  Q ∈ Submodule.span ℝ {g : (C → C → Prop) → ℝ | ∃ T : Finset C, T.card ≤ D ∧
    ∀ E E', Equivalence E → Equivalence E' → (∀ x ∈ T, ∀ y ∈ T, E x y ↔ E' x y) → g E = g E'}

/-- Theorem 7.2 of Zhandry's thesis, for degree D - 1. -/
def PolyBound : Prop := ∀ (p : ℝ[X]) (D : ℕ), p.natDegree ≤ D - 1 → p.eval 0 ∈ Set.Icc (0 : ℝ) 1 →
  (∀ r : ℕ, 0 < r → p.eval (1 / (r : ℝ)) ∈ Set.Icc (0 : ℝ) 1) →
  ∀ r : ℕ, 0 < r → |p.eval (1 / (r : ℝ)) - p.eval 0| ≤ Real.pi ^ 2 * D ^ 3 / (6 * r)
/-- The mean of Q at the kernel of a uniform map to r values is a polynomial in 1/r. -/
def KernelPoly : Prop := ∀ (C : Type) [Fintype C] (D : ℕ) (Q : (C → C → Prop) → ℝ), RelDeg D Q →
  ∃ p : ℝ[X], p.natDegree ≤ D - 1 ∧ p.eval 0 = Q Eq ∧
    ∀ r : ℕ, 0 < r → p.eval (1 / (r : ℝ)) = avg fun b : C → Fin r => Q fun x y => b x = b y
/-- The two worlds with one stem. -/
def CoreOne : Prop := ∀ (C Y U : Type) [Fintype C] [Fintype Y] [Nonempty Y] [Fintype U] [Nonempty U] (D : ℕ)
  (P : (C → Y × U) → ℝ), (∀ H, P H ∈ Set.Icc (0 : ℝ) 1) → Deg D P →
  |(avg fun w : (C → Y) × (Y → U) => P fun x => (w.1 x, w.2 (w.1 x))) - avg P| ≤ Real.pi ^ 2 * D ^ 3 / (3 * Fintype.card Y)
/-- The two worlds with finitely many stems. -/
def Core : Prop := ∀ (C P Y : Type) (Z : P → Type) [Fintype C] [Fintype P] [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)]
  [∀ s, Nonempty (Z s)] (s : C → P) (D : ℕ) (F : ((x : C) → Y × Z (s x)) → ℝ), (∀ H, F H ∈ Set.Icc (0 : ℝ) 1) → Deg D F →
  |(avg fun w : (C → Y) × ((c : P × Y) → Z c.1) => F fun x => (w.1 x, w.2 (s x, w.1 x))) - avg F| ≤
    Real.pi ^ 2 * D ^ 3 / (3 * Fintype.card Y)

/-- The host that answers each call from the fixed g. -/
def table {Q : Type} {R : Q → Type} (g : (x : Q) → R x) (x : Q) (_ : Unit) : PMF (R x × Unit) := .pure (g x, ())
/-- Let the answer at each call in F read one cell of the table u. Then the chance of a tree inside F has degree at most
2 J q + N in u. -/
def Degree : Prop := ∀ (Q C α : Type) (R : Q → Type) [∀ x, Finite (R x)] (V : C → Type) (S : Regs) (t : Tree S Q R α)
  (F : Finset Q) (a : Q → Bool) (J q d N : ℕ) (g : ((c : C) → V c) → (x : Q) → R x) (ψ : S.Basis → ℂ) (E : α → Prop),
  (∀ x ∈ F, ∃ c, ∀ u u', u c = u' c → g u x = g u' x) → t.Within (fun _ => Set.univ) F →
  t.Caps (fun _ => true) (Law.Plain a · J) q d N → mass ψ = 1 →
  Deg (2 * J * q + N) fun u => (mean (table (g u)) (t.shadow ψ) () fun y => if E y.1 then 1 else 0).toReal
/-- The game's bound for a tree on its calls. -/
def Game : Prop := ∀ (X P Y : Type) (Z : P → Type) [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)]
  (s : X → P) (S : Regs) (t : Tree S (Probe X) (fun c => Y × Z (s c.point)) Bool) (a : Probe X → Bool) (J q d N : ℕ) ψ,
  t.Caps (fun _ => true) (Law.Plain a · J) q d N → mass ψ = 1 →
  SmallRange.gap s (t.shadow ψ) ≤ Real.pi ^ 2 * (2 * J * q + N) ^ 3 / (3 * Fintype.card Y)
/-- A program whose calls lie in the finite set F has the law of uniform tables on F. -/
def Tables : Prop := ∀ (Z α : Type) (V : Z → Type) [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] (F : Finset Z) (p : Prog Z V α)
  (v₀ : (z : Z) → V z) (φ : α → ℝ≥0∞), Within (fun _ => Set.univ) F p →
  ∑' a, lazy (fun z => unif (V z)) p (fun _ => none) a * φ a =
    (∑ u : (z : F) → V z, ∑' a, fixed (fun z => if h : z ∈ F then u ⟨z, h⟩ else v₀ z) p a * φ a) /
      Fintype.card ((z : F) → V z)
end Quantum.Range
