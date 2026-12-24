import QuantumRewinding.OperatorTools
/-! The setting of the theorem on views: ring, slots, commitment, openings, noise and the planted key. -/
open Finset Matrix
noncomputable section
namespace LatticeFold
open Classical

/-- The mean of f under the weights w. -/
def mean {α : Type} [Fintype α] (w f : α → ℝ) : ℝ := ∑ x, w x * f x
/-- The mean of f under the uniform distribution. -/
def unif {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α
/-- Independent coordinates with the weights w. -/
def prodw {ι α : Type} [Fintype ι] (w : α → ℝ) (x : ι → α) : ℝ := ∏ i, w (x i)

/-- A distribution on ℤ with finite support, subgaussian with parameter γ. -/
structure Noise (γ : ℝ) where
  C : Type
  [fin : Fintype C]
  w : C → ℝ
  val : C → ℤ
  w0 : ∀ c, 0 ≤ w c
  w1 : ∑ c, w c = 1
  sub : ∀ θ : ℝ, ∑ c, w c * Real.exp (θ * val c) ≤ Real.exp (γ ^ 2 * θ ^ 2 / 2)
attribute [instance] Noise.fin

/-- What the proof uses of R = ℤ[X]/(X^d + 1), with d = 2h, and of Rp = R/p: the basis b of powers of X, the values at
h roots (one of each conjugate pair), reduction modulo p, and the f slots, which are fields of size Q. -/
structure Cyc (R Rp : Type) [CommRing R] [CommRing Rp] (p h f Q : ℕ) where
  h0 : 0 < h
  p0 : 0 < p
  b : Module.Basis (Fin (2 * h)) ℤ R
  ζ : Fin h → R →+* ℂ
  parseval : ∀ x, ∑ i, (b.repr x i : ℝ) ^ 2 = (∑ k, ‖ζ k x‖ ^ 2) / h
  unit : ∀ k i, ‖ζ k (b i)‖ = 1
  nz : ∀ k x, ζ k x = 0 → x = 0
  red : R →+* Rp
  surj : Function.Surjective red
  ker : ∀ x, red x = 0 ↔ ∃ y, x = p * y
  F : Fin f → Type
  [fld : ∀ s, Field (F s)]
  [fin : ∀ s, Fintype (F s)]
  card : ∀ s, Fintype.card (F s) = Q
  e : Rp ≃+* ∀ s, F s
attribute [instance] Cyc.fld Cyc.fin

/-- The coordinates (x₁, x₂, x₃) of a committed vector. -/
abbrev Idx (m n t : ℕ) := Fin m ⊕ (Fin n ⊕ Fin t)

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t : ℕ} {γ : ℝ}

/-- The squared Euclidean norm of the coefficients. -/
def sq (x : R) : ℝ := ∑ i, (c.b.repr x i : ℝ) ^ 2
/-- The element of the ideal J_s with the value a in slot s. -/
def inJ (s : Fin f) (a : c.F s) : Rp := c.e.symm (Pi.single s a)
/-- λ bounds the norm of a nonzero representative of J_s, for each slot s. -/
def Short (lam : ℝ) : Prop := ∀ s, ∃ x : R, x ≠ 0 ∧ (∃ a, c.red x = c.inJ s a) ∧ c.sq x ≤ lam ^ 2

/-- The commitment [A | I] z. -/
def com (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (z : Idx m n t → Rp) : Fin n ⊕ Fin t → Rp :=
  A *ᵥ (fun j => z (.inl j)) + fun i => z (.inr i)
/-- Twice the centred vector: 2z̃ = 2z − a·(2μ°), where μ2 = 2μ°. -/
def cen (μ2 z : Idx m n t → R) (a : R) : Idx m n t → R := fun j => 2 * z j - a * μ2 j
/-- (z, a) is an opening of U: a is a unit modulo p, |a| ≤ 2√τ, |z̃| ≤ 2β and Com z = aU. -/
def Opens (μ2 : Idx m n t → R) (τ β : ℝ) (A : Matrix (Fin n ⊕ Fin t) (Fin m) Rp) (U : Fin n ⊕ Fin t → Rp)
    (o : (Idx m n t → R) × R) : Prop :=
  IsUnit (c.red o.2) ∧ c.sq o.2 ≤ 4 * τ ∧ ∑ j, c.sq (cen μ2 o.1 o.2 j) ≤ 4 * (2 * β) ^ 2 ∧
    com A (fun j => c.red (o.1 j)) = fun i => c.red o.2 * U i
/-- The view a⁻¹z. -/
def view (o : (Idx m n t → R) × R) : Idx m n t → Rp := fun j => Ring.inverse (c.red o.2) * c.red (o.1 j)
/-- Slot s of ℓ·W⁽¹⁾. -/
def dot (s : Fin f) (l : Fin m → Rp) (W : Idx m n t → Rp) : c.F s := c.e (∑ j, l j * W (.inl j)) s

/-- The coins of one row (s, ε) of secret and noise. -/
abbrev Row (χ : Noise γ) (h m n : ℕ) := (Fin n ⊕ Fin m) × Fin (2 * h) → χ.C
/-- The ring element whose coefficients the coins give. -/
def el (χ : Noise γ) (ρ : Row χ h m n) (j : Fin n ⊕ Fin m) : R := ∑ i, χ.val (ρ (j, i)) • c.b i
/-- The Module-LWE sample sA + ε. -/
def smp (χ : Noise γ) (A : Matrix (Fin n) (Fin m) Rp) (ρ : Row χ h m n) : Fin m → Rp :=
  fun j => ∑ i, c.red (c.el χ ρ (.inl i)) * A i j + c.red (c.el χ ρ (.inr j))
/-- The weights of t independent rows. -/
def roww (χ : Noise γ) (σ : Fin t → Row χ h m n) : ℝ := prodw (prodw χ.w) σ
/-- The key with the top rows A and the extra rows B. -/
def key (A : Matrix (Fin n) (Fin m) Rp) (B : Fin t → Fin m → Rp) : Matrix (Fin n ⊕ Fin t) (Fin m) Rp :=
  Matrix.of (Sum.elim A B)
/-- What the planted key adds to the rows S₀A + E₀: the rows S₁A + E₁ + Δℓᵀ. -/
def plant (χ : Noise γ) (A : Matrix (Fin n) (Fin m) Rp) (σ : Fin t → Row χ h m n) (s : Fin f) (Δ : Fin t → c.F s)
    (l : Fin m → Rp) : Fin t → Fin m → Rp := fun r j => c.smp χ A (σ r) j + c.inJ s (Δ r) * l j
/-- The noise Ex₁ − Sx₂ of one half (S, E) on the vector x. -/
def noise (χ : Noise γ) (σ : Fin t → Row χ h m n) (x : Idx m n t → R) (r : Fin t) : R :=
  ∑ j, c.el χ (σ r) (.inr j) * x (.inl j) - ∑ i, c.el χ (σ r) (.inl i) * x (.inr (.inl i))
/-- The square of the norm ‖y‖ₓ, which measures y against x at each root (0/0 = 0). -/
def rel (x : Idx m n t → R) (y : Fin t → R) : ℝ := (∑ k, (∑ r, ‖c.ζ k (y r)‖ ^ 2) / ∑ j, ‖c.ζ k (x j)‖ ^ 2) / h
/-- The half σ acts on the opening o with noise above ϱ₁. -/
def Loud (χ : Noise γ) (μ2 : Idx m n t → R) (ϱ1 : ℝ) (σ : Fin t → Row χ h m n) (o : (Idx m n t → R) × R) : Prop :=
  ϱ1 ^ 2 < c.rel (cen μ2 o.1 o.2) (c.noise χ σ (cen μ2 o.1 o.2))
end Cyc

/-- cnt(r) in dimension N. -/
def cnt (N : ℕ) (r : ℝ) : ℝ := 2 * √(2 * Real.pi * Real.exp 1 * r ^ 2 / N) ^ N

/-- The numbers of the theorem on views, with d = 2h and N = td. -/
structure Par (p h Q t : ℕ) (γ : ℝ) where
  τ : ℝ
  β : ℝ
  lam : ℝ
  u : ℝ
  ϱ1 : ℝ
  J : ℕ
  t0 : 0 < t
  τ0 : 0 < τ
  β0 : 0 < β
  lam0 : 0 ≤ lam
  γ0 : 0 < γ
  u0 : 0 < u
  J0 : 0 < J
  tail : γ * √((t * (2 * h) : ℕ) + 2 * √((t * (2 * h) : ℕ) * u) + 2 * u) ≤ ϱ1
  wide : lam * √(Real.log (4 * (t * (2 * h) : ℕ)) / Real.pi)
    ≤ √2 * (2 * ϱ1 + 1) * √(2 * Real.pi / (t * (2 * h) : ℕ)) * (8 * √τ * β / J)
/-- δ. -/
def Par.δ {p h Q t : ℕ} {γ : ℝ} (P : Par p h Q t γ) : ℝ :=
  Q * (h * (P.J + 1)).choose h * cnt (t * (2 * h)) (√2 * (2 * P.ϱ1 + 1) * ((1 + 1 / P.J) * (8 * √P.τ * P.β)))
    / (p : ℝ) ^ (t * (2 * h))

end LatticeFold
