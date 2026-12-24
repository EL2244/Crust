import QuantumRewinding.CollapsingGames
import QuantumRewinding.OracleCells
import LatticeFold.Setting
/-! LWE, the collapsing game with a check, and the reduction of the theorem on short preimages. -/
open scoped InnerProductSpace Real
open Finset Matrix QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

section lwe
variable {p : ℕ} [NeZero p] {K ν μ : Type} [Fintype K] [Fintype ν] [Fintype μ]
/-- χ_σ, the distribution on ℤ with probabilities proportional to exp(−j²/2σ²). -/
def chi (σ : ℝ) (j : ℤ) : ℝ := Real.exp (-(j : ℝ) ^ 2 / (2 * σ ^ 2)) / ∑' i : ℤ, Real.exp (-(i : ℝ) ^ 2 / (2 * σ ^ 2))
/-- χ_σ modulo p. -/
def chiMod (σ : ℝ) (r : ZMod p) : ℝ := ∑' j : ℤ, if (j : ZMod p) = r then chi σ j else 0
/-- The chance that the test D outputs 1 on (κ, Bᵀs + ε). The key κ has the weights wK and names the matrix B κ, the
secret has the weights wS, and the noise is χ_σ in each coordinate. -/
def lweReal (wK : K → ℝ) (B : K → Matrix ν μ (ZMod p)) (wS : (ν → ZMod p) → ℝ) (σ : ℝ) (D : K → (μ → ZMod p) → ℝ) : ℝ :=
  mean wK fun κ => mean wS fun s => mean (prodw (chiMod σ)) fun ε => D κ ((B κ)ᵀ *ᵥ s + ε)
/-- The chance that D outputs 1 on (κ, u) for a uniform u. -/
def lweUnif (wK : K → ℝ) (D : K → (μ → ZMod p) → ℝ) : ℝ := mean wK fun κ => unif (D κ)
/-- The advantage of D. -/
def lweAdv (wK : K → ℝ) (B : K → Matrix ν μ (ZMod p)) (wS : (ν → ZMod p) → ℝ) (σ : ℝ) (D : K → (μ → ZMod p) → ℝ) : ℝ :=
  |lweReal wK B wS σ D - lweUnif wK D|
/-- From a test for the matrix [A | I] to a test for A: draw u₂ uniformly and put u₁ = Aᵀu₂ + b₁. -/
def widen (A : K → Matrix ν μ (ZMod p)) (D : K → (μ ⊕ ν → ZMod p) → ℝ) (κ : K) (b : μ → ZMod p) : ℝ :=
  unif fun u₂ => D κ (Sum.elim ((A κ)ᵀ *ᵥ u₂ + b) u₂)
/-- The uniform weights. -/
def flat (α : Type) [Fintype α] (_ : α) : ℝ := (Fintype.card α : ℝ)⁻¹
end lwe

section game
variable {E F K X Lb : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype K] [Fintype X]
  {G : K → Type} [∀ κ, NormedAddCommGroup (G κ)] [∀ κ, InnerProductSpace ℂ (G κ)] [∀ κ, FiniteDimensional ℂ (G κ)]
/-- The game is a valid adversary: each history of the first stage gives a label, the basis projectors of the register that it sends,
and the effect "output 1" of the second stage, with weight at most ‖ψ‖², orthogonal projectors, and 0 ≼ T ≼ 1. -/
structure Fair (g : Game E F X Lb) : Prop where
  wt : ∀ ψ, g.wt ψ ≤ ‖ψ‖ ^ 2
  orth : ∀ k, Orth (g.out k).B
  pos : ∀ k, Pos (g.out k).T
  le : ∀ k, (g.out k).T ≼ 1
/-- Keep the valid values m of the register, each with the amplitude a m. -/
def keep (V : Lb → X → Prop) (o : Turn F X Lb) (a : X → ℂ) (x : F) : F :=
  ∑ m ∈ univ.filter (V o.dig), a m • o.B m x
/-- The chance of 1 in world 0: the challenger only checks that the value is valid. -/
def world0 (V : Lb → X → Prop) (g : Game E F X Lb) (ψ : E) : ℝ := g.ex (fun o x => ev o.T (keep V o 1 x)) ψ
/-- The chance of 1 in world 1: the challenger also measures the register. -/
def world1 (V : Lb → X → Prop) (g : Game E F X Lb) (ψ : E) : ℝ :=
  g.ex (fun o x => ∑ m ∈ univ.filter (V o.dig), ev o.T (o.B m x)) ψ
/-- The gap, with the key averaged inside the absolute value. -/
def gap (wK : K → ℝ) (V : K → Lb → X → Prop) (g : ∀ κ, Game E (G κ) X Lb) (ψ : E) : ℝ :=
  |mean wK fun κ => world0 (V κ) (g κ) ψ - world1 (V κ) (g κ) ψ|

/-- Two distinct valid values for one label. -/
def Clash (V : Lb → X → Prop) (t : Lb × X × X) : Prop := t.2.1 ≠ t.2.2 ∧ V t.1 t.2.1 ∧ V t.1 t.2.2
/-- Prepare (|a⟩ + |b⟩)/√2. -/
def both (a b : X) : ℂ →ₗ[ℂ] Reg X ℂ :=
  LinearMap.toSpanSingleton ℂ _ (WithLp.toLp 2 fun m => if m = a ∨ m = b then (((√2)⁻¹ : ℝ) : ℂ) else 0)
/-- The adversary made from a finder c of such pairs, whose other registers are measured and dropped: submit the
superposition of the pair, and test for that vector. -/
def clashGame (V : Lb → X → Prop) (c : Prog E ℂ (Lb × X × X)) : Game E (Reg X ℂ) X Lb :=
  c.bind fun t => Prog.one ⟨t.1, fun m => pj (· = m), both t.2.1 t.2.2 ∘ₗ (both t.2.1 t.2.2)†⟩
    (if Clash V t then both t.2.1 t.2.2 else 0)

variable {p : ℕ} [NeZero p] {ν μ : Type} [Fintype ν] [Fintype μ]
/-- How values and labels are read: a value is an integer vector, and a label fixes U and a center. -/
structure Reading (X Lb ν μ : Type) (p : ℕ) where
  val : X → μ → ℤ
  inj : Function.Injective val
  U : Lb → ν → ZMod p
  x0 : Lb → μ → ℝ
namespace Reading
variable (r : Reading X Lb ν μ p)
/-- The value modulo p. -/
def res (m : X) : μ → ZMod p := fun i => r.val m i
/-- y = x − x₀. -/
def y (l : Lb) (m : X) : EuclideanSpace ℝ μ := WithLp.toLp 2 fun i => r.val m i - r.x0 l i
/-- Bx = U modulo p and |x − x₀| ≤ β. -/
def Short (B : Matrix ν μ (ZMod p)) (β : ℝ) (l : Lb) (m : X) : Prop := B *ᵥ r.res m = r.U l ∧ ‖r.y l m‖ ≤ β
end Reading

/-- 𝗀(y). -/
def damp (p : ℕ) (σ : ℝ) (y : EuclideanSpace ℝ μ) : ℝ := Real.exp (-(2 * π ^ 2 * σ ^ 2 * ‖y‖ ^ 2 / p ^ 2))
/-- ξ. -/
def xi (p : ℕ) (σ β : ℝ) : ℝ := Real.exp (-(4 * π ^ 2 * σ ^ 2 * β ^ 2 / p ^ 2))
/-- ϑ(y), for ε' = σe with e a standard Gaussian vector. -/
def angle (p : ℕ) (σ : ℝ) (e y : EuclideanSpace ℝ μ) : ℝ := 2 * π * ⟪σ • e, y⟫_ℝ / p
/-- The amplitude that steps 1 to 3 of the reduction give the value m, for the outcome b' of step 2. -/
def Reading.amp (r : Reading X Lb ν μ p) (σ β : ℝ) (u : μ → ZMod p) (e : EuclideanSpace ℝ μ) (b' : Bool) (l : Lb) (m : X) : ℂ :=
  (xi p σ β / damp p σ (r.y l m) ^ 2 : ℝ)
    * (if b' then Complex.I * Real.sin (angle p σ e (r.y l m)) else Real.cos (angle p σ e (r.y l m)))
    * ZMod.stdAddChar (u ⬝ᵥ r.res m)
/-- The reduction, as a test on (κ, u): run the first stage, check, filter, damp and turn the register, run the second
stage, and output its bit plus b'. -/
def Reading.red (r : Reading X Lb ν μ p) (σ β : ℝ) (V : K → Lb → X → Prop) (g : ∀ κ, Game E (G κ) X Lb) (ψ : E)
    (κ : K) (u : μ → ZMod p) : ℝ :=
  (g κ).ex (fun o x => ∫ e, ev o.T (keep (V κ) o (r.amp σ β u e false o.dig) x)
    + ev (1 - o.T) (keep (V κ) o (r.amp σ β u e true o.dig) x) ∂ProbabilityTheory.stdGaussian _) ψ
end game
end LatticeFold
