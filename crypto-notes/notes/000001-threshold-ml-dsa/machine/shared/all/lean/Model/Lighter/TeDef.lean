import Model.Lighter.Inst
/-! The objects of the side of the test. -/
namespace Lighter
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
namespace Row
variable (R : Row)
def Lp : Rat := R.L * (𝐩ₙ - 1 : Nat) / 𝐩ₙ
def nhi : Nat := R.F.length - 1
def c0 : Rat := (R.F.getD 0 0 : Nat) / 𝐔
/-- λ^y. -/
noncomputable def pw (y : ℝ) : ℝ := exp (y / ofRat R.Lp)
noncomputable def fineR (F : Nat → ℝ) : ℝ := avg 𝐔 fun u => avgVec 𝐒 3 fun v => F (𝐒 * (15 - above R.A u) + (v 0 + v 1 + v 2))
noncomputable def noiseR (F : Option Nat × Option Nat → ℝ) : ℝ :=
  avg 𝐔 fun u => R.fineR fun e => R.fineR fun e' => F (R.level u e, R.level (𝐔 - 1 - u) e')
/-- The chance that the noise is live and at least e above its lower end. -/
noncomputable def tail (e : Int) : ℝ := avg 𝐔 fun u => R.fineR fun d => iv ((R.level u d).any (fun n => decide (e ≤ n)) = true)
structure Tail (Ku Kl : Rat) : Prop where
  up : ∀ e : Int, R.tail e ≤ ofRat Ku * R.pw (-(e : ℝ))
  low : ∀ e : Int, 3 * 𝐒 ≤ e → e ≤ R.nhi * 𝐠 → ofRat Kl * R.pw (-(e : ℝ)) ≤ R.tail e
  tab : ∀ m, m ≤ R.nhi → ((R.F.getD m 0 : Nat) : ℝ) / 2 ^ 50 ≤ ofRat R.c0 * R.pw (-((m * 𝐠 : Nat) : ℝ)) + 1 / 2 ^ 51
noncomputable def accT (t t' : Int) (j : Bool) (v : Nat × Nat) : ℝ :=
  R.noiseR fun e => iv (pick (R.bit' t e.1 v.1) (R.bit' t' e.2 v.2) = some j)
noncomputable def p12 (t t' : Int) (v : Nat × Nat) : ℝ := R.noiseR fun e => iv (R.bit' t e.1 v.1 = true ∧ R.bit' t' e.2 v.2 = true)
end Row
/-- φ − g ⌈(φ + w)/g⌉. -/
def rr (φ w : Int) : Int := φ + 𝐠 * (-(φ + w) / 𝐠)
def Cx (x : Nat) : Rat := ((x - 1) ^ (x - 1) : Nat) / (x ^ x : Nat)
namespace Row
variable (R : Row)
def Theta (θ : Nat → Rat) (x : Nat) : Prop := ∀ i, i ≤ x → ∀ φ : Int,
  avg 𝐩ₙ (fun v => R.fineR fun d => R.pw ((i : ℝ) * ((rr φ ((R.off v : Int) - d) : Int) : ℝ))) ≤ ofRat (θ i)
def Theta0 (θ : Nat → Rat) (x : Nat) : Prop := ∀ i, i ≤ x → ∀ φ : Int,
  R.fineR (fun d => R.pw ((i : ℝ) * ((rr φ (-(d : Int)) : Int) : ℝ))) ≤ ofRat (θ i)
/-- The three terms with one exponent. -/
noncomputable def sing (Ku Kl : Rat) (k1 k2 k3 : Nat) (t : Int) : ℝ :=
  ofRat (Kl * Cx k1) * R.pw ((-(3 * 𝐒) + k1 * (t - R.wlo + 3 * 𝐒) : Int) : ℝ)
  + ofRat Kl * R.pw ((-(R.nhi * 𝐠) - k2 * (t - R.wlo + (R.nhi - 1) * 𝐠) : Int) : ℝ)
  + ofRat Ku * R.pw ((-((R.nhi + 1) * 𝐠 + 2 * 𝐒) + k3 * (t - (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒)) : Int) : ℝ)
/-- The binomial sum. -/
noncomputable def bino (θ : Nat → Rat) (x : Nat) (t t' : Int) : ℝ :=
  ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) * R.pw ((-(x * R.wlo) : Int) : ℝ) *
    sumTo (x + 1) fun i => (choose x i : ℝ) * ofRat (θ i) * ofRat (θ (x - i)) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ)
noncomputable def defi (Kl : Rat) (t t' : Int) (v : Nat × Nat) : ℝ :=
  plus (ofRat Kl * R.pw ((t - R.wlo - R.off v.1 : Int) : ℝ) - R.accT t t' false v)
    + plus (ofRat Kl * R.pw ((t' - R.wlo - R.off v.2 : Int) : ℝ) - R.accT t t' true v)
noncomputable def xi (ν : Sh) (a : Nat) (j : Bool) : ℝ := R.ip0 a (R.dh (ν j)) (R.dh (ν j))
/-- Bounds on the shifts: B², B₊², D, B₁² and the squares of scaled coordinates. -/
structure Norms (ν : Sh) (B2 Bp2 D B12 c1 c2 : Rat) : Prop where
  xi : ∀ a j, a < 32 → 0 ≤ R.xi ν a j ∧ R.xi ν a j ≤ ofRat B2
  sum : ∀ a, a < 32 → R.ip0 a (R.bv ν (1, 1)) (R.bv ν (1, 1)) ≤ ofRat Bp2
  diff : ∀ a, a < 32 → R.xi ν a false - R.xi ν a true ≤ ofRat D ∧ R.xi ν a true - R.xi ν a false ≤ ofRat D
  one : ∀ a j, a < 32 → R.p1.r2 * R.p1.ipb a (R.dh (ν j)).1 (R.dh (ν j)).1 ≤ ofRat B12
  coord : ∀ j i, (R.dh (ν j)).1 i * (R.dh (ν j)).1 i ≤ ofRat c1 ∧ (R.dh (ν j)).2 i * (R.dh (ν j)).2 i ≤ ofRat c2
/-- The inequalities that give Norms; b and b' bound the roots of capc cap1 and capc cap1'. -/
def NormsFit (B2 Bp2 D B12 c1 c2 : Rat) (b b' : Nat) : Prop :=
  let z := R.L / R.Lp ^ 2
  0 ≤ R.cap0 ∧ 0 ≤ R.cap0' ∧ 0 ≤ R.capp ∧ R.capc * R.cap1 ≤ b * b ∧ R.capc * R.cap1' ≤ b' * b' ∧
  2 * z * ((R.tau * R.cap0 + 2 * b : Int) : Rat) ≤ B2 ∧ 2 * z * (R.capp : Rat) ≤ Bp2 ∧ 8 * z * b ≤ D ∧
  R.p1.G * z * ((R.tau * R.cap0' + 2 * b' : Int) : Rat) ≤ B12 ∧
  (1 + R.p1.al) * R.p1.G * z * ((R.tau * R.eta) ^ 2 : Nat) ≤ c1 ∧ (1 + R.p2.al) * R.p2.G * z * ((R.tau * R.eta) ^ 2 : Nat) ≤ c2
instance (B2 Bp2 D B12 c1 c2 : Rat) (b b' : Nat) : Decidable (R.NormsFit B2 Bp2 D B12 c1 c2 b b') := by unfold NormsFit; infer_instance
end Row
def Part.Mgf (p : Part) (L γ : Rat) : Prop :=
  ∀ τ : ℝ, p.En (fun e => exp (τ * p.xi L e)) ≤ exp ((1 + ofRat γ) * p.r2 * (τ * τ) / 2)
/-- The exponent of term i of the binomial sum, with the weight σ on the squared norm. -/
noncomputable def quad (σ : ℝ) (x i : Nat) (u w z : ℝ) : ℝ :=
  σ * ((i : ℝ) * i * u + ((x - i : Nat) : ℝ) * (x - i : Nat) * w + (i : ℝ) * (x - i : Nat) * (z - u - w)) / 2 - ((i : ℝ) * u + ((x - i : Nat) : ℝ) * w) / 2
end Lighter
