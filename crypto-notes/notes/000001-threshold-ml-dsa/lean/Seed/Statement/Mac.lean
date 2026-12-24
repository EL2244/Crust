import Seed.Statement.Prob
/-! # The one-time MAC: universal families and Hankel matrices

A vote's pad x is bound by the check value r + mac g x, where the mask r hides the pad and the coin g was unknown when
pad and mask were fixed. All that the proofs need of mac is linearity in x and the bound below. -/
noncomputable section
namespace Seed
variable {F : Type} [Field F]

/-- For each nonzero d and each y, at most a share ε of the coins g sends d to y. -/
def Universal {G U W : Type} [Fintype G] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
    (mac : G → U →ₗ[F] W) (ε : ℝ) : Prop := ∀ d y, d ≠ 0 → share (fun g => mac g d = y) ≤ ε

/-- The Hankel matrix of g, with w rows, applied to x: row i is the sum of g (i + j) x j. Places past the end of g
read as zero, and none is read when w + m ≤ c + 1. -/
def hankel (w : ℕ) {c m : ℕ} (g : Fin c → F) : (Fin m → F) →ₗ[F] (Fin w → F) where
  toFun x i := ∑ j : Fin m, (if h : i.val + j.val < c then g ⟨_, h⟩ else 0) * x j
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext i; simp [Finset.mul_sum, mul_left_comm]

/-- Hankel matrices are exactly universal: a nonzero vector goes to a uniform one. -/
def HankelUniversal (F : Type) [Field F] [Fintype F] : Prop := ∀ w c m : ℕ, w + m ≤ c + 1 →
  ∀ (d : Fin m → F) (y : Fin w → F), d ≠ 0 → share (fun g : Fin c → F => hankel w g d = y) = 1 / Fintype.card F ^ w
end Seed
