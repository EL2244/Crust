import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Ml87.Glaze.Pingo.Relation.Proof.SoundSpec
import Ml87.Pingo.Statement.Base.Coin
import Ml87.Pingo.Statement.Base.Scores
-- A copy of parts of `Pingo.Relation.Statement.Entries`, `Equations` and `Sound`, with no constant changed.
/-! # The relation on a score, and the scores that a cheater can prove -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores
open scoped RealInnerProductSpace
/-- The 258 entries of a leaf, which a signer fixes before the toss: the direction `a` and the integer `u`. -/
inductive Leaf
  | dir (t : Fin 257)
  | u
  deriving DecidableEq, Fintype
/-- The 53 later entries: the wrap `w`, the shell bits `e₁, …, e₁₅` (the bit `e_(l+1)` is `shell l`), the radius, the pad,
the product `ψ`, the gap `η`, the halves `t_l`, the carry `w'`, the roots for (R1), (R3), (R4), (R5) and (R6), and
`y₁`, `y₂`, `z` for (R9). -/
inductive Later
  | wrap
  | shell (l : Fin 15)
  | radius
  | pad
  | product
  | gap
  | half (l : Fin 13)
  | carry
  | root1 (j : Fin 3)
  | root3 (j : Fin 4)
  | root4 (j : Fin 3)
  | root5 (j : Fin 3)
  | root6 (j : Fin 3)
  | y1
  | y2
  | z
  deriving DecidableEq, Fintype
/-- The shared values of one proof: the coefficients 0 to 127 of `κ`, the entries, and the sums `s_l` of the bits behind
the mask of the score. The prover holds them as integers, and a checker holds its points in the field. The same shape
serves for masks and for their pieces, where the last field still holds the bit sums or their bits. -/
@[ext] structure Shared (R : Type) where
  kappa : Fin 128 → R
  leaf : Leaf → R
  later : Later → R
  sums : Fin 13 → R

/-! ## The 37 equations -/
section Equations
/-- The public values of one proof. -/
structure Public where
  /-- The challenge `c`. -/
  c : Fin 256 → ℤ
  /-- The matrix `Õ`, by row and column. -/
  matrix : Fin 257 → Fin 257 → ℤ
  /-- The shift `σ` of the rank. -/
  shift : ℤ
  /-- The score `o` that the prover sent. -/
  sent : Score
/-- The equations: (R1), (R3) to (R9), then (R2) for `e₀, …, e₁₅` and (R10) for `β₀, …, β₁₂`. -/
inductive Rule
  | r1 | r3 | r4 | r5 | r6 | r7 | r8 | r9
  | r2 (l : Fin 16)
  | r10 (l : Fin 13)
  deriving DecidableEq, Fintype
variable {R : Type} [CommRing R]
/-- The product `c x` modulo `X^256 + 1`, for `c` with integer coefficients. -/
def spin (c : Fin 256 → ℤ) (x : Fin 256 → R) (k : Fin 256) : R :=
  ∑ e, ((if e ≤ k then c (k - e) else -c (k - e) : ℤ) : R) * x e
namespace Shared
variable (s : Shared R) (P : Public)
/-- The direction `a`. -/
def a (t : Fin 257) : R := s.leaf (.dir t)
/-- The shell bits, with `e₀ = 1 - Σ_(l ≥ 1) e_l`. -/
def e : Fin 16 → R := Fin.cons (1 - ∑ l, s.later (.shell l)) fun l => s.later (.shell l)
/-- The rank `r = u + σ - M w`. -/
def rank : R := s.leaf .u + P.shift - 2 ^ 32 * s.later .wrap
/-- `κ c`. -/
def kc : Fin 256 → R := spin P.c (whole s.kappa)
/-- `k = (κ c, pad)`. -/
def key : Fin 257 → R := Fin.snoc (α := fun _ => R) (s.kc P) (s.later .pad)
/-- `β_l = s_l - 2 t_l`. -/
def beta (l : Fin 13) : R := s.sums l - 2 * s.later (.half l)
/-- The proved score `n = o + Σ 2^l β_l - 2¹³ w'`. -/
def score : R := P.sent.val + ∑ l : Fin 13, 2 ^ l.val * s.beta l - 2 ^ 13 * s.later .carry
/-- `Σ e_l (M p_l - 1)`, the largest rank that the named shell admits. -/
def lastRank : R := ∑ l : Fin 16, s.e l * (start l - 1)
/-- `Σ e_l H_l`, the end of the named shell. -/
def lastRadius : R := ∑ l : Fin 16, s.e l * ends l
end Shared
variable (r : Row) (P : Public) (s : Shared R)
/-- The left side of each equation. A range `x ≥ 0` is written as `4 x + 1`, against a sum of squares on the right. -/
def left : Rule → R
  | .r1 => 4 * (8200 ^ 2 - ∑ t, s.a t ^ 2) + 1
  | .r3 => 4 * (s.rank P * (s.lastRank - s.rank P)) + 1
  | .r4 => 4 * (s.later .radius * (s.lastRadius - s.later .radius)) + 1
  | .r5 => 4 * (r.Bt ^ 2 - ∑ i, s.key P i ^ 2) + 1
  | .r6 => 4 * (2 * s.later .pad - r.Bt ^ 2 + ∑ i, s.key P i ^ 2) + 1
  | .r7 => s.later .product
  | .r8 => s.later .gap
  | .r9 => r.theta ^ 2 - s.later .gap ^ 2
  | .r2 l => s.e l ^ 2
  | .r10 l => s.beta l ^ 2
/-- The right side of each equation. -/
def right : Rule → R
  | .r1 => ∑ j, s.later (.root1 j) ^ 2
  | .r3 => ∑ j, s.later (.root3 j) ^ 2
  | .r4 => ∑ j, s.later (.root4 j) ^ 2
  | .r5 => ∑ j, s.later (.root5 j) ^ 2
  | .r6 => ∑ j, s.later (.root6 j) ^ 2
  | .r7 => ∑ i, s.key P i * ∑ t, P.matrix i t * s.a t
  | .r8 => 2 ^ 63 * s.score P + r.half + s.later .radius * s.later .product
  | .r9 => s.later .y1 ^ 2 + s.later .y2 ^ 2 + s.later .z
  | .r2 l => s.e l
  | .r10 l => s.beta l
/-- All 37 equations hold. -/
def Holds : Prop := ∀ ρ, left r P s ρ = right r P s ρ
end Equations

/-! ## What the equations allow -/
/-- `B = B̃/ϖ`, the deviation that the relation reads. -/
def dev (r : Row) : ℝ := r.Bt / varpi
/-- `μ₀ = δ + 0.0236 B + 10⁻⁵`. -/
def mu (r : Row) : ℝ := delta + 0.0236 * dev r + 1 / 10 ^ 5
/-- `2⁻²⁴ Õ` lies within `ε` of `O` in operator norm. -/
def Near (ε : ℝ) (M : Fin 257 → Fin 257 → ℤ) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) : Prop :=
  ∀ v : Glaze.Vec 257, ‖(WithLp.toLp 2 fun i => ∑ t, (M i t : ℝ) / 2 ^ 24 * v t) - O v‖ ≤ ε * ‖v‖
/-- The distance that the margin of `μ₀` covers. -/
def near : ℝ := 3 / 10 ^ 5
/-- The bound on `z` that its length gives, up to 19 signers. -/
def rest : ℤ := 2 ^ 96
/-- The values `(κ, a, u)` that a signer fixes before the toss. -/
@[ext] structure Early where
  kappa : Fin 128 → ℤ
  leaf : Leaf → ℤ
/-- The early part of the shared values. -/
def Shared.early (s : Shared ℤ) : Early := ⟨s.kappa, s.leaf⟩
section Scores
variable (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ)
/-- The integer scores that the equations allow, with `z` in its range, over all later entries, bit sums and sent scores. If
the early values are missing, no score is allowed. -/
def allowed (x : Option Early) : Set ℤ :=
  {n | ∃ (s : Shared ℤ) (o : Score), x = some s.early ∧ Holds r ⟨c, M, σ, o⟩ s ∧ |s.later .z| ≤ rest ∧
    s.score ⟨c, M, σ, o⟩ = n}
end Scores
/-- `m⁺` of one cheater, from its numbers `ν`, `q` and `ω`. -/
def upper (B μ ν q ω : ℝ) : ℤ := ⌊(-B ^ 2 / 2 + μ + ν * B * q * max ω 0) / delta⌋
/-- `m⁻` of one cheater. -/
def lower (B μ ν q ω : ℝ) : ℤ := -⌊(B ^ 2 / 2 + μ + ν * B * q * max (-ω) 0) / delta⌋
end Pingo.Relation
