import Pingo.Relation.Statement.Entries
import Pingo.Scores.Statement.Shells

/-! # Pingo: the 37 equations, and their weighted sum as one inner product

A proof for an attempt reads four public values: the challenge `c`, the integer matrix `Õ` and the shift `σ` of the toss, and
the score `o` that the prover sent. The relation has 37 equations of degree 2 in the shared values. For weights `γ`, their
weighted sum is one claim `⟨X, Y⟩ = Z`, where `X` and `Y` have 437 places, filled with zeros to 512, and `X`, `Y` and `Z` are affine
in the shared values. So the prover evaluates them on its values, and each checker evaluates the same formulas on its
points.

All definitions are over any commutative ring: the integers for the meaning of the relation, and the integers modulo
`2^255 - 19` for the check. They read the constants `B̃`, half and `Θ` of a row as given numbers, and the claims of this file
hold for all values of them. -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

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

/-- The place of an equation in the order of the weights. -/
def Rule.index : Rule → ℕ
  | r1 => 0 | r3 => 1 | r4 => 2 | r5 => 3 | r6 => 4 | r7 => 5 | r8 => 6 | r9 => 7
  | r2 l => 8 + l
  | r10 l => 24 + l

/-- The sign with which an equation enters the weighted sum. -/
def Rule.sign : Rule → ℤ
  | r1 | r5 | r7 | r8 | r9 => -1
  | r3 | r4 | r6 | r2 _ | r10 _ => 1

variable {R : Type} [CommRing R]

/-- The self-adjoint element of `R[X]/(X^256 + 1)` with the given coefficients 0 to 127: coefficient `256 - t` is the negative
of coefficient `t`, and coefficient 128 is zero. -/
def whole (κ : Fin 128 → R) (m : Fin 256) : R :=
  if h : m.val < 128 then κ ⟨m, h⟩ else if h' : 128 < m.val then -κ ⟨256 - m, by omega⟩ else 0

/-- The product `c x` modulo `X^256 + 1`, for `c` with integer coefficients. -/
def spin (c : Fin 256 → ℤ) (x : Fin 256 → R) (k : Fin 256) : R :=
  ∑ e, ((if e ≤ k then c (k - e) else -c (k - e) : ℤ) : R) * x e

/-- The adjoint `c* = c(X⁻¹)`. -/
def adjoint (c : Fin 256 → ℤ) (m : Fin 256) : ℤ := if m = 0 then c 0 else -c (-m)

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

/-- `f = c* c κ`. -/
def form : Fin 256 → R := spin (adjoint P.c) (s.kc P)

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

/-- The residue of an equation, which is zero if the equation holds. -/
def residue (ρ : Rule) : R := left r P s ρ - right r P s ρ

/-- All 37 equations hold. -/
def Holds : Prop := ∀ ρ, left r P s ρ = right r P s ρ

/-- The 437 places of `X`. The last one holds the field value `x⋆` that the prover knows. -/
def xs (last : R) : List R :=
  List.ofFn s.a ++ List.ofFn s.kappa ++ [s.later .pad] ++
  List.ofFn (fun j => s.later (.root1 j)) ++ List.ofFn (fun j => s.later (.root3 j)) ++
  List.ofFn (fun j => s.later (.root4 j)) ++ List.ofFn (fun j => s.later (.root5 j)) ++
  List.ofFn (fun j => s.later (.root6 j)) ++ [s.later .gap, s.later .y1, s.later .y2] ++
  List.ofFn s.e ++ List.ofFn s.beta ++ [s.rank P, s.later .radius, last]

variable (γ : Rule → R)

/-- The 437 places of `Y`, for the weights `γ`. -/
def ys : List R :=
  List.ofFn (fun t => 4 * γ .r1 * s.a t + γ .r7 * ∑ i, P.matrix i t * s.key P i) ++
  List.ofFn (fun t : Fin 128 => 4 * (γ .r5 + γ .r6) * ((if t = 0 then 1 else 2) * s.form P (t.castLE (by omega)))) ++
  [4 * (γ .r5 + γ .r6) * s.later .pad] ++
  List.ofFn (fun j => γ .r1 * s.later (.root1 j)) ++ List.ofFn (fun j => -γ .r3 * s.later (.root3 j)) ++
  List.ofFn (fun j => -γ .r4 * s.later (.root4 j)) ++ List.ofFn (fun j => γ .r5 * s.later (.root5 j)) ++
  List.ofFn (fun j => -γ .r6 * s.later (.root6 j)) ++
  [γ .r9 * s.later .gap, γ .r9 * s.later .y1, γ .r9 * s.later .y2] ++
  List.ofFn (fun l => γ (.r2 l) * s.e l) ++ List.ofFn (fun l => γ (.r10 l) * s.beta l) ++
  [4 * γ .r3 * (s.lastRank - s.rank P), 4 * γ .r4 * (s.lastRadius - s.later .radius) + γ .r8 * s.later .product, 0]

/-- `X`, filled with zeros to 512 places. -/
def X (last : R) (p : Fin 512) : R := (xs P s last).getD p 0

/-- `Y`, filled with zeros to 512 places. -/
def Y (p : Fin 512) : R := (ys P s γ).getD p 0

/-- `Z`. -/
def Z : R :=
  γ .r1 * (4 * 8200 ^ 2 + 1) - γ .r3 - γ .r4 + γ .r5 * (4 * r.Bt ^ 2 + 1) + γ .r6 * (4 * r.Bt ^ 2 - 8 * s.later .pad - 1) +
  γ .r7 * s.later .product + γ .r8 * (s.later .gap - 2 ^ 63 * s.score P - r.half) + γ .r9 * (r.theta ^ 2 - s.later .z) +
  ∑ l, γ (.r2 l) * s.e l + ∑ l, γ (.r10 l) * s.beta l

/-- **The counts.** There are 37 equations, with the places 0 to 36 in the order of the weights, and `X` and `Y` have 437 places
in use. -/
def Counts : Prop := Set.BijOn Rule.index Set.univ (Set.Iio 37) ∧ Fintype.card Rule = 37 ∧
  ∀ (R : Type) [CommRing R] (P : Public) (s : Shared R) (γ : Rule → R) (last : R),
    (xs P s last).length = 437 ∧ (ys P s γ).length = 437

/-- **The norm of `κ c` is an inner product with `κ`:** `‖κ c‖² = κ₀ f₀ + 2 Σ_(t ≥ 1) κ_t f_t`. -/
def Norm : Prop := ∀ (R : Type) [CommRing R] (P : Public) (s : Shared R),
  ∑ k, s.kc P k ^ 2 = ∑ t : Fin 128, s.kappa t * ((if t = 0 then 1 else 2) * s.form P (t.castLE (by omega)))

/-- **The batch.** `⟨X, Y⟩ - Z` is the sum of the residues, each times its weight and its sign, which is 1 or -1. -/
def Batch : Prop := (∀ ρ : Rule, ρ.sign = 1 ∨ ρ.sign = -1) ∧
  ∀ (R : Type) [CommRing R] (r : Row) (P : Public) (s : Shared R) (γ : Rule → R) (last : R),
    ∑ p, X P s last p * Y P s γ p - Z r P s γ = ∑ ρ, γ ρ * (ρ.sign * residue r P s ρ)

/-- **The last place.** The value `x⋆` stands at place 436 of `X` and nowhere else, and `Y` is zero there. -/
def LastPlace : Prop := ∀ (R : Type) [CommRing R] (P : Public) (s : Shared R) (γ : Rule → R) (last : R),
  X P s last = X P s 0 + Pi.single 436 last ∧ X P s last 436 = last ∧ Y P s γ 436 = 0

/-- **Ring maps.** The sides of the equations, `X`, `Y` and `Z` commute with every map of rings, and so does the step from sent
values to shared values. -/
def Maps : Prop := ∀ (R R' : Type) [CommRing R] [CommRing R'] (φ : R →+* R') (r : Row) (P : Public) (s : Shared R)
  (γ : Rule → R) (last : R),
  (∀ ρ, left r P (s.map φ) ρ = φ (left r P s ρ) ∧ right r P (s.map φ) ρ = φ (right r P s ρ)) ∧
  (s.map φ).score P = φ (s.score P) ∧
  (∀ p, X P (s.map φ) (φ last) p = φ (X P s last p) ∧ Y P (s.map φ) (φ ∘ γ) p = φ (Y P s γ p)) ∧
  Z r P (s.map φ) (φ ∘ γ) = φ (Z r P s γ) ∧ ∀ v : Sent, v.unmasked (s.map φ) = (v.unmasked s).map φ

/-- **`X`, `Y` and `Z` are affine in the shared values.** Take weights in a ring `K`, and a `K`-submodule `A` of a `K`-algebra that holds
1. If all shared values and `x⋆` lie in `A`, then so do all places of `X` and `Y`, and `Z`. (For the polynomials of degree at most 1
in the shared values as unknowns, this says that each place is such a polynomial.) -/
def Affine : Prop := ∀ (K R : Type) [CommRing K] [CommRing R] [Algebra K R] (A : Submodule K R) (r : Row) (P : Public)
  (s : Shared R) (γ : Rule → K) (last : R), 1 ∈ A → s.All (· ∈ A) → last ∈ A →
  (∀ p, X P s last p ∈ A ∧ Y P s (algebraMap K R ∘ γ) p ∈ A) ∧ Z r P s (algebraMap K R ∘ γ) ∈ A

/-- **Points of the shared values give points of the claim.** If the signers in `S` hold points of degree `d` of all shared
values and of `x⋆`, then the same formulas on their points give points of degree `d` of each place of `X` and `Y`, and of `Z`. -/
def Carries : Prop := ∀ (T : ℕ) (F : Type) [Field F] (π : Places T F) (S : Finset (Fin T)) (d : ℕ) (r : Row) (P : Public)
  (y : Fin T → Shared F) (s : Shared F) (γ : Rule → F) (ly : Fin T → F) (last : F),
  Shared.Shares π S d y s → π.Shares S d ly last →
  (∀ p, π.Shares S d (fun j => X P (y j) (ly j) p) (X P s last p) ∧ π.Shares S d (fun j => Y P (y j) γ p) (Y P s γ p)) ∧
  π.Shares S d (fun j => Z r P (y j) γ) (Z r P s γ)

end Pingo.Relation
