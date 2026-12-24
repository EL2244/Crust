import LowerBounds.Reject.Masked.Statement
/-! # Joint tests under masks at 17 of 25: the counts

The model is that of `LowerBounds.Reject.Masked`, for a sharing among 25 parties in which every set of 17 signs. Each of the
coalitions of 16 parties lacks a direction `ψ_J` of the hidden vectors. Each signer set has its own data, challenges and
test, and one key serves all. The commitment is opened, so a pass shows the sum on eleven polynomials of 256
coefficients, at the reference widths 124,000 and 24,500. The two deviations of the hidden vectors form a hard pair, and
the proof is key-free with error `2^-64` for each pass, against all coalitions of 16.

* `AnySharing`: some set takes at least 27 attempts for a pass.
* `BestSharing`: on the sharing of least factor, every set takes at least 43.

Independent key parts take at least 15 at 17 of 17 (`LowerBounds.Reject.Checked`). The count for all sharings binds one set: a
sharing may favour a set, which then signs at the price of independent parts (shown with other sets that never
pass). The first count is proved from
`LowerBounds.Reject.Masked.Sharp` and the first level, and the second from the first level alone.

The witnesses in which all sets pass give no figure, so they do not show how near the counts lie to a real test.

**What lies outside.** The limits of `LowerBounds.Reject.Masked` hold here too. The proof must cover every coalition of 16, so a
design for 17 of 25 that allows fewer corrupt parties, such as 8, is outside. If the commitment stays hidden, only the five
polynomials on `s₁` show, the shift is far shorter and the bound says next to nothing. The widths are a premise, and the
claims take them exactly. Narrower nonces raise the shift, and are not stated. Wider ones lower the counts, to about 18 and 26 at a shift of
0.86 times the length (estimated outside Lean). The hardness of the pair is an estimate and a heuristic. -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Finset
open LowerBounds.Reject.Gauss (width65 Hard)
open scoped ENNReal

/-- The sets of `k` among `N` parties. -/
abbrev Sets (N k : ℕ) := {J : Finset (Fin N) // #J = k}

variable {N T M : ℕ} {D : Type} [MeasurableSpace D]

/-- The signers of `S`, numbered in their order, that the coalition `J` misses. -/
def miss (S : Sets N T) (J : Sets N (T - 1)) : Finset (Fin T) := {h | S.1.orderEmbOfFin S.2 h ∉ J.1}

/-- A sharing of the key `E a`, as the bound reads it: each coalition has `⟨a, ψ_J⟩ = 1` and `‖ψ_J‖ ≤ 1`. So the part of the
key that `J` lacks has `1 / ‖ψ_J‖ ≥ 1` times the deviations of a hidden vector, and a hard pair of the latter makes it
hard. -/
def Sharing (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) : Prop := ∀ J, a ⬝ᵥ ψ J = 1 ∧ ψ J ⬝ᵥ ψ J ≤ 1

/-- The set `S` signs in the model, with the key `E a`, challenge matrices with the length and stretch of weight 49 (a class
that holds ML-DSA-65's challenges), the reference widths, deviations `ρ₁` on the
five polynomials for `s₁` and `ρ₂` on the six for `s₂`, and a key-free proof of error `2^-64` against all coalitions. -/
def Signs (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ) (S : Sets N T) (P : Model T 11 256 M D) : Prop :=
  P.Ok 49 ∧ P.key = a ∧ P.width = width65 ∧ (∀ r, P.spread r = if r.val < 5 then ρ₁ else ρ₂) ∧
    KeyFree P (miss S) ψ (1 / 2 ^ 64)

/-- The even split, seen by the coalitions: for signer `i` of the set `S`, the entry at `J` is 0 if `J` holds `i`, and else one
over the number of signers that `J` misses. -/
def even (S : Sets N T) (i : Fin N) (J : Sets N (T - 1)) : ℝ := if i ∈ J.1 then 0 else 1 / #(S.1 \ J.1)

/-- *The sharing of least factor.* Its vectors have length 1, and the square of their Gram matrix is a multiple of the sum
of `x xᵀ` over the vectors `x` of the even split. So on each eigenspace of the Johnson graph the Gram matrix has an
eigenvalue in proportion to the length of the projection of `x` over the root of the dimension. That this
sharing has the least factor is shown in the proof of Theorem B1 of `proofs/rime-variants.md`. -/
def Best (ψ : Sets N (T - 1) → Fin M → ℝ) : Prop :=
  (∀ J, ψ J ⬝ᵥ ψ J = 1) ∧ ∃ c : ℝ, ∀ J J', ∑ J'', (ψ J ⬝ᵥ ψ J'') * (ψ J'' ⬝ᵥ ψ J') =
    c * ∑ S : Sets N T, ∑ i ∈ S.1, even S i J * even S i J'

/-- **All sharings.** If every set of 17 among 25 signs, some set passes with chance at most 1/27. -/
def AnySharing : Prop :=
  ∀ (M : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ)
    (P : Sets 25 17 → Model 17 11 256 M D), Sharing a ψ → 0 < ρ₁ → 0 < ρ₂ → Hard ρ₂ ρ₁ →
    (∀ S, Signs a ψ ρ₁ ρ₂ S (P S)) → ∃ S, (P S).pass ≤ 1 / 27

/-- **The best sharing.** Each set of 17 that signs passes with chance at most 1/43. -/
def BestSharing : Prop :=
  ∀ (M : ℕ) (D : Type) [MeasurableSpace D] (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (ρ₁ ρ₂ : ℝ)
    (S : Sets 25 17) (P : Model 17 11 256 M D), Sharing a ψ → Best ψ → 0 < ρ₁ → 0 < ρ₂ → Hard ρ₂ ρ₁ →
    Signs a ψ ρ₁ ρ₂ S P → P.pass ≤ 1 / 43

end LowerBounds.Reject.Masked.Counts
