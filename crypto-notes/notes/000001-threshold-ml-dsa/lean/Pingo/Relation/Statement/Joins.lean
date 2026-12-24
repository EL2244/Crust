import Pingo.Relation.Statement.Sound
import Pingo.Folding.Statement.Fold
import Pingo.Coin.Statement.Lack

/-! # Pingo: how the relation meets the folding, the shells and the window

* `Folds`: the equations with `X`, `Y` and `Z` are a system as the folding reads it, and this system holds exactly if the equations
  do. At the integers modulo the prime this is the premise `HoldsMod` of soundness. The chance that a false system passes the
  check, `Q_h (2⁻²⁵³ + 2⁻³⁸⁴)` in `proofs/pingo.md`, belongs to the claims on the folding.
* `Quantiles`: the premise `Ceilings` holds at the true ends `q_l` of the shells, and at `H_l/2¹²`.
* `Formula`: the allowed scores, and their least and largest member, in closed form. So a program on integers computes them from
  the early values, the challenge, the matrix and the shift.
* `Total` and `Windowed`: the proofs of all cheaters give the integer total that the test of the window asks for. -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores

/-- A vector of 512 places as a sequence. -/
def seq {R : Type} [Zero R] (x : Fin 512 → R) (i : ℕ) : R := if h : i < 512 then x ⟨i, h⟩ else 0

/-- The claim for a list of 37 weights in the order of the equations. The folding's `claimOf` and the protocol's `claim` unfold to the
same term. -/
def triple {R : Type} [CommRing R] (r : Row) (P : Public) (s : Shared R) (last : R) (w : Fin 37 → R) : Folding.Triple R :=
  let γ (ρ : Rule) := w (.ofNat _ ρ.index)
  ⟨seq (X P s last), seq (Y P s γ), Z r P s γ⟩

/-- **The relation is a system of 37 equations for nine levels of folding.** -/
def Folds : Prop := ∀ (R : Type) [CommRing R] (r : Row) (P : Public) (s : Shared R) (last : R) (μ : Fin 9 → R × R),
  ∃ E : Folding.System R 37 9, E.claim = triple r P s last ∧ E.mask = μ ∧ (E.Holds ↔ Holds r P s)

/-- **The printed ends are the ends of the shells**, rounded up, and they also serve for themselves. -/
def Quantiles : Prop := Ceilings (reach 257) ∧ Ceilings fun l => ends l / 2 ^ 12

/-- The largest size of a gap, `⌊√(Θ² + 2⁹⁶)⌋`. -/
def slack (r : Row) : ℤ := Int.sqrt (r.theta ^ 2 + rest)

/-- The product `ψ = ⟨k, Õ a⟩` that the early values, the challenge and the matrix fix. -/
def Early.product (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (x : Early) : ℤ :=
  ∑ i, keyOf r c x.kappa i * ∑ t, M i t * x.a t

/-- **The allowed scores in closed form.** Let `H` be the end of the highest shell that the rank allows. A score `n` is allowed exactly
if the early values are proper and `2⁶³ n + half + ϱ ψ` is at most the slack in size for an integer `ϱ` in `[0, H]`. The least and
the largest allowed score come from `ϱ = 0` or `ϱ = H`, by the sign of `ψ`. -/
def Formula : Prop := ∀ (r : Row) (c : Fin 256 → ℤ) (M : Fin 257 → Fin 257 → ℤ) (σ : ℤ) (x : Early), Tuned r →
  let H : ℤ := ends (x.top σ)
  let ψ := x.product r c M
  (∀ n, n ∈ allowed r c M σ (some x) ↔ x.Proper r c ∧ ∃ ϱ, 0 ≤ ϱ ∧ ϱ ≤ H ∧ |2 ^ 63 * n + r.half + ϱ * ψ| ≤ slack r) ∧
  (x.Proper r c → least r c M σ (some x) = (-((slack r + r.half + H * max ψ 0) / 2 ^ 63) : ℤ) ∧
    largest r c M σ (some x) = ((slack r - r.half + H * max (-ψ) 0) / 2 ^ 63 : ℤ)) ∧
  (¬x.Proper r c → least r c M σ (some x) = ⊤ ∧ largest r c M σ (some x) = ⊥)

/-- The proofs of one attempt, for a common challenge: for each signer its matrix, shift and sent score, the bits and pieces
of its masks, and its masked values. -/
structure Proofs (r : Row) where
  c : Fin 256 → ℤ
  matrix : Fin r.T → Fin 257 → Fin 257 → ℤ
  shift : Fin r.T → ℤ
  sent : Fin r.T → Score
  bits : Fin r.T → Fin 13 → Sets r.T r.f → Bool
  pieces : Fin r.T → Shared (Sets r.T r.f → ℤ)
  masked : Fin r.T → Sent

namespace Proofs
variable {r : Row} (A : Proofs r) (j : Fin r.T)

/-- The public values of the proof of `j`. -/
def pub : Public := ⟨A.c, A.matrix j, A.shift j, A.sent j⟩

/-- The mask `ρ_j` of its score. -/
def rho : Score := mask j (A.bits j)

/-- Its early values. -/
def early : Option Early := some (values j (A.pieces j) (A.masked j)).early

/-- Its proof meets the premises of soundness. -/
def Passes : Prop := (A.pub j).Ranged ∧ (A.pieces j).Pieces j (A.bits j) ∧ (A.masked j).Lengths r ∧
  HoldsMod r (A.pub j) (values j (A.pieces j) (A.masked j))
end Proofs

/-- **The cheaters' total.** If the proofs of all signers in `C` meet the premises of soundness, their sent scores and masks sum
modulo `2¹³` to an integer between the sums of the least and of the largest allowed scores, and so in `[m⁻, m⁺]`. -/
def Total : Prop := ∀ (r : Row) (A : Proofs r) (C : Finset (Fin r.T)), Tuned r → (∀ j ∈ C, A.Passes j) →
  ∃ n : ℤ, ∑ j ∈ C, (A.sent j + A.rho j) = (n : Score) ∧
    ∑ j ∈ C, least r A.c (A.matrix j) (A.shift j) (A.early j) ≤ n ∧
    n ≤ ∑ j ∈ C, largest r A.c (A.matrix j) (A.shift j) (A.early j) ∧
    ∀ q (O : Fin r.T → Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257), Ceilings q → (∀ j ∈ C, Near near (A.matrix j) (O j)) →
      ∑ j ∈ C, minus r q A.c (O j) (A.shift j) (A.early j) ≤ n ∧ n ≤ ∑ j ∈ C, plus r q A.c (O j) (A.shift j) (A.early j)

/-- **The window on proved scores.** Let the honest members `H` of the active signers `S` show their scores `n`, let the proofs of the
others meet the premises of soundness, and let `bottom` and `top` bound the totals that these others are allowed, within 7.3 nats
of minus the honest total. Let the test of the window read the true value `d`, the coin plus the masks from the bits that the
proofs sum. If it passes, the chain of the coin has a zero, the tested value is the coin plus the honest total plus an integer in
`[bottom, top]`, and the coin plus the honest total lies in `[v₀ - top, v₁ - bottom)`. -/
def Windowed : Prop := ∀ (r : Row) (A : Proofs r) (S H : Finset (Fin r.T)) (b : CoinBits r.nE) (n : Fin r.T → ℤ)
  (top bottom : ℤ), r.Values → r.Sizes → H ⊆ S → (∀ i ∈ H, A.sent i = shown (n i) (A.rho i)) → (∀ j ∈ S \ H, A.Passes j) →
  (bottom : WithTop ℤ) ≤ ∑ j ∈ S \ H, least r A.c (A.matrix j) (A.shift j) (A.early j) →
  ∑ j ∈ S \ H, largest r A.c (A.matrix j) (A.shift j) (A.early j) ≤ (top : WithBot ℤ) →
  (|∑ i ∈ H, n i + top| : ℤ) * delta ≤ 7.3 → (|∑ i ∈ H, n i + bottom| : ℤ) * delta ≤ 7.3 →
  r.InWindow (total (masked (r.coin b) S A.rho) S A.sent) →
  ones b.2 < r.nE ∧ (∃ m, bottom ≤ m ∧ m ≤ top ∧
    ((total (masked (r.coin b) S A.rho) S A.sent).val : ℤ) = r.coin b + ∑ i ∈ H, n i + m) ∧
  r.v0 - top ≤ ∑ i ∈ H, n i + r.coin b ∧ ∑ i ∈ H, n i + r.coin b < r.v1 - bottom

end Pingo.Relation
