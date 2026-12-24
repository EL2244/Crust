import Mathlib.LinearAlgebra.Lagrange
import Ml87.Glaze.Centred.Game.Statement.Relation
import Ml87.Glaze.Groups.Statement.Line
/-! # Glaze on finished coins: quorum, points, pads and the check

The counting and the algebra in Lemmas Z2, Z3 and Z4 (a) of proofs/glaze-finished-coins.md, each apart and for one value or one quartet. `U` is a fixed set of `T - 1` parties that holds the corrupt ones. Values live modulo the prime `P` of the scores.

**Given.** All parties read one pool, with one set for each pair of name and block, which is the agreement of Lemma Z2 (a) and the binding of names. Streams and keys are uniform, the sums that test the keys read no key (tosses and commitments are outside), a tag of an honest pair is true, and acts are atomic, lie in one order and are never lost.
**No game joins these claims.** Outside are the engine's program (Lemma Z1), the covered points to honest receivers, that no name serves twice, that no other step reads a point, Lemma Z3 (c), in Lemma Z4 (a) the case of a member that has made no check
share and the claims on view, list and name, Lemmas Z4 (b), (c) and Z5, adaptive choices of the network, row 152 and Theorem Z. The rows 151 and 153 stand in `Ml87/Glaze/Groups`, on pools of one set. -/
noncomputable section
namespace Glaze.Game.Finished
open Common Finset Classical Polynomial
variable {N : ℕ} {ν : Type}

/-! ## One reader -/
/-- `s_L = ⌈(|L| + T)/2⌉`. -/
def quorum (n T : ℕ) : ℕ := (n + T + 1) / 2
/-- **The quorum** is the least size at which two subsets of `L` share `T` parties. -/
def Quorum : Prop := (∀ (N T : ℕ) (L : Finset (Fin N)), 0 < T → T ≤ #L → (∀ A ⊆ L, ∀ B ⊆ L, quorum #L T ≤ #A → quorum #L T ≤ #B → T ≤ #(A ∩ B)) ∧
  ∃ A ⊆ L, ∃ B ⊆ L, #A = quorum #L T - 1 ∧ #B = #A ∧ #(A ∩ B) < T) ∧ quorum 25 17 = 21 ∧ quorum 21 17 = 19 ∧ quorum 19 13 = 16
/-- The acts of honest parties on one quartet, for a pair `p` of name and block. -/
inductive Act (N : ℕ) (ν : Type) | vote (i : Fin N) (p : ν) | take (i : Fin N) (p : ν)
def Act.who : Act N ν → Fin N | vote i _ | take i _ => i
/-- A pool: its form, makers, threshold, the size `s` that its tests read, the set of each pair, and the parties whose votes are free. -/
structure Pool (N : ℕ) (ν : Type) where (voted : Bool) (L : Finset (Fin N)) (T s : ℕ) (set : ν → Finset (Fin N)) (U : Finset (Fin N))
variable (P : Pool N ν)
/-- The tests of steps 1, 3, 5 and 6, after the acts `l`. A taker counts for itself, and it takes a quartet that it gave only under the pair `q` that got it, if `same q p` holds. -/
def Pool.Allows (same : ν → ν → Prop) (l : List (Act N ν)) : Act N ν → Prop
  | .vote i _ => P.voted ∧ i ∈ P.L ∧ ∀ a ∈ l, a.who ≠ i
  | .take i p => i ∈ P.set p ∧ P.set p ⊆ P.L ∧ if P.voted then (∀ a ∈ l, a.who = i → ∃ q, a = .vote i q ∧ same q p) ∧
      ∃ V ⊆ P.L, P.s ≤ #V ∧ ∀ v ∈ V, v ∈ P.U ∨ v = i ∨ .vote v p ∈ l else P.s ≤ #(P.set p) ∧ ∀ a ∈ l, a.who ≠ i
/-- The acts so far, the latest first. -/
inductive Pool.Runs (same : ν → ν → Prop) : List (Act N ν) → Prop
  | nil : Runs same [] | cons {a l} : Runs same l → a.who ∉ P.U → P.Allows same l a → Runs same (a :: l)
/-- All honest members of a set of `T` or more have taken the quartet under `p`. -/
def Pool.Full (l : List (Act N ν)) (p : ν) : Prop := P.T ≤ #(P.set p) ∧ ∀ j ∈ P.set p \ P.U, .take j p ∈ l
/-- **From Lemma Z3 (a).** In both forms at most one pair is ever full. -/
def OneReader : Prop := ∀ (N : ℕ) (ν : Type) (P : Pool N ν) l p q, #P.U < P.T → P.s = quorum #P.L P.T → P.Runs Eq l → P.Full l p → P.Full l q → p = q

/-! ## Points -/
/-- The point `x_j = j + 1`, and the Lagrange weight at 0 on `S`. -/
def spot (j : Fin N) : Score := j.val + 1
def weight (S : Finset (Fin N)) (j : Fin N) : Score := ∏ l ∈ S.erase j, spot l / (spot l - spot j)
/-- The value at `x_j` of the polynomial of degree at most `|A|` that is `a` at 0 and `r l` at the points of `A`. -/
def through (A : Finset (Fin N)) (a : Score) (r : Fin N → Score) (j : Fin N) : Score :=
  (Lagrange.interpolate (insertNone A) (·.elim 0 spot) (·.elim a r)).eval (spot j)
/-- **From Lemma Z2 (b) to (d).** A dealer with the share `a` has streams `r` at the `T - 1` members `A` after it. Its values on `U` are uniform, whatever `a` is. Each point is `β(x_j) a` plus a term that reads these values alone, for
`β = through U 1 0`. On a set of `T` or more, the weighted values of `β` outside `U` sum to 1. -/
def Points : Prop := ∀ N ≤ 25, ∀ A U : Finset (Fin N), #A = #U → (∀ a, (Common.unif (Fin N → Score)).map (fun r (u : U) => through A a r u) = Common.unif _) ∧
  (∀ a r j, through A a r j = through U 1 0 j * a + through U 0 (fun u => if u ∈ U then through A a r u else 0) j) ∧
  ∀ S : Finset (Fin N), #U < #S → ∑ j ∈ S \ U, weight S j * through U 1 0 j = 1
/-- The pad of `j` among the members `H`: the signed sum of the streams of its pairs. -/
def pad (H : Finset (Fin N)) (k : Fin N → Fin N → Score) (j : Fin N) : Score := ∑ l ∈ H with j < l, k j l - ∑ l ∈ H with l < j, k l j
/-- **From Lemma Z3 (b).** The pads inside `H` cancel, and those of all members but one are uniform and independent. -/
def Pads : Prop := ∀ (N : ℕ) (H : Finset (Fin N)), (∀ k, ∑ j ∈ H, pad H k j = 0) ∧ ∀ i ∈ H, (Common.unif (Fin N → Fin N → Score)).map (fun k (j : H.erase i) => pad H k j) = Common.unif _
/-- **From Lemmas Z2 (d) and Z3 (b), on shares.** Let the honest dealers `D` have the shares `a`, let `c` hold any points from the others, and `e` the known pads. The shares of the honest members of `S` sum to `∑ a` plus a term that reads only these
points, the other pads and the dealers' values on `U`. The padded shares of all members of a set but one are uniform, whatever values `v` lie under the pads. -/
def Shares : Prop := (∀ N ≤ 25, ∀ U S D : Finset (Fin N), #U < #S → ∀ A : Fin N → Finset (Fin N), (∀ i ∈ D, #(A i) = #U) → ∀ (a c e : Fin N → Score) (r k : Fin N → Fin N → Score),
    ∑ j ∈ S \ U, (weight S j * (∑ i ∈ D, through (A i) (a i) (r i) j + c j) + (pad (S \ U) k j + e j)) =
      ∑ i ∈ D, a i + ∑ j ∈ S \ U, (weight S j * (∑ i ∈ D, through U 0 (fun u => if u ∈ U then through (A i) (a i) (r i) u else 0) j + c j) + e j)) ∧
  ∀ (N : ℕ) (H : Finset (Fin N)), ∀ i ∈ H, ∀ v : Fin N → Score, (Common.unif (Fin N → Fin N → Score)).map (fun k (j : H.erase i) => v j + pad H k j) = Common.unif _

/-! ## The check -/
/-- **From Lemma Z4 (a), the count.** On plain values the terms of a check sum to `Δ_l s_j`. In a block of `G` quartets let each of `n` members hold a nonzero error `s` and sums `t` that read no key. Then all tests pass at some member with chance at most
`n P⁻⁴`. On each row a set has at most `N - T + 1` honest members beside `U`, and this count times the blocks of `2⁷²` attempts times `P⁻⁴` is under `2⁻¹⁰²`. -/
def Check : Prop := (∀ (Δ μ ℓ : Score) (lam E m : Fin 4 → Score), Δ * μ + ∑ p, lam p * (Δ * m p + (E p - m p) * Δ) - ℓ * Δ = Δ * (μ + ∑ p, lam p * E p - ℓ)) ∧
  (∀ (G n : ℕ) (s : Fin n → Fin G → Fin 4 → Score) (t : Fin n → Fin G → Fin 4 → Fin 4 → Score), (∀ i, s i ≠ 0) →
    (Common.unif (Fin G → Fin 4 → Score)).toOuterMeasure {Δ | ∃ i, ∀ g j l, Δ g l * s i g j = t i g j l} ≤ n / prime ^ 4) ∧
  ∀ row ∈ Joined.lines, (∀ S U : Finset (Fin row.N), #U = row.T - 1 → #(S \ U) ≤ row.m) ∧ (2 ^ 72 * row.m / row.K / prime ^ 4 : ℚ) ≤ 2⁻¹ ^ 102

end Glaze.Game.Finished
