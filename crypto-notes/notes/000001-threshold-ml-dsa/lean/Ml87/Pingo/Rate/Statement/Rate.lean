import Ml87.Pingo.Statement.Ramp
import Ml87.Pingo.Rate.Statement.Shape
/-! # How often a dealt key passes the key check, and parts (a) to (c) with this number

In `Ml87/Pingo/Statement` the rule for `κ` is free and `R`, the inverse of the chance that one deal passes, has no bound. Here the dealer derives `κ` by the program Shape and deals until each part of each listed set
passes. `R` is then at most a listed number on 26 of the 28 rows: the 17 on a ramp, and the nine on lists of stock pieces. The claims that end in `Rated` are parts (a) to (c) with this number and no premise on the rate.

**Limits.** Those of `Statement/Shape` and of `Ml87/Pingo/Statement`: the ideal game on attempts with a random oracle, a uniform matrix and a classical adversary, one dealer who draws exactly, static corruption, at most
`2⁷²` attempts, on listed sets only, and no count of running time. The factor prices the new deals of an honest dealer, which are free, and not the choice among
key generations that `R` counts in proofs/pingo.md. The dealer tests the
key check alone, so one who also tests ranges or refuses a failed draw, as (K1) of specs/pingo.md and (V5) of proofs/pingo-keys.md do, has no number here. The
two rows on coverings keep a free `R`, since their rests read the permutations. On lists the rests lie on
the grid of step 1/6, which serves pieces with one, two or three active holders.

**Where the bounds are under 1.** At `2⁷²` attempts and `2⁶⁴` releases this holds on each row for a sum of advantages under 0.47 on lists, 0.53 in part (c) (0.16 on the narrow key), and `2^(-9.3)`, `2^(-1.5)` and `2^(-0.7)` in part (b) on the keys of 61, 10 and
1 bit. Part (b) is void on the eight rows of the rebalanced and the narrow key (computed). The advantages are those of the written solvers, whose forger makes up to just above `q + 2⁹⁶` calls of the hash.

**The numbers.** They come from Chernoff's method, a union over all rests and the worst rounding of `κ`, and stock coefficients are
priced as normal ones. They allow failures of 11.5% to 29% on the lifted and rebalanced keys, 36% to 78% on the narrow key and 30% to 38% on lists, which are bounds and not estimates. -/
noncomputable section
namespace Ml87.Pingo.Rate
open Classical Finset Real _root_.Pingo
open Common Coin Ramp
open _root_.JointTest (Passes accepting solving)
open Rime.Turns.Covers (four fano affine)

/-- A deal passes in all listed sets with a chance of at least `1/R`. -/
def Passing {Γ : Family} (listed : Team Γ → Prop) (deal : PMF (Dealt Γ × Pair)) (R : ℝ) : Prop := 1 ≤ (deal.toOuterMeasure {d | ListedPass listed d}).toReal * R
/-- `Ends` at the number `R`, for the dealer who deals until all parts pass. -/
def Rated {Γ : Family} (C : Finset (Party Γ)) (h : Handed Γ) (listed : Team Γ → Prop) (deal : PMF (Dealt Γ × Pair))
    (last : (h.Open → KeyOnly.Public → P (Bytes × Sig)) → ℝ) (R : ℝ) : Prop :=
  ∀ (a s q m : ℕ) (α : ℝ) (A : (test Γ C h listed).Player (Bytes × Sig)), a ≤ 2 ^ 72 → 2 ≤ α → α ≤ 2 ^ 28 → A.Calls q m →
  (test Γ C h listed).forgery ⟨a, s, 2 ^ 18⟩ (given deal (ListedPass listed)) A ≤ bound Γ.row a s q m R α (last ((test Γ C h listed).forger ⟨a, s, 2 ^ 18⟩ A))

/-! ## Keys on a ramp -/
/-- The rule on a ramp, where rests lie on the grid of step `1/(2¹⁰ L)`. -/
def rampRule (r : Row × ℕ) : Shape := rule r (1024 * Ramp.scale r.1)
/-- The rows on a ramp, each with its bound on `R`. -/
def rated : List (((Row × ℕ) × ℚ × ℚ) × ℚ) := rampRows.zip [1.17, 1.28, 1.4, 1.16, 1.18, 1.31, 1.16, 1.15, 1.21, 1.37, 1.14, 1.13, 1.4, 2.07, 1.56, 2.36, 4.54]

/-- **On a ramp the real check of a dealt part is the test of line 4**, and the grids of the rows are under the cap of `Shaped`. -/
def Linked : Prop := (∀ x ∈ rated, 1024 * Ramp.scale x.1.1.1 ≤ 2 ^ 32) ∧ ∀ r ∈ rows, ∀ (K : Ramp) (d : K.Draw r.1) (A : Finset (Fin r.1.N)), #A = r.1.active → ∀ i ∈ A,
  (Passes (checked r.1 r.2 (d.store (rampRule r) i A)) 60 54.9 ↔ Squares.Spread r.1 (d.store (rampRule r) i A).kappa)
/-- **A deal on a ramp passes with a chance of at least `1/R`.** -/
def RampRate : Prop := rated.length = 17 ∧ ∀ [Nonempty Scores.KeptWords], ∀ x ∈ rated, let r := x.1.1
  Passing (Γ := design r.1 r.2 Pair) (fun _ => True) ((rampAt r.1 x.1.2).deal r.1 (rampRule r)) x.2
/-- **Parts (c) and (b) with this number.** -/
def RampRated : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (ϱ : ℚ × ℚ) (R : ℚ) (C U : Finset (Fin ρ.N)), (((ρ, b), ϱ), R) ∈ rated → C ⊆ U → #U = ρ.f →
  let K := rampAt ρ ϱ; let deal := K.deal ρ (rampRule (ρ, b)); let o := handed b K (rampRule (ρ, b)) U C
  Rated C o (fun _ => True) deal (fun B =>
    (1 + 2⁻¹ ^ 14) * (advantage U (errors ϱ) (accepting B) + World.rom.stmsis87 (solving (deal.map fun d => K.seen U d.1) B))) R ∧
  ∀ β : ℝ, 1 < β → Rated C o (fun _ => True) deal (fun B => exp (2⁻¹ ^ 300) * (Lift.K (ϱ.1, ϱ.2) β).toReal ^ (1 / β) *
    (World.rom.mlwe87 ((posterior (W := .rom) U (dealer (accepting B))).reduction (deviations K ρ) (·.centre U)) + 1 / 2 ^ 380 +
      World.rom.stmsis87 (solving (shownAt K U) B)) ^ (1 - 1 / β)) R

/-! ## Lists of stock pieces -/
/-- One piece for each set in `H`, where the sets that meet each member of `H` can be active. A deal passes with a chance of at least `1/R`. For each set of at most `f` parties a piece is hidden, and part (a) holds at `R`. -/
def ListRated (r : Row × ℕ) (H : Finset (Finset (Fin r.1.N))) (R : ℝ) : Prop := ∀ [Nonempty Scores.KeptWords],
  let K : Pieces r.1.N := ⟨H, (·.1), rule r 6⟩; let listed (A : Team (design r.1 r.2 Unit)) := ∀ u ∈ H, (A.1 ∩ u).Nonempty
  Passing listed K.deal R ∧ ∀ C : Finset (Fin r.1.N), #C ≤ r.1.f → let o := ownParts (design r.1 r.2 Unit) C
    (∃ x : H, Disjoint x.1 C) ∧ ∀ x : H, Disjoint x.1 C → Rated C o listed K.deal
      (fun B => World.rom.mlwe87 (planting K C x (accepting B)) + World.rom.stmsis87 (solving (K.deal.map fun d => o.seen d.1) B)) R
/-- **On a list the real check of a dealt part is the test of line 4**, where no piece has more than three active holders, as on each listed set of the nine rows. -/
def ListLinked : Prop := ∀ r ∈ rows, ∀ (H : Finset (Finset (Fin r.1.N))) (s : H → Pair) (A : Finset (Fin r.1.N)) (i : Fin r.1.N), (∀ u ∈ H, #(A ∩ u) ≤ 3) →
  let K : Pieces r.1.N := ⟨H, (·.1), rule r 6⟩
  (Passes (checked r.1 r.2 (K.part s i A)) 60 54.9 ↔ Squares.Spread r.1 (K.part s i A).kappa)
/-- **Four sets and the two planes.** -/
def PlanesRated : Prop := ListRated rows[0] (four.image compl) 1.49 ∧ ListRated rows[1] (fano.image compl) 1.58 ∧ ListRated rows[2] (affine.image compl) 1.42
/-- **Pairs and a triangle**, on their three rows, for each list that passes the test of (V1). -/
def PairsRated : Prop := ∀ r ∈ [rows[5], rows[6], rows[7]], ∀ (pair : Fin (r.1.f - 1) → Finset (Fin r.1.N)) tri, Lists.PairsPass pair tri → ListRated r (Lists.sides pair tri) 1.6
/-- **Nine teams among 18, 25 and 27 parties**, for each list that passes the test of (V1). -/
def TeamsRated : Prop := ∀ r ∈ [rows[8], rows[9], rows[10]], ∀ g (team : Fin (r.1.f + 1) → Finset (Fin r.1.N)), Lists.TeamsPass g team → ListRated r (univ.image team) 1.57

/-! ## In bits -/
/-- The bound at `2⁷²` attempts, `2⁶⁴` releases, `2¹²⁸` calls of the hash, `2⁸⁰` calls of the game and the order `2¹⁵`. -/
def capped (ρ : Row) (R x : ℝ) : ℝ := bound ρ (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 80) R (2 ^ 15) x
/-- Its last term, which alone reads `R` and the key-only term `x`. -/
def lastTerm (ρ : Row) (R x : ℝ) : ℝ := capped ρ R x - capped ρ 0 x
/-- Part (b) in bits: the widths, the order, the lowest level `2^(-λ)` for the sum of the advantages, and the loss. -/
def lifts : List ((ℚ × ℚ) × ℝ × ℝ × ℝ) := [((2.7, 2.03), 7.7, 249, 62.3), ((3, 2.55), 51, 249, 10.9), ((3.6, 3.1), 596, 249, 1.6),
  ((2.7, 2.03), 5.8, 131, 44.5), ((3, 2.55), 51, 131, 8.6), ((3.6, 3.1), 596, 131, 1.4)]
/-- **The loss with `R` counted.** The other terms are under `2^(-94.8)`. On a sum of advantages of at most `y`, for each `y ≥ 2⁻²⁴⁹`, the last term loses 1.2 bits on lists, 0.93 in part (c), and 2.7 there on the narrow key. In part (b)
the loss reads the level. The level `2⁻²⁴⁹` is one call of the hash against the 267.0 bits in gates at which proofs/pingo-87.md prices ML-DSA-87 (it is
`2^(-224.8)` for the narrow key), and a guess of the challenge passes it from about `2⁹` calls on and stands near
`2⁻¹³⁰` at `2¹²⁸` calls (by hand), where that price gives `2⁻¹²¹`. So neither listed level can be assumed at these counts, and the loss is no larger at each
higher level. No price and no work of a reduction is a claim. -/
def InBits : Prop := (∀ r ∈ rows, ∀ x, capped r.1 0 x ≤ 2 ^ (-94.8 : ℝ)) ∧
  (∀ x y : ℝ, 0 ≤ x → x ≤ y → 2⁻¹ ^ 249 ≤ y → (∀ ρ R, 0 ≤ R → R ≤ 1.6 → lastTerm ρ R x ≤ 2 ^ (1.2 : ℝ) * y) ∧
    ∀ z ∈ rated, lastTerm z.1.1.1 z.2 ((1 + 2⁻¹ ^ 14) * x) ≤ 2 ^ (if z.1.2 = (1, 0.663) then 2.7 else 0.93 : ℝ) * y) ∧
  ∀ z ∈ rated, ∀ k ∈ lifts, z.1.2 = k.1 → ∀ lam : ℝ, 0 ≤ lam → lam ≤ k.2.2.1 → ∀ x, 0 ≤ x → x ≤ 2 ^ (-lam) →
    lastTerm z.1.1.1 z.2 (exp (2⁻¹ ^ 300) * (Lift.K (k.1.1, k.1.2) k.2.1).toReal ^ (1 / k.2.1) * x ^ (1 - 1 / k.2.1)) ≤ 2 ^ (k.2.2.2 - lam)

end Ml87.Pingo.Rate
