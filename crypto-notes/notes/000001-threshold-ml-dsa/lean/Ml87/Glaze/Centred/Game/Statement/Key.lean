import Ml87.Glaze.Centred.Game.Statement.Row
import Glaze.Statement.KeyCheck
import Ml87.Glaze.Common.Lattice
-- A copy of `Glaze.Centred.Game.Statement.Key` at the constants of ML-DSA-87.
/-! # Glaze: the dealt key

Sections 5 and 13 of specs/glaze.md and section 3 of specs/glaze-centred.md. The key is a sum of pieces, one for each set of `T - 1` parties, held by the parties outside it.
Groups of parties hold noisy sums of pieces, the *estimates*. A signer answers with its share and tests its *rest*, the share less
a public function of its estimates. The sets that may sign and their rows are listed before the deal, and later ones are not covered.
The dealer deals until every rest of every listed set passes the key check at each listed row of its size. Honest parties refuse other sets and rows, and any `T` parties still hold the key.

**Ideal here.** The dealer draws pieces and noises exactly and hands them out, with no seeds. The claims hold for every list, for every rule that
forms rests and `κ`, and for every check that implies the check of the proof in real arithmetic at `D₀ = 0.0159925`. The specification has
`D₀ = 0.016`. The difference of the squares is above `2⁻²² + 2⁻³⁰`, which covers the error of a test of the last inequality in fixed point.
`Centred/Statement/List` has the check in integers, which meets `D₀ = 0.016`. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical
variable {ρ : Row}

abbrev Party (ρ : Row) := Fin ρ.N
/-- The sets of `T - 1` parties, which index the pieces. -/
abbrev PieceSet (ρ : Row) := {U : Finset (Party ρ) // #U = ρ.T - 1}
/-- Pieces and estimates. The estimate of the empty group is `u₀`. -/
structure Deal (ρ : Row) where (piece : PieceSet ρ → Pair) (estimate : Finset (Party ρ) → Pair)
/-- The variance `a x²` in a part where `ρ` is `x`, rounded to a multiple of `2⁻¹⁶` on a fixed row. -/
def Row.variance (ρ : Row) (x a : ℚ) : ℚ := if ρ.fixed then round (2 ^ 16 * (a * x ^ 2)) / 2 ^ 16 else a * x ^ 2
/-- A Gaussian pair whose variance in a part where `ρ` is `x` is `v x`. -/
def wide (ρ : Row) (v : ℚ → ℚ) : PMF Pair := gauss₂ √(v ρ.width.1) √(v ρ.width.2)
/-- The variance of the noise of a group, if the group has an estimate: groups of 1 to `m - 1` parties, and the empty group on a
recentred row. -/
def Row.noise (ρ : Row) (G : Finset (Party ρ)) : Option ℚ := if G = ∅ then ρ.α₀ else ρ.groups[#G - 1]?
/-- The variances of a piece and of the noise of a group. The noise in `u₀` has the variance of `m` noises at `α₀/m`, which is `α₀ x²` unless the row is fixed. -/
def Row.piece (ρ : Row) (x : ℚ) : ℚ := ρ.variance x ρ.α
def Row.var (ρ : Row) (G : Finset (Party ρ)) (x : ℚ) : ℚ :=
  let a := (ρ.noise G).getD 0; if G = ∅ then ρ.m * ρ.variance x (a / ρ.m) else ρ.variance x a
/-- One deal. -/
def deal (ρ : Row) : PMF (Deal ρ) := do
  let s ← indep fun _ : PieceSet ρ => wide ρ ρ.piece
  let e ← indep fun G => (ρ.noise G).elim (pure 0) fun _ => (∑ U with Disjoint U.1 G, s U + ·) <$> wide ρ (ρ.var G)
  pure ⟨s, e⟩
/-- The scale `D = lcm(1, …, m)` of shares and rests. -/
def Row.D (ρ : Row) : ℕ := (Icc 1 ρ.m).lcm id

namespace Deal
variable (d : Deal ρ)
/-- The key: the sum of all pieces, less `u₀`. -/
def secret : Pair := ∑ U, d.piece U - d.estimate ∅
/-- What party `i` holds: the pieces of the sets without it, the estimates of its groups, and `u₀`. -/
def heldBy (i : Party ρ) : Deal ρ :=
  ⟨fun U => if i ∈ U.1 then 0 else d.piece U, fun G => if i ∈ G ∨ G = ∅ then d.estimate G else 0⟩
/-- `D` times the share of `i` in the signer set `S`. -/
def share (S : Finset (Party ρ)) (i : Party ρ) : Pair := ∑ U with i ∉ U.1, (ρ.D / #(S \ U.1)) • d.piece U
end Deal

/-- A self-adjoint ring element from its first 128 coefficients. -/
def selfAdjoint (κ : Fin 128 → ℤ) : Fin 256 → ℤ := fun t =>
  if h : t.val < 128 then κ ⟨t, h⟩ else if h' : t.val = 128 then 0 else -κ ⟨256 - t, by omega⟩
/-- The coefficients of `κ` fit five and three balanced digits in base 9. -/
def Short (κ : Fin 128 → ℤ) : Prop := ∀ t, |κ t| ≤ if t = 0 then 29524 else 364
/-- What the key check reads, for the rest `x/D` and `κ` on its scale. The deviations are those of `Σ₀ = Σ - 16² I`. -/
def Row.checked (ρ : Row) (x : Pair) (κ : Fin 128 → ℤ) : Checked 15 :=
  let σ₁ := √(ρ.dev.1 ^ 2 - 16 ^ 2); let σ₂ := √(ρ.dev.2 ^ 2 - 16 ^ 2); let σ₀ := √(ρ.devZero ^ 2 - 16 ^ 2)
  { poly p k := (if h : p.val < 7 then x.1 (finProdFinEquiv (⟨p, h⟩, k)) else x.2 (finProdFinEquiv (⟨p - 7, by omega⟩, k)) : ℤ) / ρ.D
    kappa t := selfAdjoint κ t / ρ.scale, dev p := if p.val < 7 then σ₁ else if p.val = 7 then σ₀ else σ₂, round := 16
    reserve := max (1200 ^ 2 / σ₂ ^ 2) (32 * 941 ^ 2 / σ₁ ^ 2), len := ρ.B }

/-- The rules that are fixed before the key is made. -/
structure Dealer (ρ : Row) where
  /-- `D` times the part of a share that a party predicts from the estimates that it holds. -/
  cut : Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair
  /-- `κ`, from the number of a row and a rest. -/
  shape : ℕ → Pair → Fin 128 → ℤ
  /-- The dealer's check. -/
  pass : Deal ρ → Prop
  /-- The list: the sets for which honest parties sign, each with the numbers of the rows at which they do. -/
  listed : Finset (Party ρ) → ℕ → Prop
  /-- The row that each number names. Numbers that are not listed name any row. -/
  size : ℕ → Size
/-- The row with the number `r`. -/
abbrev Dealer.row (Δ : Dealer ρ) (r : ℕ) : Row := ρ.sized (Δ.size r)
/-- Each number names a row of the table. -/
def Dealer.OnRows (Δ : Dealer ρ) : Prop := ∀ r, Δ.row r ∈ rows
/-- Some set signs at the row `r`. -/
def Dealer.Uses (Δ : Dealer ρ) (r : ℕ) : Prop := ∃ S, #S = (Δ.row r).T' ∧ Δ.listed S r
/-- `D` times the rest of `i` in `S`. It reads only what `i` holds. -/
def Dealer.rest (Δ : Dealer ρ) (d : Deal ρ) (S : Finset (Party ρ)) (i : Party ρ) : Pair :=
  (d.heldBy i).share S i - Δ.cut S i (d.heldBy i).estimate
/-- In a deal that passes, each rest of a listed set passes the key check of the proof at each listed row of its size, and one deal passes with the chance `1/R`. -/
structure Dealer.Sound (Δ : Dealer ρ) (R : ℝ) : Prop where
  check : ∀ d, Δ.pass d → ∀ S r, #S = (Δ.row r).T' → Δ.listed S r → ∀ i ∈ S, let x := Δ.rest d S i
    Short (Δ.shape r x) ∧ ((Δ.row r).checked x (Δ.shape r x)).Passes 60 54.9 0.0159925
  rate : ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal * R = 1

end Glaze.Game
