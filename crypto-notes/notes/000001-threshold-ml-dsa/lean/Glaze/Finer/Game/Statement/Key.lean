import Glaze.Statement.KeyCheck
import Common.Lattice
import Glaze.Finer.Game.Statement.Row
-- A copy of `Glaze.Game.Statement.Key` for cells of 11 bits and more signers.
/-! # Glaze: the dealt key

Sections 5 and 13 of specs/glaze.md. The key is a sum of pieces, one for each set of `T - 1` parties, held by the parties outside it.
Groups of parties hold noisy sums of pieces, the *estimates*. A signer answers with its share and tests its *rest*, the share less
a public function of its estimates. The sets that may sign are listed before the deal, and each has exactly `T'` parties, for the `T' ≥ T` of the row. Sets that are
added later are not covered. Corollary 3 of proofs/glaze.md lets sets of several sizes sign under one key, which is not covered here either. The dealer deals
until every rest of every listed set passes the key check. Honest parties refuse other sets, and any `T`
parties still hold the key. On the three rows with `T' = N` one absent party stops signing.

**Ideal here.** The dealer draws pieces and noises exactly and hands them out, with no seeds. The claims hold for every list, for every rule that
forms rests and `κ`, and for every check that implies the check of the proof in real arithmetic at `D₀ = 0.0159925`. The specification has
`D₀ = 0.016`. The difference of the squares is above `2⁻²² + 2⁻³⁰`, which covers the error of a test of the last inequality in fixed point. The reference code
runs its check in integers, and no claim of this folder shows that this check gives the two lower bounds on `κ`. `Glaze.Centred.List.checkSound` shows it of a hand copy of this check at the numbers of three rows, and not at 5 of 7 or at 13 of 19 with 13 signers. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical
variable {ρ : Row}

abbrev Party (ρ : Row) := Fin ρ.N
/-- The sets of `T - 1` parties, which index the pieces. -/
abbrev PieceSet (ρ : Row) := {U : Finset (Party ρ) // #U = ρ.T - 1}
/-- Pieces and estimates. The estimate of the empty group is `u₀`. -/
structure Deal (ρ : Row) where (piece : PieceSet ρ → Pair) (estimate : Finset (Party ρ) → Pair)
/-- A Gaussian pair with the variances `a ρ²`, for the widths `ρ` of the row. -/
def wide (ρ : Row) (a : ℝ) : PMF Pair := gauss₂ (√a * ρ.width.1) (√a * ρ.width.2)
/-- The variance of the noise of a group, if the group has an estimate: groups of 1 to `m - 1` parties, and the empty group on a
recentred row. -/
def Row.noise (ρ : Row) (G : Finset (Party ρ)) : Option ℚ := if G = ∅ then ρ.α₀ else ρ.groups[#G - 1]?
/-- One deal. -/
def deal (ρ : Row) : PMF (Deal ρ) := do
  let s ← indep fun _ : PieceSet ρ => wide ρ ρ.α
  let e ← indep fun G => (ρ.noise G).elim (pure 0) fun a => (∑ U with Disjoint U.1 G, s U + ·) <$> wide ρ a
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
def Row.checked (ρ : Row) (x : Pair) (κ : Fin 128 → ℤ) : Checked 11 :=
  let σ₁ := √(ρ.dev.1 ^ 2 - 16 ^ 2); let σ₂ := √(ρ.dev.2 ^ 2 - 16 ^ 2)
  { poly p k := (if h : p.val < 5 then x.1 (finProdFinEquiv (⟨p, h⟩, k)) else x.2 (finProdFinEquiv (⟨p - 5, by omega⟩, k)) : ℤ) / ρ.D
    kappa t := selfAdjoint κ t / ρ.scale, dev p := if p.val < 5 then σ₁ else σ₂, round := 16
    reserve := max (1200 ^ 2 / σ₂ ^ 2) (32 * 1183 ^ 2 / σ₁ ^ 2), len := ρ.B }

/-- The rules that are fixed before the key is made. -/
structure Dealer (ρ : Row) where
  /-- `D` times the part of a share that a party predicts from the estimates that it holds. -/
  cut : Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair
  /-- `κ`, from a rest. -/
  shape : Pair → Fin 128 → ℤ
  /-- The dealer's check. -/
  pass : Deal ρ → Prop
  /-- The sets for which honest parties sign. By default all sets are listed. -/
  listed : Finset (Party ρ) → Prop := fun _ => True
/-- `D` times the rest of `i` in `S`. It reads only what `i` holds. -/
def Dealer.rest (Δ : Dealer ρ) (d : Deal ρ) (S : Finset (Party ρ)) (i : Party ρ) : Pair :=
  (d.heldBy i).share S i - Δ.cut S i (d.heldBy i).estimate
/-- In a deal that passes, each rest of a listed set passes the key check of the proof, and one deal passes with the chance `1/R`. -/
structure Dealer.Sound (Δ : Dealer ρ) (R : ℝ) : Prop where
  check : ∀ d, Δ.pass d → ∀ S, #S = ρ.T' → Δ.listed S → ∀ i ∈ S, let x := Δ.rest d S i
    Short (Δ.shape x) ∧ (ρ.checked x (Δ.shape x)).Passes 49 44.76 0.0159925
  rate : ((deal ρ).toOuterMeasure {d | Δ.pass d}).toReal * R = 1

end Glaze.Game
