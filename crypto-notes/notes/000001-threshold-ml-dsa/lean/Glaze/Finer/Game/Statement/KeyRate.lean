import Glaze.Finer.Game.Statement.KeyWeights
-- A copy of `Glaze.Game.Statement.KeyRate` for cells of 11 bits and more signers.
/-! # Glaze: how often a deal passes the key check

The claims on forgery pay the factor `R`, the inverse of the chance that one deal passes. A dealer checks each `κ` that it hands out, so
its rule for `κ` bears on `R` alone. The specification's rule rounds the root of `Γ` to the nearest integers, cuts long coefficients and
lifts by the largest shortfall. The estimates in Tables 3d and 3e of proofs/glaze.md put its `R` at under 0.014 bit, and no claim here bounds it. `RateDealer` bounds `R` by 0.002 to
0.24 bit for a dealer that falls back on one to seven further rules. These follow a tangent of the root at small values, lift by a fixed amount,
cut nothing, and round coefficient by coefficient.

**Model.** Draws are exact, and the named dealer computes on reals. `RateKept` reads of a further rule only a property of its rounding,
and of the check only that it accepts what passes with margins, so it also serves a program that meets both and refuses no deal whose rests are served. Section 5 of specs/glaze.md has further refusals, and `Statement/KeyRateRefusing` allows three of them. No such program is
given, and the check of the reference code is not shown to meet these margins. A rule takes 33,024 exponentials, 17 of 25 with 18 signers has
8,652,600 rests, and the reductions run the rules too. There, as the programs are written, a deal takes `2^41.5` additions for its estimates, a rest
`2^31.8`, and the rests of all sets `2^54.8`, if zero terms are skipped and rests are kept. The claims are for a dealt key on the rows for ML-DSA-65 in Tables 3b and 3e, with
sets of exactly `T'` parties. The `R` of key generation counts runs and is another quantity. -/
noncomputable section
namespace Glaze.Game
open Common Finset Classical Real

/-- The cosine of `t` times the angle of the root `j`. -/
def cosine (t j : Fin 128) : ℝ := cos (π * (2 * (j : ℕ) + 1) * (t : ℕ) / 256)

/-- The reals `y` start rounded down. Step `k` rounds `y k` up if that lowers the sum over `i` of the exponentials of the forms `b i` in the
errors so far, with Hoeffding's terms for the errors to come, less the levels `θ i`. -/
def rounded {ι : Type} [Fintype ι] (y : Fin 128 → ℝ) (b : ι → Fin 128 → ℝ) (θ : ι → ℝ) : ℕ → Fin 128 → ℤ
  | 0 => fun t => ⌊y t⌋
  | k + 1 =>
    let z := rounded y b θ k; let z' t := if t.val = k then ⌈y t⌉ else z t
    let Φ (z : Fin 128 → ℤ) := ∑ i, exp (∑ t, (if t.val ≤ k then b i t * (z t - y t) else b i t ^ 2 / 8) - θ i)
    if Φ z ≤ Φ z' then z else z'

/-- The numbers of a further rule. `Γ` is counted in units of `w`, and `U` lies just above `S √(w/(1 - ω²))`. The target follows the tangent
of the root below `s²`. The slope of the check is taken at the centre `c` and the deviation `d`, with the weight `β`. -/
structure Rule where (w U s c d β : ℚ)
/-- For each `(T, N, T')`: `10⁹ w`, `U`, `10⁸ β`, and `(12 s, c, d)` for each rule. -/
def ruleTable : List ((ℕ × ℕ × ℕ) × ℚ × ℚ × ℚ × List (ℚ × ℚ × ℚ)) := [
  ((17, 25, 18), 25174, 2364.5, 54, [(38, 11.23, 4.254), (43, 11.33, 4.15), (46, 11.5, 4.01), (49, 11.63, 3.8), (51, 11.77, 3.7), (54, 12.02, 3.4), (57, 12.27, 3.1)]),
  ((13, 19, 13), 30448, 2349.2, 54, [(38, 11.15, 4.044), (43, 11.23, 3.96), (47, 11.42, 3.75), (51, 11.67, 3.47)]),
  ((17, 25, 25), 10951, 2267.6, 56, [(41, 11.18, 4.036)]),
  ((13, 19, 19), 9700.9, 2116.2, 60, [(39, 10.93, 3.892)]),
  ((5, 7, 5), 10670, 2164.7, 59, [(41, 10.39, 3.636)]),
  ((5, 7, 6), 6724, 2411.2, 53, [(45, 10.62, 3.655)]),
  ((5, 7, 7), 5198.1, 2124.6, 60, [(39, 10.76, 3.943)])]

namespace Row
variable (ρ : Row) (x : Pair)
/-- The rest `x/D` passes with `κ`, with the margin `10⁻⁹` of the specification on the values and `10⁻¹⁰` on the last test. -/
def Clears (κ : Fin 128 → ℤ) : Prop := let C := ρ.checked x κ
  Short κ ∧ (∀ j, 2⁻¹ ^ 10 * (1 + 10⁻¹ ^ 9) ≤ (value C.kappa j).re) ∧ (∀ j, C.load j / (1 - C.reserve) * (1 + 10⁻¹ ^ 9) ≤ C.kappaSq j) ∧
  49 * avg C.kappaSq + 44.76 * sd C.kappaSq ≤ C.len ^ 2 ∧ 49 * avg C.load + 44.76 * sd C.load ≤ C.len ^ 2 - 0.016 ^ 2 - 10⁻¹ ^ 10

/-- `κ` as steps 1 and 2 of KeyCheck in section 5 of specs/glaze.md form it. -/
def printed : Fin 128 → ℤ :=
  let C := ρ.checked x 0
  let target (j : Fin 128) := ρ.scale * max √(C.load (j.castLE (by norm_num)) / (1 - C.reserve)) (2⁻¹ ^ 10)
  let near t := round ((∑ j, target j * cosine t j) / 128)
  let κ t := if t = 0 then near t else max (-364) (min 364 (near t))
  let lift := ⌈⨆ j, target j * (1 + 10⁻¹ ^ 9) - (value (fun t => selfAdjoint κ t) (j.castLE (by norm_num))).re⌉ + 1
  fun t => if t = 0 then κ t + lift else κ t

def rules : List Rule :=
  let r := (ruleTable.lookup (ρ.T, ρ.N, ρ.T')).getD (1, 1, 1, [])
  r.2.2.2.map fun a => ⟨r.1 / 10 ^ 9, r.2.1, a.1 / 12, a.2.1, a.2.2, r.2.2.1 / 10 ^ 8⟩
/-- What a further rule rounds: the coefficients of its target, lifted by 25.3, with 129 forms and their levels. Form `some j` is the fall of
the value at the root `j`, whose weights have squares that sum to 255. Form `none` holds the errors against the slope of
`49 v + 44.76 ((v - c)² + d²)/(2 d)` at `v = y²`. Hoeffding's bounds sum to `128 e^(-2 · 25.3²/255) + e^(-1.87) < 1`. -/
def aim (a : Rule) : (Fin 128 → ℝ) × (Option (Fin 128) → Fin 128 → ℝ) × (Option (Fin 128) → ℝ) :=
  let g (j : Fin 128) := (ρ.checked x 0).load (j.castLE (by norm_num)) / a.w
  let y j := (g j / max (a.s : ℝ) √(g j) + max (a.s : ℝ) √(g j)) / 2 + 25.3 / a.U
  let slope j := y j * (2 * 49 + 2 * 44.76 / a.d * (y j ^ 2 - a.c))
  let coef (v : Fin 128 → ℝ) t := (∑ j, v j * cosine t j) / 128
  let twice (t : Fin 128) : ℝ := if t = 0 then 1 else 2
  let b (i : Option (Fin 128)) t := i.elim (4 * a.β * a.U * (twice t * coef slope t)) fun j => -(4 * 25.3 / 255) * (twice t * cosine t j)
  (fun t => a.U * coef y t, b, fun i => i.elim (1.87 + ∑ t, b none t ^ 2 / 8) fun _ => 4 * 25.3 ^ 2 / 255)
/-- `κ` rounds each coefficient down or up and keeps each form below its level. -/
def Rounds (a : Rule) (κ : Fin 128 → ℤ) : Prop := let (y, b, θ) := ρ.aim x a
  (∀ t, ⌊y t⌋ ≤ κ t ∧ κ t ≤ ⌈y t⌉) ∧ ∀ i, ∑ t, b i t * (κ t - y t) ≤ θ i
def propose (a : Rule) : Fin 128 → ℤ := let (y, b, θ) := ρ.aim x a; rounded y b θ 128

/-- The dealer that takes for each rest the first `κ` that clears, from the specification's rule and then from the rules `l`. It keeps a deal if
each rest of each set on the list `L` has one. -/
def trier (l : List Rule) (L : Finset (Party ρ) → Prop := fun _ => True) : Dealer ρ where
  listed := L
  cut := ρ.cut
  shape x := ((ρ.printed x :: l.map (ρ.propose x)).find? (ρ.Clears x ·)).getD 0
  pass d := ∀ S, #S = ρ.T' → L S → ∀ i ∈ S, let x := (d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate
    ∃ κ ∈ ρ.printed x :: l.map (ρ.propose x), ρ.Clears x κ
/-- The dealer with the rules of the table. -/
def dealer (L : Finset (Party ρ) → Prop := fun _ => True) : Dealer ρ := ρ.trier ρ.rules L
end Row

/-- The bounds on `R`, row by row. -/
def rates : List ℝ := [1.14, 1.18, 1.001, 1.001, 1.15, 1.06, 1.01]
/-- The dealer has the weights of the row, and keeps a deal whenever each rest has a rule all of whose roundings clear. -/
def Dealer.Keeps {ρ : Row} (Δ : Dealer ρ) : Prop := Δ.cut = ρ.cut ∧
  ∀ d, (∀ S, #S = ρ.T' → ∀ i ∈ S, ∃ a ∈ ρ.rules, ∀ κ, ρ.Rounds (Δ.rest d S i) a κ → ρ.Clears (Δ.rest d S i) κ) → Δ.pass d

/-- **Each row has its entries.** The tables give it weights and one to seven rules, and the list gives it a bound, so no row drops out of the claims
below for want of an entry. -/
def RowsServed : Prop := rates.length = rows.length ∧ ∀ ρ ∈ rows, (1 ≤ ρ.rules.length ∧ ρ.rules.length ≤ 7) ∧
  (weights.lookup (ρ.T, ρ.N, ρ.T')).isSome
/-- **The named dealer** is sound with `R` at most this number, for each list of sets. -/
def RateDealer : Prop := ∀ p ∈ rows.zip rates, ∀ L, ∃ R ≤ p.2, (p.1.dealer L).Sound R
/-- **Each sound dealer that keeps these deals** has the same bound. The written rounding is one of the roundings, and the named dealer keeps
these deals. -/
def RateKept : Prop := (∀ (ρ : Row) x a, ρ.Rounds x a (ρ.propose x a)) ∧ (∀ (ρ : Row) L, (ρ.dealer L).Keeps) ∧
  ∀ p ∈ rows.zip rates, ∀ (Δ : Dealer p.1) R, Δ.Sound R → Δ.Keeps → R ≤ p.2

end Glaze.Game
