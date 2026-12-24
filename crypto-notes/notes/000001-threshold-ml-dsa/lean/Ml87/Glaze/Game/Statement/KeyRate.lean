import Ml87.Glaze.Game.Statement.KeyWeights
-- A copy of `Glaze.Game.Statement.KeyRate` at the constants of ML-DSA-87.
/-! # Glaze: how often a deal passes the key check

The claims on forgery pay the factor `R`, the inverse of the chance that one deal passes. A dealer checks each `κ` that it hands out, so
its rule for `κ` bears on `R` alone. The specification's rule rounds the root of `Γ` to the nearest integers, cuts long coefficients and
lifts by the largest shortfall. The estimates of proofs/glaze.md (Tables 3d and 3e) put its `R` under 0.003 bit, and no claim here bounds it. `RateDealer` bounds `R` by 0.02 to
0.14 bit for a dealer that falls back on one to four further rules. These follow a tangent of the root at small values, lift by a fixed amount,
cut nothing, and round coefficient by coefficient.

**Model.** Draws are exact, and the named dealer computes on reals. `RateKept` reads of a further rule only a property of its rounding,
and of the check only that it accepts what passes with margins, so it also serves a program that meets both and refuses no deal whose rests are served. Section 5 of specs/glaze.md has further refusals, and `Statement/KeyRateRefusing` allows three of them. No such program is
given, and the check of the reference code is not shown to meet these margins. A rule takes 33,024 exponentials, a key for 17 and 25 signers at 17 of 25 has
18,386,800 rests, and the reductions run the rules too. There, as the programs are written, a deal takes `2^41.9` additions for its estimates, a rest
`2^32.2`, and the rests of all sets `2^56.3`, if zero terms are skipped and rests are kept. The claims are for a dealt key on the rows for ML-DSA-87 in Tables 3b and 3e, for
the size of one row (`RateDealer`) and for all sizes of a key (`RateFamily`). The `R` of key generation counts runs and is another quantity. -/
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
/-- For each `T`, `N`, `T'` and second width of the key: `10⁹ w`, `U`, `10⁸ β`, and `(12 s, c, d)` for each rule. -/
def ruleTable : List ((ℕ × ℕ × ℕ × ℚ) × ℚ × ℚ × ℚ × List (ℚ × ℚ × ℚ)) := [
  ((17, 25, 17, 0.663), 9306.6, 2056.5, 55, [(32, 9.981, 4.447), (41, 10.16, 4.24), (48, 10.56, 3.8)]),
  ((13, 19, 13, 0.663), 7581.2, 2158.2, 53, [(33, 9.892, 4.179), (41, 10.07, 4), (47, 10.39, 3.65)]),
  ((17, 25, 25, 0.663), 2648.5, 1968.5, 58, [(33, 10.12, 4.295)]),
  ((13, 19, 19, 0.663), 2355, 1837.4, 62, [(30, 10.07, 4.7)]),
  ((17, 25, 17, 1), 19350, 2071.1, 55, [(30, 9.647, 4.34), (38, 9.746, 4.24), (43, 9.948, 4.01), (48, 10.28, 3.65)]),
  ((13, 19, 13, 1), 14968, 2267.7, 50, [(34, 9.566, 4.114), (40, 9.727, 3.93), (44, 9.915, 3.73), (48, 10.17, 3.45)]),
  ((5, 7, 5, 0.663), 2581.2, 1866.3, 61, [(37, 10.29, 4.334)]),
  ((5, 7, 6, 0.663), 1692.1, 2021, 56, [(37, 11.16, 5.195)]),
  ((5, 7, 7, 0.663), 1312.7, 1785, 64, [(30, 10.8, 5.636)]),
  ((5, 5, 5, 0.663), 1678.2, 2008.2, 57, [(37, 11.23, 4.669)]),
  ((8, 8, 8, 0.663), 2573.4, 1876.1, 61, [(37, 9.985, 3.988)]),
  ((17, 17, 17, 0.663), 4702.2, 2058, 55, [(36, 9.533, 3.554)])]

namespace Row
variable (ρ : Row) (x : Pair)
/-- The rest `x/D` passes with `κ`, with the margin `10⁻⁹` of the specification on the values and `10⁻¹⁰` on the last test. -/
def Clears (κ : Fin 128 → ℤ) : Prop := let C := ρ.checked x κ
  Short κ ∧ (∀ j, 2⁻¹ ^ 10 * (1 + 10⁻¹ ^ 9) ≤ (value C.kappa j).re) ∧ (∀ j, C.load j / (1 - C.reserve) * (1 + 10⁻¹ ^ 9) ≤ C.kappaSq j) ∧
  60 * avg C.kappaSq + 54.9 * sd C.kappaSq ≤ C.len ^ 2 ∧ 60 * avg C.load + 54.9 * sd C.load ≤ C.len ^ 2 - 0.016 ^ 2 - 10⁻¹ ^ 10

/-- `κ` as steps 1 and 2 of KeyCheck in section 5 of specs/glaze.md form it. -/
def printed : Fin 128 → ℤ :=
  let C := ρ.checked x 0
  let target (j : Fin 128) := ρ.scale * max √(C.load (j.castLE (by norm_num)) / (1 - C.reserve)) (2⁻¹ ^ 10)
  let near t := round ((∑ j, target j * cosine t j) / 128)
  let κ t := if t = 0 then near t else max (-364) (min 364 (near t))
  let lift := ⌈⨆ j, target j * (1 + 10⁻¹ ^ 9) - (value (fun t => selfAdjoint κ t) (j.castLE (by norm_num))).re⌉ + 1
  fun t => if t = 0 then κ t + lift else κ t

def rules : List Rule :=
  let r := (ruleTable.lookup (ρ.T, ρ.N, ρ.T', ρ.width.2)).getD (1, 1, 1, [])
  r.2.2.2.map fun a => ⟨r.1 / 10 ^ 9, r.2.1, a.1 / 12, a.2.1, a.2.2, r.2.2.1 / 10 ^ 8⟩
/-- What a further rule rounds: the coefficients of its target, lifted by 25.3, with 129 forms and their levels. Form `some j` is the fall of
the value at the root `j`, whose weights have squares that sum to 255. Form `none` holds the errors against the slope of
`60 v + 54.9 ((v - c)² + d²)/(2 d)` at `v = y²`. Hoeffding's bounds sum to `128 e^(-2 · 25.3²/255) + e^(-1.87) < 1`. -/
def aim (a : Rule) : (Fin 128 → ℝ) × (Option (Fin 128) → Fin 128 → ℝ) × (Option (Fin 128) → ℝ) :=
  let g (j : Fin 128) := (ρ.checked x 0).load (j.castLE (by norm_num)) / a.w
  let y j := (g j / max (a.s : ℝ) √(g j) + max (a.s : ℝ) √(g j)) / 2 + 25.3 / a.U
  let slope j := y j * (2 * 60 + 2 * 54.9 / a.d * (y j ^ 2 - a.c))
  let coef (v : Fin 128 → ℝ) t := (∑ j, v j * cosine t j) / 128
  let twice (t : Fin 128) : ℝ := if t = 0 then 1 else 2
  let b (i : Option (Fin 128)) t := i.elim (4 * a.β * a.U * (twice t * coef slope t)) fun j => -(4 * 25.3 / 255) * (twice t * cosine t j)
  (fun t => a.U * coef y t, b, fun i => i.elim (1.87 + ∑ t, b none t ^ 2 / 8) fun _ => 4 * 25.3 ^ 2 / 255)
/-- `κ` rounds each coefficient down or up and keeps each form below its level. -/
def Rounds (a : Rule) (κ : Fin 128 → ℤ) : Prop := let (y, b, θ) := ρ.aim x a
  (∀ t, ⌊y t⌋ ≤ κ t ∧ κ t ≤ ⌈y t⌉) ∧ ∀ i, ∑ t, b i t * (κ t - y t) ≤ θ i
def propose (a : Rule) : Fin 128 → ℤ := let (y, b, θ) := ρ.aim x a; rounded y b θ 128

/-- The values of `κ` that are tried: the specification's rule, and then the rules of the table. -/
def tries : List (Fin 128 → ℤ) := ρ.printed x :: ρ.rules.map (ρ.propose x)
/-- The dealer for the sizes `size`. At the row of each size it takes the weights of this row, and for each rest the first `κ` that clears. It keeps a
deal if each rest of each set on the list `L` has one. -/
def trier (size : ℕ → Size) (L : Finset (Party ρ) → Prop) : Dealer ρ where
  listed := L
  size := size
  cut S := (ρ.sized (size #S)).cut S
  shape t x := let σ := ρ.sized (size t); ((σ.tries x).find? (σ.Clears x ·)).getD 0
  pass d := ∀ S, let σ := ρ.sized (size #S); #S = σ.T' → L S → ∀ i ∈ S,
    let x := (d.heldBy i).share S i - σ.cut S i (d.heldBy i).estimate; ∃ κ ∈ σ.tries x, σ.Clears x κ
/-- The dealer for the size of `ρ` alone. -/
def dealer (L : Finset (Party ρ) → Prop := fun _ => True) : Dealer ρ := ρ.trier (fun _ => ρ.size) L
/-- The numbers of the row of the table with the `T`, `N` and widths of `ρ` and with `t` signers, or those of `ρ` if there is none. -/
def family (t : ℕ) : Size := (rows.find? fun σ => (σ.T, σ.N, σ.width, σ.T') = (ρ.T, ρ.N, ρ.width, t)).elim ρ.size Row.size
/-- The dealer for all sizes that the table has for the key of `ρ`. -/
def familyDealer (L : Finset (Party ρ) → Prop := fun _ => True) : Dealer ρ := ρ.trier ρ.family L
end Row

/-- The bounds on `R`, row by row. -/
def rates : List ℝ := [1.02, 1.02, 1.01, 1.01, 1.07, 1.05, 1.03, 1.02, 1.01, 1.1, 1.07, 1.1]
/-- The bounds on `R` for all sizes of the key of each row, from the sum of the chances that a size fails. -/
def keyRates : List ℝ := [1.031, 1.031, 1.031, 1.031, 1.07, 1.05, 1.063, 1.063, 1.063, 1.1, 1.07, 1.1]
/-- The dealer has the weights of the row of each size, and keeps a deal whenever each rest has a rule of its row all of whose roundings clear. -/
def Dealer.Keeps {ρ : Row} (Δ : Dealer ρ) : Prop := (∀ S, Δ.cut S = (Δ.row #S).cut S) ∧
  ∀ d, (∀ S, let σ := Δ.row #S; #S = σ.T' → ∀ i ∈ S, ∃ a ∈ σ.rules, ∀ κ, σ.Rounds (Δ.rest d S i) a κ → σ.Clears (Δ.rest d S i) κ) → Δ.pass d

/-- **Each row has its entries.** The table gives it one to four rules and the list gives it a bound, so no row drops out of the claims below for
want of an entry. At `T < N` it also has weights. -/
def RowsServed : Prop := rates.length = rows.length ∧ ∀ ρ ∈ rows, (1 ≤ ρ.rules.length ∧ ρ.rules.length ≤ 4) ∧
  (ρ.T < ρ.N → (weights.lookup (ρ.T, ρ.N, ρ.T')).isSome)
/-- **The named dealer** is sound with `R` at most this number, for each list of sets. -/
def RateDealer : Prop := ∀ p ∈ rows.zip rates, ∀ L, ∃ R ≤ p.2, (p.1.dealer L).Sound R
/-- **The sizes of each key**: 17 and 25 signers at 17 of 25, 13 and 19 at 13 of 19, and 5, 6 and 7 at 5 of 7, on the narrower key. Each size reads a row of the table. -/
def FamilySizes : Prop := keyRates.length = rows.length ∧ (∀ ρ ∈ rows, ∀ L, (ρ.familyDealer L).OnRows) ∧
  rows.map (fun ρ => (List.range (ρ.N + 1)).filter fun t => (ρ.family t).T' = t) =
    [[17, 25], [13, 19], [17, 25], [13, 19], [17], [13], [5, 6, 7], [5, 6, 7], [5, 6, 7], [5], [8], [17]]
/-- **The named dealer for all sizes of a key** is sound with `R` at most the number of its key, for each list of sets. -/
def RateFamily : Prop := ∀ p ∈ rows.zip keyRates, ∀ L, ∃ R ≤ p.2, (p.1.familyDealer L).Sound R
/-- **Each sound dealer that keeps these deals** has the same bounds. The written rounding is one of the roundings, and the named dealers keep
these deals. -/
def RateKept : Prop := (∀ (ρ : Row) x a, ρ.Rounds x a (ρ.propose x a)) ∧ (∀ (ρ : Row) size L, (ρ.trier size L).Keeps) ∧
  (∀ p ∈ rows.zip rates, ∀ (Δ : Dealer p.1) R, Δ.Sound R → Δ.Keeps → Δ.OneSize → R ≤ p.2) ∧
  ∀ p ∈ rows.zip keyRates, ∀ (Δ : Dealer p.1) R, Δ.Sound R → Δ.Keeps → Δ.OnRows → R ≤ p.2

end Glaze.Game
