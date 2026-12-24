import Glaze.Game.Statement.KeyWeights

/-! # Glaze: how often a deal passes the key check

The claims on forgery pay the factor `R`, the inverse of the chance that one deal passes. A dealer checks each `κ` that it hands out, so
its rule for `κ` bears on `R` alone. The specification's rule rounds the root of `Γ` to the nearest integers, cuts long coefficients and
lifts by the largest shortfall. The estimate in proofs/glaze.md puts its `R` at 0.03 bit, and `RatePrinted` bounds it at `T = N`, by 0.75 to 1.39 bits. On all rows,
`RateDealer` bounds `R` by 0.09 to 0.64 bit for a dealer that falls back on two to six further rules. These follow a tangent of the root at
small values, lift by a fixed amount, cut nothing, and round coefficient by coefficient. At `T < N` the specification's rule alone has no bound.

**Model.** Draws are exact, and the named dealers compute on reals. `RateKept` reads of a further rule only a property of its rounding,
and of the check only that it accepts what passes with margins, so it also serves a program that meets both and refuses no deal whose rests are served. Section 5 of specs/glaze.md has further refusals, and `Statement/KeyRateRefusing` allows three of them. No such program is
given, and the check of the reference code is not shown to meet these margins. A rule takes 33,024 exponentials, 14 of 20 has 542,640
rests, and the reductions run the rules too. The claims are for a dealt key on the rows of Table 3, with
sets of exactly `T` parties. The `R` of key generation counts runs and is another quantity. -/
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
/-- For each `(T, N)`: `w`, `U`, `10⁸ β`, and `(12 s, c, d)` for each rule. -/
def ruleTable : List ((ℕ × ℕ) × ℚ × ℚ × ℚ × List (ℚ × ℚ × ℚ)) := [
  ((5, 7), 3907154341 / 322442251875000, 2309.5, 55,
    [(39, 10.47, 3.673), (43, 10.55, 3.43)]),
  ((6, 9), 44329103383991 / 2883944124268900000, 2279.4, 56,
    [(34, 10.45, 3.635), (43, 10.59, 3.49)]),
  ((7, 10), 54739823789027 / 3119725951939800000, 2438.7, 52,
    [(35, 10.44, 3.604), (41, 10.49, 3.54), (45, 10.67, 3.35)]),
  ((8, 12), 1418481282585043 / 70479000598500000000, 2323.8, 55,
    [(35, 10.6, 3.716), (41, 10.64, 3.66), (46, 10.86, 3.41)]),
  ((9, 13), 1076707489465691 / 48840842012040000000, 2434.8, 52,
    [(37, 10.67, 3.72), (42, 10.71, 3.65), (45, 10.83, 3.5), (49, 11.08, 3.26)]),
  ((11, 15), 1745109957433 / 68905100682000000, 2353.4, 54,
    [(37, 10.88, 3.865), (43, 10.97, 3.78), (48, 11.24, 3.48)]),
  ((13, 19), 547349854929894367 / 17350410072543471000000, 2392.8, 53,
    [(37, 10.82, 3.929), (42, 10.88, 3.86), (45, 11.01, 3.72), (47, 11.12, 3.58), (49, 11.23, 3.47), (51, 11.39, 3.32)]),
  ((14, 20), 6361460417681837 / 193285727332960500000, 2242, 57,
    [(36, 11, 4.061), (42, 11.06, 3.99), (46, 11.24, 3.79), (50, 11.48, 3.53)]),
  ((8, 8), 6962 / 586868825, 2299.1, 55,
    [(32, 10.13, 3.385), (40, 10.16, 3.34)]),
  ((12, 12), 10443 / 651592300, 2351.3, 54,
    [(34, 10.1, 3.39), (41, 10.18, 3.31)]),
  ((16, 16), 55696 / 2820341225, 2331.8, 54,
    [(34, 10.1, 3.383), (41, 10.17, 3.31)]),
  ((20, 20), 3481 / 152692225, 2515.8, 50,
    [(36, 10.27, 3.403), (42, 10.36, 3.3)])]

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
  let r := (ruleTable.lookup (ρ.T, ρ.N)).getD (1, 1, 1, []); r.2.2.2.map fun a => ⟨r.1, r.2.1, a.1 / 12, a.2.1, a.2.2, r.2.2.1 / 10 ^ 8⟩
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
  pass d := ∀ S, #S = ρ.T → L S → ∀ i ∈ S, let x := (d.heldBy i).share S i - ρ.cut S i (d.heldBy i).estimate
    ∃ κ ∈ ρ.printed x :: l.map (ρ.propose x), ρ.Clears x κ
/-- The dealer with the rules of the table. -/
def dealer (L : Finset (Party ρ) → Prop := fun _ => True) : Dealer ρ := ρ.trier ρ.rules L
end Row

/-- The bounds on `R`, row by row, and for the specification's rule on the last four rows. -/
def rates : List ℝ := [1.17, 1.14, 1.39, 1.4, 1.26, 1.06, 1.55, 1.13, 1.16, 1.13, 1.17, 1.23]

def printedRates : List ℝ := [1.82, 1.68, 2.02, 2.61]
/-- The dealer has the weights of the row, and keeps a deal whenever each rest has a rule all of whose roundings clear. -/
def Dealer.Keeps {ρ : Row} (Δ : Dealer ρ) : Prop := Δ.cut = ρ.cut ∧
  ∀ d, (∀ S, #S = ρ.T → ∀ i ∈ S, ∃ a ∈ ρ.rules, ∀ κ, ρ.Rounds (Δ.rest d S i) a κ → ρ.Clears (Δ.rest d S i) κ) → Δ.pass d

/-- **The named dealer** is sound with `R` at most this number, for each list of sets. -/
def RateDealer : Prop := ∀ p ∈ rows.zip rates, ∀ L, ∃ R ≤ p.2, (p.1.dealer L).Sound R
/-- **Each sound dealer that keeps these deals** has the same bound. The written rounding is one of the roundings, and the named dealer keeps
these deals. -/
def RateKept : Prop := (∀ (ρ : Row) x a, ρ.Rounds x a (ρ.propose x a)) ∧ (∀ (ρ : Row) L, (ρ.dealer L).Keeps) ∧
  ∀ p ∈ rows.zip rates, ∀ (Δ : Dealer p.1) R, Δ.Sound R → Δ.Keeps → R ≤ p.2
/-- **The specification's rule alone**, on the rows 8 of 8, 12 of 12, 16 of 16 and 20 of 20. The bound takes the rounding errors at their worst
and counts each long coefficient as a failure. It also holds for each sound dealer that keeps the same deals. -/
def RatePrinted : Prop := ∀ p ∈ (rows.drop 8).zip printedRates, (∃ R ≤ p.2, (p.1.trier []).Sound R) ∧
  ∀ (Δ : Dealer p.1) R, Δ.Sound R → (∀ d, (p.1.trier []).pass d → Δ.pass d) → R ≤ p.2

end Glaze.Game
