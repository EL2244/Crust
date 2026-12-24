import RimeCapped.Levers.Statement.Bound
import RimeCapped.Statement.Rows
/-! # Rows 33 to 36 in integers, the share of fit challenges, and the bound in numbers

The rows are those of Tables 2 to 5 of specs/rime-capped-levers.md for one signer set. Each has a centred row, c° = 1 and the 256 candidates of the specification. A row leaves
five programs open: the claims hold for each Off, each score of candidates, and all tests that are sound. The reductions run these programs, so the figures have
a meaning only for programs with a bound on their steps. -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Real Common Levers.Row

/-! ## The share of fit challenges -/
/-- Coefficient i of c c*. -/
def auto (c : Challenge) (i : Fin 256) : ℤ := ∑ j : Fin 256, (if j.val + i.val < 256 then 1 else -1) * c j * c (j + i)
/-- The two filters on exact values. The bound 489 leaves room for a spectrum that is rounded up by less than 1. -/
def Filters (c : Challenge) : Prop := ∑ i : Fin 256 with 1 ≤ i.val ∧ i.val ≤ 127, auto c i ^ 2 ≤ 2048 ∧ Peak 489 c
/-- **The share of fit challenges** is at least 0.013 for one fixed coefficient, and at least 0.0012 for two. -/
def FitShare : Prop := ∀ x ∈ [(1, 0.013), (2, (0.0012 : ℝ))], ∀ c₀ : Challenge, (∀ i, c₀ i ∈ ({-1, 0, 1} : Finset ℤ)) → #{i | c₀ i ≠ 0} = x.1 →
  x.2 ≤ #{c ∈ Ball | (∀ i, c₀ i ≠ 0 → c i = c₀ i) ∧ Filters (c - c₀)} / (#Ball : ℝ)

/-! ## Rows -/
/-- The integers of a row, in the order of the tables. -/
structure Ints where
  (number T X1 X2 nb1 nb2 : ℕ)
  (b1 bW bA bB L0 L L' L'' m hW hA hB cW cA cB : ℕ)
  (d0 cap S0 ng nk K ns f1 f2 lm Qa Q B1 B2 : ℕ)
  (chi a1 a2 nr fm fe nc lv dl : ℕ) (counts : List ℕ)
def rows : List Ints :=
  [⟨33, 9, 1092500000, 12357000, 18, 15,
    761, 2342, 6185, 27412, 16, 24, 4, 57, 34, 8, 7, 12, 11114667304062091264, 12030563480259133440, 7204445758145167360,
    4, 300, 80714, 1, 1, 1, 1, 27, 258, 5509, 2530000, 1140000, 14085000000, 496340000000,
    176000, 278, 2974, 5263105, 34732, 36, 10000000, 7484, 123,
    [6580000, 5150000, 3770000, 2520000, 1550000, 875000, 466000, 226000, 103000, 44100, 17800, 6760, 2440, 835, 278, 87, 26, 8, 2, 1, 0]⟩,
   ⟨34, 9, 31266000, 3363900, 16, 14,
    644, 2342, 6185, 24739, 16, 24, 4, 59, 30, 8, 7, 12, 11114667304062091264, 12030563480259133440, 6954526662967623680,
    4, 300, 80714, 6, 5, 4, 4, 956, 976, 15229, 190100000, 19280000, 237270000000, 7749800000000,
    46400, 2222, 2846, 7498249, 49441, 36, 10000000, 40712, 473,
    [6350000, 4890000, 3520000, 2310000, 1390000, 769000, 401000, 190000, 84400, 33600, 12900, 4770, 1600, 504, 151, 43, 12, 3, 1, 0]⟩,
   ⟨35, 13, 107750000, 6906500, 16, 14,
    930, 3970, 8103, 32412, 22, 31, 4, 80, 34, 8, 8, 14, 10526689050854948864, 10672436395162140672, 6162771441548394496,
    6, 500, 123712, 8, 7, 3, 2, 269, 461, 9822, 10140000, 1231000, 15214000000, 675220000000,
    74700, 1409, 2883, 6567080, 37436, 33, 100000000, 22120, 279,
    [61900000, 47200000, 33300000, 21600000, 12900000, 7050000, 3580000, 1710000, 752000, 309000, 117000, 42800, 14900, 4870, 1480, 446, 127, 34, 9, 2, 1, 0]⟩,
   ⟨36, 13, 30613000, 3315700, 16, 14,
    872, 3970, 8103, 32412, 22, 31, 4, 80, 34, 8, 8, 14, 10526689050854948864, 10672436395162140672, 6162771441548394496,
    6, 500, 123712, 9, 7, 16, 4, 976, 990, 18277, 922300000, 20040000, 246620000000, 10919000000000,
    35000, 2316, 2991, 7822005, 45253, 39, 100000000, 56295, 656,
    [64300000, 49700000, 35600000, 23400000, 14300000, 7970000, 4080000, 1930000, 845000, 349000, 131000, 45900, 15800, 4980, 1490, 420, 116, 31, 8, 2, 1, 0]⟩]
/-- The order a and the split R are those of Table 6 of specs/rime-capped-levers.md. -/
def picks : List Picks :=
  [⟨1024, 4, 3.13e-4, [11775, 12950, 13900, 14700, 15375, 15975, 16500, 16950, 17375, 17750, 18100, 18425, 18725, 19000, 19275, 19650, 21125, 25000, 27100, 27630],
    [6.601e-1, 5.172e-1, 3.791e-1, 2.539e-1, 1.566e-1, 8.871e-2, 4.751e-2, 2.324e-2, 1.074e-2, 4.698e-3, 1.965e-3, 7.925e-4, 3.165e-4, 1.286e-4, 5.656e-5, 2.783e-5, 1.640e-5, 1.198e-5, 9.994e-6, 9.567e-6, 9.011e-6, 7.390e-6, 6.176e-6, 5.196e-6, 4.374e-6, 3.684e-6, 3.072e-6, 2.55e-6, 2.09e-6, 1.67e-6, 1.30e-6, 9.59e-7, 6.57e-7, 3.93e-7, 1.82e-7, 4.12e-8, 1.21e-9, 2.32e-16, 5.14e-34, 1.40e-43]⟩,
   ⟨4096, 8, 1.41e-4, [55600, 59200, 62200, 64800, 67100, 69100, 71000, 72700, 74300, 75800, 77200, 78500, 79700, 80800, 81900, 82900, 83900, 85000, 86300, 91100, 119190],
    [6.371e-1, 4.912e-1, 3.541e-1, 2.328e-1, 1.405e-1, 7.804e-2, 4.094e-2, 1.959e-2, 8.835e-3, 3.612e-3, 1.449e-3, 5.758e-4, 2.199e-4, 8.683e-5, 3.808e-5, 1.990e-5, 1.308e-5, 1.038e-5, 9.567e-6, 9.011e-6, 7.737e-6, 6.754e-6, 5.938e-6, 5.231e-6, 4.608e-6, 4.067e-6, 3.56e-6, 3.10e-6, 2.68e-6, 2.28e-6, 1.91e-6, 1.57e-6, 1.26e-6, 9.74e-7, 7.03e-7, 4.67e-7, 2.52e-7, 7.24e-8, 3.94e-9, 7.03e-15]⟩,
   ⟨2048, 4, 7.17e-4, [32175, 34925, 37175, 39075, 40725, 42175, 43450, 44575, 45600, 46525, 47350, 48125, 48825, 49500, 50250, 51875, 59450, 67400, 69850],
    [6.197e-1, 4.727e-1, 3.337e-1, 2.166e-1, 1.295e-1, 7.085e-2, 3.605e-2, 1.728e-2, 7.637e-3, 3.166e-3, 1.217e-3, 4.564e-4, 1.660e-4, 5.868e-5, 2.059e-5, 7.926e-6, 3.435e-6, 1.810e-6, 1.227e-6, 9.994e-7, 9.568e-7, 9.011e-7, 7.421e-7, 6.215e-7, 5.230e-7, 4.401e-7, 3.684e-7, 3.057e-7, 2.51e-7, 2.03e-7, 1.60e-7, 1.22e-7, 8.78e-8, 5.75e-8, 3.22e-8, 1.20e-8, 1.24e-9, 1.02e-12, 2.28e-27, 9.65e-43]⟩,
   ⟨8192, 8, 2.81e-4, [79800, 85500, 90100, 94000, 97300, 100200, 102800, 105100, 107200, 109100, 110900, 112500, 114000, 115400, 116800, 118400, 122200, 142400, 162370],
    [6.437e-1, 4.977e-1, 3.567e-1, 2.346e-1, 1.435e-1, 8.007e-2, 4.107e-2, 1.949e-2, 8.574e-3, 3.570e-3, 1.360e-3, 4.884e-4, 1.755e-4, 5.989e-5, 2.070e-5, 7.582e-6, 3.260e-6, 1.748e-6, 1.198e-6, 9.994e-7, 9.568e-7, 9.011e-7, 7.411e-7, 6.239e-7, 5.296e-7, 4.499e-7, 3.827e-7, 3.238e-7, 2.72e-7, 2.26e-7, 1.84e-7, 1.47e-7, 1.12e-7, 8.11e-8, 5.39e-8, 3.04e-8, 1.12e-8, 1.09e-9, 4.37e-13, 2.19e-31]⟩]
/-- The share of keys that pass and the bits lost are those of Table 6 of specs/rime-capped-levers.md. The flip is rounded up. -/
def printed : List Printed := [⟨0.629, 3.64, 0.94, 1.0⟩, ⟨1.185, 2.27, 0.85, 1.5⟩, ⟨0.717, 3.11, 0.91, 1.0⟩, ⟨1.178, 2.04, 0.83, 1.5⟩]

/-- Off, the score of candidates, the filters, the admission and the key check. -/
structure Programs (r : Ints) where
  (off : Public → Bytes → Fin (2 ^ 16) → (Fin 256 → ZMod r.L0.toPNat') → Vec 5 ℤ)
  (rate : Public → Sets true r.m → Vec 6 ℤ → (Fin 256 → Challenge) → Fin 256 → ℕ)
  (passes : Challenge → Prop) (admits : Sets true r.m → Challenge → Prop)
  (check : Pair → (Fin r.nc → Option (Sets true r.m × Challenge)) → Prop)
/-- The centred place x of a in its cell, and the number of places of I that lie nearer to an edge than p, with the lower place first at a tie. -/
def within (a : ℤ) : ℤ := (a + 261888 - 1) % 523776 - (261888 - 1)
def nearer (I : Finset Place) (a : Vec 6 ℤ) (p : Place) : ℕ := #{p' ∈ I | toLex (-|2 * within (a p') - 1|, p') < toLex (-|2 * within (a p) - 1|, p)}
/-- Candidate n moves the place of number i below 8 across its nearer edge, for each set bit i of n. -/
def moves (I : Finset Place) (a : Vec 6 ℤ) (n : Fin 256) : Top := fun p =>
  if p ∈ I ∧ n.val.testBit (nearer I a p) then if 0 < within (a p) then 1 else -1 else 0
namespace Ints
variable (r : Ints)
def picked : Picks := picks.getD (r.number - 33) default
def shown : Printed := printed.getD (r.number - 33) default
def edge (b : ℕ) : ℕ := min b (r.L - b)
/-- The square of level z in the unit 2^-24. The levels of the key check come first. -/
def square (z : ℕ) : ℕ := if z < r.counts.length then r.lv + z * r.dl else r.picked.more.getD (z - r.counts.length) 0
/-- The values of a row, as in section 3 of the specification. -/
abbrev row (t : Programs r) : Row where
  T := r.T; m := r.m; J := 2 ^ 16; K := r.K; ns := r.ns; Qa := r.Qa; Q := r.Q; nc := r.nc; Z := 40
  L := r.L.toPNat'; L' := r.L'.toPNat'; L'' := r.L''.toPNat'; nK := 2 ^ 32
  V1 := 2 ^ 40 / r.b1; VA := 2 ^ 40 / r.bA; VB := 2 ^ 40 / r.bB
  NA := 2 ^ 64 / (r.cA * √(2 * π * (2 ^ 40 / r.bA)))
  NA' := 1.00201 / (523776 / r.L : ℕ)
  NB := 2 ^ 64 / (r.cB * √(2 * π * (2 ^ 40 * (r.bB - r.bA) / r.bB ^ 2)))
  score b := min ((r.edge b - r.d0) ^ 3) r.cap
  gain b := r.edge b
  S0 := r.S0; stock := false
  σ1 := √(r.X1 / 2 ^ 20); σ2 := √(r.X2 / 2 ^ 20); υ1 := 1 - r.f1 / 2 ^ 10; υ2 := 1 - r.f2 / 2 ^ 10
  M := exp (r.lm / 2 ^ 16); η := 1 / 4; P := 490
  pool1 := (1 - r.f1 / 2 ^ 10) ^ 2 * r.b1 * r.B1 / 2 ^ 48; pool2 := (1 - r.f2 / 2 ^ 10) ^ 2 * r.B2 / 2 ^ 40
  χ := r.chi; ϑ1 := r.a1 / 2 ^ 16 / (r.X1 / 2 ^ 20); ϑ2 := r.a2 / 2 ^ 16 / (r.X2 / 2 ^ 20)
  B := r.nr / 2 ^ 16; Ω0 := r.nr / 2 ^ 16 - log (r.fm / 2 ^ r.fe)
  level z := √(r.square z / 2 ^ 24); count z := r.counts.getD z 0
  centred := true; L0 := r.L0.toPNat'; V0 := 2 ^ 40 / r.b1; VW := 2 ^ 40 / r.bW
  NW := 2 ^ 64 / (r.cW * √(2 * π * (2 ^ 40 / r.bW)))
  NW' := 1.00044 / (523776 / r.L0 : ℕ)
  off := t.off; G := 256; g := r.ng.toPNat'; k := r.nk.toPNat'; moves I := moves I.1; fixed i := if i = 0 then 1 else 0
  rate := t.rate; passes := t.passes; admits := t.admits; check := t.check
def choice (nonce finer : ℝ) : Choice where
  ζ := 0.14; ε := 1 / 2 ^ 1500; δ := 1 / 2 ^ 300; ζ' := 1 / 2 ^ 8; g0 := 110
  a := r.picked.a; R := r.picked.R; Γ0 := r.picked.Γ0; d0 := 1 / 2 ^ 57; p z := r.picked.rates.getD z 0
  piece := 2816 / 2 ^ 80; nonce := nonce; finer := finer
/-- The exponent of the advantages, (1 - 1/a₀) (1 - 2^-14). -/
def power : ℝ := (1 - 1 / (r.picked.a * (1 - 1 / r.picked.R))) * (1 - 1 / 2 ^ 14)
end Ints
/-- The premises of Fit on the tests, at the levels that the key check reads. By FitShare, the share holds for filters that pass c' only if c' + c° has
weight 49, and there pass all that Filters does. -/
structure Programs.Sound {r : Ints} (t : Programs r) : Prop where
  passes : ∀ c, (r.row t).Fits c → c ∈ Ball ∧ Peak 490 (c - (r.row t).fixed)
  share : 1 / 2 ^ 11 ≤ fitShare (r.row t)
  admits : ∀ I c, t.admits I c → (r.row t).Admissible I c
  check : ∀ x s, t.check x s → (r.row t).excess (real x) ≤ 0 ∧
    ∀ z < r.counts.length, #{i | ∀ y ∈ s i, (r.row t).Over x ((r.row t).level z) y} ≤ (r.row t).count z

/-! ## Claims -/
/-- Each row meets the premises of Theorem 1. -/
def RowsFit : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ nonce finer, Fit (r.row t) (r.choice nonce finer)
/-- J p_ok ≤ 4, on 1,280 places. -/
def Offers : Prop := ∀ r ∈ rows, ∀ t : Programs r, offers (r.row t) ≤ 4
/-- The terms of the theorem, if the draws of an attempt cost at most 2^-59. At the advantage 2^-204, and at the printed share of keys that pass, the factor and
the exponent lose at most the printed bits. -/
def Losses : Prop := ∀ r ∈ rows, ∀ (t : Programs r) (nonce finer : ℝ), nonce + finer ≤ 1 / 2 ^ 59 →
  let ρ := r.row t; let κ := r.choice nonce finer; let s := r.shown
  κ.narrow ≤ 1 / 2 ^ 32 ∧ (ρ.Z + 1) / 2 ^ 130 + overTerm ρ ≤ 1 / 2 ^ 124 ∧ drawLoss κ ρ ≤ 1 / 2 ^ 24 ∧ endLoss κ ρ ≤ 1 / 2 ^ 98 ∧
    exp (drawLoss κ ρ + loss ρ κ / κ.a + endLoss κ ρ) ≤ 2 ^ (s.factor : ℝ) ∧ flip ρ .released ≤ 2 ^ (s.flip : ℝ) ∧
    2 ^ (s.factor : ℝ) * (1 / 2 ^ 204) ^ r.power / s.pass ≤ (2 : ℝ) ^ (s.lost - 204 : ℝ)
/-- **Theorem 1 in numbers,** at 2^128 calls of the hashes in all and 2^64 other moves. -/
def Figures : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ nonce finer : ℝ, nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Draws (r.row t), D.Near (r.choice nonce finer) → ∀ i w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
    hashes (r.row t) q n ≤ 2 ^ 128 → n ≤ 2 ^ 64 →
    chance D i w 𝒜 ≤ 1 / 2 ^ 189 + (1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (keyTerm D w (front D i 𝒜) ^ r.power +
      flip (r.row t) w * World.rom.stmsis65 (toTarget D (front D i 𝒜)) ^ r.power)) / D.passRate
end RimeCapped.Levers
