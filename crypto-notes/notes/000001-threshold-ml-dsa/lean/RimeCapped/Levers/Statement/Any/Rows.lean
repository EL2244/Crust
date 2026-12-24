import RimeCapped.Levers.Statement.Any.Bound
import RimeCapped.Levers.Statement.Rows
import RimeCapped.Statement.Any.Rows
/-! # Any T of N with levers: rows 41 to 49 in integers, and the bound in numbers

The rows are those of Tables 2 to 5 of specs/rime-capped-levers.md for any signer set, on the sharings of RimeCapped/Statement/Any/Rows. A row leaves the corrupt set and five
programs open: the claims hold for each corrupt set, each Off, each score and all tests that are sound. An admission and a check that refuse everything are sound too, so the claims say nothing
on how often a run succeeds. The reductions run these programs, so the figures have a meaning only for programs with a bound on their steps. All nine rows take grid pieces,
so their bound ends at MLWE with a rounded secret whose second width is 1.748 or 1.721, an assumption of its own (rung 3). -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function Real Common Levers.Row
open RimeCapped.Any (Shape threeOfFive fiveOfNine sevenOfTen)

/-! ## Rows -/
/-- The integers of a row: those that a row for a fixed set has, in the same order, then R1, R2 and the sharing. -/
structure Ints extends Levers.Ints where (R1 R2 : ℕ) (shape : Shape)
def rows : List Ints :=
  [⟨⟨41, 3, 514650000, 8389100, 18, 15,
    273, 673, 2545, 11414, 8, 16, 4, 35, 34, 7, 7, 12, 11907590406766723072, 11582319320848269312, 6961390699417698304,
    3, 80, 18834, 1, 1, 1, 1, 56, 379, 5700, 1462000, 1090000, 13469000000, 196270000000,
    181000, 312, 2739, 5177192, 52502, 33, 1000000, 7157, 118,
    [634000, 488000, 347000, 229000, 140000, 78700, 40900, 19800, 8950, 3840, 1550, 595, 220, 78, 27, 9, 3, 1, 1, 0]⟩,
    772706453, 12595574, threeOfFive⟩,
   ⟨⟨42, 3, 31037000, 3339700, 16, 14,
    263, 673, 2545, 11414, 8, 16, 4, 35, 30, 7, 7, 12, 11907590406766723072, 11582319320848269312, 6961390699417698304,
    3, 80, 18834, 8, 7, 1, 1, 963, 983, 12676, 32370000, 17540000, 215850000000, 3022500000000,
    70400, 2082, 2751, 7464108, 37109, 36, 1000000, 26688, 326,
    [684000, 544000, 403000, 276000, 173000, 102000, 54900, 27900, 13100, 5650, 2330, 917, 341, 121, 41, 14, 5, 2, 1, 0]⟩,
    46599612, 5014297, threeOfFive⟩,
   ⟨⟨43, 3, 29183000, 3204700, 16, 14,
    263, 673, 2545, 11414, 8, 16, 3, 27, 30, 7, 7, 9, 11907590406766723072, 11582319320848269312, 9281778914678276096,
    3, 80, 18834, 6, 5, 1, 1, 1024, 1024, 15402, 2354000000, 1121000000, 0, 0,
    67000, 2107, 2726, 7471767, 55854, 36, 1000000, 28070, 343,
    [714000, 572000, 427000, 293000, 185000, 109000, 58700, 29100, 13600, 5930, 2470, 959, 350, 123, 42, 14, 5, 2, 1, 0]⟩,
    43815977, 4811605, threeOfFive⟩,
   ⟨⟨44, 5, 46265000, 4319700, 16, 15,
    395, 1527, 3807, 15229, 12, 22, 3, 37, 30, 7, 8, 11, 11956779440389488640, 10308773733724389376, 7936531316596736000,
    4, 200, 51549, 6, 5, 1, 1, 646, 760, 13517, 3266000, 1123000, 13876000000, 279420000000,
    52600, 1934, 2874, 7660255, 34628, 35, 1000000, 36679, 436,
    [701000, 564000, 420000, 290000, 186000, 110000, 60400, 30400, 14600, 6500, 2700, 1080, 406, 150, 54, 19, 7, 3, 1, 1, 0]⟩,
    85724669, 8003996, fiveOfNine⟩,
   ⟨⟨45, 5, 29878000, 3259100, 16, 14,
    382, 1527, 3807, 13744, 12, 22, 3, 38, 30, 7, 8, 11, 11956779440389488640, 10308773733724389376, 7679211622228361216,
    4, 200, 51549, 9, 7, 2, 2, 1000, 1007, 18145, 85060000, 18230000, 224340000000, 4357300000000,
    42400, 2333, 2971, 8368648, 60318, 38, 1000000, 49749, 561,
    [737000, 606000, 462000, 322000, 209000, 126000, 69600, 35900, 17300, 7820, 3360, 1390, 546, 206, 75, 27, 10, 4, 2, 1, 0]⟩,
    55361108, 6038804, fiveOfNine⟩,
   ⟨⟨46, 5, 28296000, 3107300, 16, 14,
    382, 1527, 2715, 13744, 12, 16, 4, 44, 40, 7, 7, 11, 11956779440389488640, 11957500907054432256, 7516930971708162048,
    3, 80, 18834, 8, 6, 2, 2, 1024, 1024, 20483, 6630000000, 1221000000, 0, 0,
    45600, 2492, 2832, 8386686, 33493, 39, 10000000, 46264, 588,
    [6860000, 5370000, 3890000, 2580000, 1560000, 862000, 438000, 208000, 91900, 37200, 14200, 5150, 1800, 575, 181, 55, 17, 5, 2, 1, 0]⟩,
    52429812, 5757533, fiveOfNine⟩,
   ⟨⟨47, 7, 43823000, 4224000, 16, 15,
    517, 2138, 4810, 19241, 16, 22, 4, 54, 30, 8, 7, 12, 10621663113533980672, 11580366494474960896, 6690710101706276864,
    4, 200, 51549, 6, 5, 2, 2, 682, 777, 15708, 7149000, 1185000, 14648000000, 373030000000,
    41400, 2106, 2943, 8050637, 37830, 37, 1000000, 48987, 574,
    [680000, 542000, 400000, 273000, 173000, 99800, 53500, 26800, 12600, 5430, 2250, 884, 336, 122, 44, 16, 6, 2, 1, 1, 0]⟩,
    81308171, 7837111, sevenOfTen⟩,
   ⟨⟨48, 7, 29820000, 3257200, 16, 14,
    501, 2138, 4810, 19241, 16, 22, 4, 54, 30, 8, 7, 12, 10621663113533980672, 11580366494474960896, 6690710101706276864,
    4, 200, 51549, 8, 6, 4, 4, 1002, 1008, 20796, 208800000, 18980000, 233580000000, 5933400000000,
    32200, 2332, 2971, 8415570, 61311, 39, 10000000, 65835, 766,
    [6580000, 5160000, 3700000, 2470000, 1520000, 863000, 454000, 221000, 99900, 42000, 17200, 6510, 2360, 814, 278, 91, 29, 9, 3, 1, 1, 0]⟩,
    55327332, 6043333, sevenOfTen⟩,
   ⟨⟨49, 7, 28296000, 3107300, 16, 14,
    485, 2138, 4810, 17453, 16, 22, 3, 40, 30, 8, 7, 10, 10621663113533980672, 11580366494474960896, 8645219295933759488,
    4, 200, 51549, 10, 7, 6, 4, 1024, 1024, 23920, 19640000000, 1249000000, 0, 0,
    33700, 2341, 2968, 8423018, 40774, 37, 50000000, 63000, 714,
    [32500000, 25400000, 18200000, 12200000, 7400000, 4200000, 2210000, 1080000, 491000, 213000, 85800, 32800, 12200, 4350, 1490, 486, 156, 49, 15, 5, 2, 1, 0]⟩,
    52499738, 5765212, sevenOfTen⟩]
/-- The order a and the split R are those of Table 6 of specs/rime-capped-levers.md, and so are the share of runs in which all checks pass and the bits lost. -/
def picks : List Picks :=
  [⟨1024, 4, 1.002e-4, [10850, 11950, 12850, 13600, 14250, 14800, 15300, 15750, 16150, 16500, 16850, 17150, 17450, 17700, 17950, 18200, 18450, 18750, 19600, 23450, 26880],
    [6.406e-1, 4.949e-1, 3.536e-1, 2.348e-1, 1.448e-1, 8.244e-2, 4.367e-2, 2.177e-2, 1.031e-2, 4.750e-3, 2.153e-3, 9.936e-4, 4.895e-4, 2.678e-4, 1.703e-4, 1.264e-4, 1.074e-4, 9.917e-5, 9.917e-5, 9.305e-5, 7.768e-5, 6.598e-5, 5.643e-5, 4.849e-5, 4.163e-5, 3.584e-5, 3.061e-5, 2.592e-5, 2.2e-5, 1.9e-5, 1.5e-5, 1.2e-5, 8.7e-6, 6.3e-6, 4.1e-6, 2.1e-6, 5.9e-7, 4.0e-8, 4.3e-12, 3.9e-30]⟩,
   ⟨4096, 8, 4.772e-5, [36600, 39300, 41500, 43300, 44900, 46300, 47500, 48600, 49600, 50500, 51400, 52200, 53000, 53700, 54400, 55100, 55700, 56400, 57300, 61200, 79240],
    [6.904e-1, 5.509e-1, 4.098e-1, 2.822e-1, 1.783e-1, 1.062e-1, 5.808e-2, 3.022e-2, 1.472e-2, 6.738e-3, 3.054e-3, 1.396e-3, 6.594e-4, 3.394e-4, 1.995e-4, 1.398e-4, 1.143e-4, 1.035e-4, 9.917e-5, 9.358e-5, 7.847e-5, 6.729e-5, 5.821e-5, 5.079e-5, 4.422e-5, 3.848e-5, 3.358e-5, 2.911e-5, 2.6e-5, 2.2e-5, 1.8e-5, 1.5e-5, 1.2e-5, 8.9e-6, 6.3e-6, 3.9e-6, 2.0e-6, 4.8e-7, 1.8e-8, 1.4e-15]⟩,
   ⟨8192, 8, 8.704e-7, [39000, 41800, 44000, 45800, 47300, 48600, 49800, 50900, 51900, 52800, 53700, 54500, 55300, 56000, 56700, 57400, 58100, 58800, 59600, 61300, 84190],
    [7.202e-1, 5.788e-1, 4.338e-1, 2.993e-1, 1.904e-1, 1.134e-1, 6.198e-2, 3.146e-2, 1.525e-2, 7.043e-3, 3.213e-3, 1.447e-3, 6.717e-4, 3.426e-4, 2.015e-4, 1.398e-4, 1.143e-4, 1.035e-4, 9.917e-5, 9.326e-5, 7.604e-5, 6.502e-5, 5.637e-5, 4.932e-5, 4.346e-5, 3.839e-5, 3.373e-5, 2.947e-5, 2.6e-5, 2.3e-5, 1.9e-5, 1.6e-5, 1.3e-5, 1.1e-5, 7.7e-6, 5.3e-6, 3.0e-6, 1.2e-6, 1.4e-7, 1.7e-10]⟩,
   ⟨2048, 8, 2.424e-4, [51200, 55400, 58700, 61400, 63700, 65600, 67300, 68800, 70100, 71300, 72400, 73400, 74300, 75100, 75900, 76700, 77600, 79300, 88100, 107030],
    [7.074e-1, 5.709e-1, 4.269e-1, 2.964e-1, 1.915e-1, 1.144e-1, 6.377e-2, 3.285e-2, 1.633e-2, 7.680e-3, 3.486e-3, 1.603e-3, 7.532e-4, 3.895e-4, 2.282e-4, 1.553e-4, 1.235e-4, 1.102e-4, 1.020e-4, 1.015e-4, 9.451e-5, 7.669e-5, 6.371e-5, 5.354e-5, 4.524e-5, 3.820e-5, 3.241e-5, 2.725e-5, 2.273e-5, 1.9e-5, 1.6e-5, 1.3e-5, 9.3e-6, 6.8e-6, 4.6e-6, 2.7e-6, 1.1e-6, 1.6e-7, 8.5e-10, 8.9e-22]⟩,
   ⟨4096, 8, 2.630e-5, [67200, 71700, 75300, 78300, 80900, 83200, 85300, 87200, 89000, 90600, 92100, 93500, 94900, 96200, 97400, 98600, 99800, 101200, 104600, 139110],
    [7.431e-1, 6.128e-1, 4.690e-1, 3.286e-1, 2.147e-1, 1.307e-1, 7.319e-2, 3.855e-2, 1.918e-2, 9.107e-3, 4.229e-3, 1.974e-3, 9.374e-4, 4.740e-4, 2.664e-4, 1.736e-4, 1.322e-4, 1.138e-4, 1.063e-4, 1.020e-4, 9.506e-5, 7.968e-5, 6.846e-5, 5.950e-5, 5.205e-5, 4.561e-5, 3.993e-5, 3.477e-5, 3.011e-5, 2.6e-5, 2.2e-5, 1.9e-5, 1.5e-5, 1.2e-5, 8.7e-6, 6.0e-6, 3.5e-6, 1.4e-6, 1.4e-7, 2.9e-11]⟩,
   ⟨16384, 16, 9.136e-7, [65100, 69700, 73100, 75900, 78300, 80400, 82200, 83900, 85400, 86800, 88100, 89300, 90400, 91500, 92500, 93500, 94500, 95700, 99000, 131480],
    [6.881e-1, 5.392e-1, 3.912e-1, 2.600e-1, 1.576e-1, 8.744e-2, 4.471e-2, 2.144e-2, 9.616e-3, 3.994e-3, 1.592e-3, 6.212e-4, 2.455e-4, 9.750e-5, 4.369e-5, 2.301e-5, 1.505e-5, 1.172e-5, 1.063e-5, 1.020e-5, 9.527e-6, 7.647e-6, 6.414e-6, 5.506e-6, 4.759e-6, 4.121e-6, 3.565e-6, 3.090e-6, 2.644e-6, 2.3e-6, 1.9e-6, 1.6e-6, 1.3e-6, 9.8e-7, 7.1e-7, 4.8e-7, 2.7e-7, 9.5e-8, 8.7e-9, 1.2e-12]⟩,
   ⟨2048, 8, 2.852e-4, [66900, 71800, 75700, 79000, 81800, 84300, 86600, 88600, 90400, 92100, 93600, 95000, 96300, 97500, 98700, 99800, 101000, 102600, 109900, 139150],
    [6.865e-1, 5.490e-1, 4.069e-1, 2.793e-1, 1.783e-1, 1.041e-1, 5.669e-2, 2.911e-2, 1.422e-2, 6.515e-3, 2.974e-3, 1.363e-3, 6.583e-4, 3.453e-4, 2.089e-4, 1.480e-4, 1.204e-4, 1.063e-4, 1.020e-4, 1.019e-4, 9.488e-5, 7.935e-5, 6.742e-5, 5.795e-5, 4.995e-5, 4.319e-5, 3.717e-5, 3.166e-5, 2.689e-5, 2.3e-5, 1.9e-5, 1.6e-5, 1.2e-5, 9.0e-6, 6.4e-6, 3.9e-6, 1.9e-6, 4.3e-7, 1.3e-8, 1.9e-16]⟩,
   ⟨8192, 8, 7.105e-5, [91600, 98400, 103700, 108100, 111800, 115000, 117800, 120300, 122600, 124700, 126600, 128400, 130000, 131500, 133000, 134500, 136700, 147300, 184190],
    [6.601e-1, 5.182e-1, 3.722e-1, 2.489e-1, 1.536e-1, 8.754e-2, 4.632e-2, 2.276e-2, 1.044e-2, 4.491e-3, 1.909e-3, 7.695e-4, 3.100e-4, 1.277e-4, 5.777e-5, 2.941e-5, 1.780e-5, 1.294e-5, 1.102e-5, 1.020e-5, 1.020e-5, 9.560e-6, 7.743e-6, 6.456e-6, 5.456e-6, 4.628e-6, 3.934e-6, 3.336e-6, 2.816e-6, 2.354e-6, 2.0e-6, 1.6e-6, 1.3e-6, 9.0e-7, 6.3e-7, 3.9e-7, 1.8e-7, 3.9e-8, 8.3e-10, 1.3e-18]⟩,
   ⟨16384, 16, 1.349e-6, [89100, 95700, 100600, 104600, 107900, 110800, 113400, 115700, 117800, 119800, 121600, 123300, 124900, 126400, 127900, 129700, 134400, 177930],
    [6.510e-1, 5.090e-1, 3.650e-1, 2.449e-1, 1.487e-1, 8.455e-2, 4.461e-2, 2.189e-2, 1.002e-2, 4.390e-3, 1.799e-3, 7.076e-4, 2.760e-4, 1.067e-4, 4.184e-5, 1.719e-5, 7.975e-6, 4.373e-6, 2.909e-6, 2.343e-6, 2.126e-6, 2.040e-6, 1.910e-6, 1.501e-6, 1.240e-6, 1.046e-6, 8.885e-7, 7.591e-7, 6.458e-7, 5.448e-7, 4.559e-7, 3.8e-7, 3.0e-7, 2.4e-7, 1.8e-7, 1.2e-7, 6.5e-8, 2.5e-8, 2.1e-9, 1.8e-13]⟩]
def printed : List Printed :=
  [⟨0.640, 3.59, 0.95, 1.0⟩, ⟨1.238, 2.51, 0.89, 1.5⟩, ⟨1.262, 2.26, 0.93, 1.5⟩, ⟨1.240, 2.98, 0.92, 1.5⟩, ⟨1.300, 2.05, 0.94, 1.5⟩, ⟨0.860, 1.90, 0.94, 1.0⟩, ⟨1.263, 2.24, 0.94, 1.5⟩, ⟨1.308, 1.88, 0.91, 1.5⟩, ⟨0.815, 1.71, 0.91, 1.0⟩]

/-- Off, the score of candidates, the filters, the admission and the check on one rest. -/
structure Programs (r : Ints) where
  (off : Public → Bytes → Fin (2 ^ 16) → (Fin 256 → ZMod r.L0.toPNat') → Vec 5 ℤ)
  (rate : Public → Sets true r.m → Vec 6 ℤ → (Fin 256 → Challenge) → Fin 256 → ℕ)
  (passes : Challenge → Prop) (admits : Sets true r.m → Challenge → Prop)
  (check : Centre → (Fin r.nc → Option (Sets true r.m × Challenge)) → Prop)
namespace Ints
variable (r : Ints)
def picked : Picks := picks.getD (r.number - 41) default
def shown : Printed := printed.getD (r.number - 41) default
/-- The square of ν_δ, for c' of 48 terms. -/
def rounding : ℚ :=
  (490 * 1280 * r.f1 ^ 2 * r.b1 + r.f2 ^ 2 * (490 * (1280 * r.bA + 256 * r.bW) + min (490 * 1280) (48 ^ 2 * 5 * r.m) * (r.bB - r.bA)) : ℕ) / 2 ^ 82
/-- The values of a row. They are those of a row for a fixed set but for the widths of a rest, η, the simulator's bounds and the levels. -/
abbrev row (t : Programs r) : Row :=
  { r.toInts.row ⟨t.off, t.rate, t.passes, t.admits, fun x => t.check (real x)⟩ with
    σ1 := √(r.shape.m0 * (r.X1 / 2 ^ 20)), σ2 := √(r.shape.m0 * (r.X2 / 2 ^ 20))
    ϑ1 := r.a1 / 2 ^ 16 / (r.shape.m0 * (r.X1 / 2 ^ 20)), ϑ2 := r.a2 / 2 ^ 16 / (r.shape.m0 * (r.X2 / 2 ^ 20))
    η := if r.f1 = 1024 ∧ r.f2 = 1024 then 0 else 1 / 4
    NA' := 1.0017 / (523776 / r.L : ℕ), NW' := 1.0015 / (523776 / r.L0 : ℕ)
    level z := if z < r.counts.length then √((r.lv + z * r.dl) / 2 ^ 24) + √r.rounding
      else √(r.picked.more.getD (z - r.counts.length) 0 / 2 ^ 24) }
/-- The row with its sharing, at the corrupt set C. The same constants bound the normalisers for each number of nonces. -/
abbrev sharing (t : Programs r) (C : {U : Finset (Fin r.shape.N) // #U = r.T - 1}) : Sharing where
  ρ := r.row t; N := r.shape.N; stock := false
  σ1 := √(r.X1 / 2 ^ 20); σ2 := √(r.X2 / 2 ^ 20); γ := r.shape.gam / 2 ^ 8
  sizes := (r.shape.sizes.map (·.1)).toFinset
  v k := ((r.shape.sizes.lookup k).elim 0 (·.1) : ℕ) / 2 ^ 8
  weight k k' := ((r.shape.sizes.lookup k).elim 0 (·.2.getD (k' - 1) 0) : ℕ) / 2 ^ 12
  check := t.check; C := C; bound _ := ((r.row t).NA', (r.row t).NW'); bound' _ := ((r.row t).NA', (r.row t).NW')
def choice (nonce finer : ℝ) : Choice :=
  { r.toInts.choice nonce finer with a := r.picked.a, R := r.picked.R, Γ0 := r.picked.Γ0, p z := r.picked.rates.getD z 0 }
/-- The exponent of the advantages, (1 - 1/a₀) (1 - 2^-14). -/
def power : ℝ := (1 - 1 / (r.picked.a * (1 - 1 / r.picked.R))) * (1 - 1 / 2 ^ 14)
/-- The widths of the rounded secret that the claims print for a row. -/
def hat : ℚ × ℚ := if r.shown.lost = 1.5 then (5.275, 1.748) else (5.194, 1.721)
end Ints
/-- The premises of Fit on the tests, at the levels that the key check reads. -/
structure Programs.Sound {r : Ints} (t : Programs r) : Prop where
  passes : ∀ c, (r.row t).Fits c → c ∈ Ball ∧ Peak 490 (c - (r.row t).fixed)
  share : 1 / 2 ^ 11 ≤ fitShare (r.row t)
  admits : ∀ I c, t.admits I c → (r.row t).Admissible I c
  check : ∀ x s, t.check x s → (r.row t).excess x ≤ 0 ∧ ∀ z < r.counts.length,
    #{i | ∀ y ∈ s i, t.admits y.1 y.2 ∧ (r.row t).level z < (r.row t).nu y.1 y.2 x} ≤ (r.row t).count z

/-! ## Claims -/
/-- Each row meets the premises of Theorem 1. -/
def RowsFit : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ C nonce finer, Fit (r.sharing t C) (r.choice nonce finer) r.shape.ℓ
/-- J p_ok ≤ 4, on 1,280 places. -/
def Offers : Prop := ∀ r ∈ rows, ∀ t : Programs r, offers (r.row t) ≤ 4
/-- R_b is 2^20 times the variance of a rest, rounded up. The term for the key is read at the printed widths or above them. -/
def Widths : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C, let G := r.sharing t C
  (⌈2 ^ 20 * G.ρ.σ1 ^ 2⌉₊ = r.R1 ∧ ⌈2 ^ 20 * G.ρ.σ2 ^ 2⌉₊ = r.R2) ∧
    r.hat.1 ≤ √(kept G.σ1 (holders G * G.ρ.pool1) - 1 / 2 ^ 18) ∧ r.hat.2 ≤ √(kept G.σ2 (holders G * G.ρ.pool2) - 1 / 2 ^ 18)
/-- The terms of the theorem, if the draws of an attempt cost at most 2^-59. At the advantage 2^-204, and at the printed share of runs in which all checks pass, the factor
and the exponent lose at most the printed bits. This share is an estimate of specs/rime-capped-levers.md, and no claim joins it to a chance. ε_n is shown at
2^-32, and the 2^-40 of its Table 6 is not. The bits are
priced on one power term of Figures, without the flip and far under its constant 2^-124. -/
def Losses : Prop := ∀ r ∈ rows, ∀ (t : Programs r) C (nonce finer : ℝ), nonce + finer ≤ 1 / 2 ^ 59 →
  let G := r.sharing t C; let κ := r.choice nonce finer; let s := r.shown
  κ.narrow ≤ 1 / 2 ^ 32 ∧ goodTerm κ G + overTerm r.shape.ℓ G ≤ 1 / 2 ^ 124 ∧ drawLoss κ G ≤ 1 / 2 ^ 20 ∧ endLoss κ G ≤ 1 / 2 ^ 98 ∧
    exp (drawLoss κ G + loss G κ / κ.a + endLoss κ G) ≤ 2 ^ (s.factor : ℝ) ∧ flip G.ρ .released ≤ 2 ^ (s.flip : ℝ) ∧
    2 ^ (s.factor : ℝ) * (1 / 2 ^ 204) ^ r.power / s.pass ≤ (2 : ℝ) ^ (s.lost - 204 : ℝ)
/-- **Theorem 1 for any signer set in numbers,** at 2^128 calls of the hashes in all and 2^64 other moves. The chance is that of a win together with passed checks in one
run on an ideal key. With key generation and 2^24 runs proofs/rime-capped-any.md has a constant under 2^-95, and code/calc/variants/rime_levers_integers.py
keeps it there at these rows. It is led by guesses of
32-byte secrets, which an ideal key does not have and which pass 2^-124 at one run. There the number
of runs also multiplies both advantages, and those against ML-KEM, the identity signatures and F join. -/
def Figures : Prop := ∀ r ∈ rows, ∀ t : Programs r, t.Sound → ∀ C (nonce finer : ℝ), nonce + finer ≤ 1 / 2 ^ 59 →
  ∀ D : Draws (r.sharing t C), D.Near (r.choice nonce finer) → ∀ w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
    hashes (r.sharing t C) q n ≤ 2 ^ 128 → n ≤ 2 ^ 64 →
    chance D w 𝒜 ≤ 1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (keyTerm D w (front D 𝒜) ^ r.power +
      flip (r.row t) w * World.rom.stmsis65 (toTarget D (front D 𝒜)) ^ r.power)
end RimeCapped.Levers.Any
