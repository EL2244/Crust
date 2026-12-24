import Refine.Glaze.Statement.Parts.Pins
import Refine.Glaze.Statement.Parts.Rows
import Refine.Glaze.Statement.Parts.Nonce
/-! # The numbered rows (section 2 of specs/glaze-centred.md) -/
noncomputable section
namespace Refine.Glaze.Wide
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical

/-- The format and the widths of a key in thousandths. -/
abbrev Class := params.Format × List ℤ
def c65 : Class := (.MlDsa65, [7200, 1475])
def one87 : Class := (.MlDsa87, [1000, 1000])
def rime87 : Class := (.MlDsa87, [1000, 663])
/-- A row as the tables print it: the class, then number, T, N, T', bits, dev1, dev2, dev0, B, Lambda, chain, K_b and bar. -/
def shown (r : params.Row) : Class × List ℤ := ((r.format, ints r.widths.val), [r.number.val, r.t.val, r.n.val, r.signers.val,
  r.cell_bits.val, r.dev1.val, r.dev2.val, r.dev0.val, r.b.val, r.level.val, r.chain.val, r.per_block.val, r.bar.val])
/-- Table 1: number, T, N, T', dev1, dev2, dev0, B, Lambda, chain, K_b and bar, with cells of 11 bits. -/
def centred : List (Class × List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) :=
  [(c65, [(1, 5, 7, 5, 112500, 24000, 45000, 798, 1751, 11, 6, 4038), (2, 6, 9, 6, 117500, 25000, 50000, 880, 2090, 12, 8, 3984),
    (3, 7, 10, 7, 115000, 25000, 50000, 969, 2465, 13, 12, 3997), (4, 8, 12, 8, 120000, 25500, 50000, 1045, 2826, 14, 17, 3945),
    (5, 9, 13, 9, 120000, 26000, 55000, 1106, 3161, 15, 24, 3906), (6, 11, 15, 11, 125000, 27000, 50000, 1197, 3764, 17, 44, 3764),
    (7, 13, 19, 13, 130000, 28000, 50000, 1327, 4518, 19, 95, 3553), (8, 13, 19, 14, 125000, 26500, 55000, 1084, 3846, 17, 48, 3807),
    (9, 13, 19, 16, 120000, 25500, 55000, 890, 3392, 16, 31, 3940), (10, 13, 19, 19, 117500, 25000, 45000, 758, 3164, 15, 24, 3983),
    (11, 14, 20, 14, 130000, 28000, 50000, 1384, 4881, 20, 136, 3554), (12, 17, 25, 17, 135000, 29000, 60000, 1533, 5930, 23, 388, 3212),
    (13, 17, 25, 18, 130000, 28000, 50000, 1250, 5005, 20, 154, 3574), (14, 17, 25, 19, 127500, 27500, 55000, 1107, 4570, 19, 100, 3645),
    (15, 17, 25, 21, 125000, 26500, 50000, 961, 4189, 18, 68, 3824), (16, 17, 25, 25, 122500, 26000, 50000, 810, 3877, 17, 50, 3892),
    (17, 8, 8, 8, 112500, 24000, 50000, 774, 2102, 12, 8, 4036), (18, 12, 12, 12, 117500, 25500, 50000, 905, 2986, 15, 20, 3950),
    (19, 16, 16, 16, 122500, 26500, 50000, 1012, 3844, 17, 48, 3851), (20, 17, 17, 17, 125000, 26500, 55000, 1032, 4038, 18, 58, 3815),
    (21, 20, 20, 20, 127500, 27500, 55000, 1094, 4635, 19, 106, 3664)]),
   (one87, [(22, 13, 19, 13, 110000, 25000, 50000, 966, 3312, 16, 28, 3770), (23, 17, 25, 17, 110000, 26500, 50000, 1100, 4297, 18, 76, 3402),
    (24, 17, 17, 17, 105000, 24000, 45000, 748, 2952, 15, 20, 3924)]),
   (rime87, [(25, 13, 19, 13, 105000, 23000, 45000, 715, 2468, 13, 12, 4005), (26, 17, 25, 17, 110000, 24500, 45000, 806, 3175, 15, 25, 3858),
    (27, 17, 25, 25, 100000, 21500, 45000, 452, 2212, 13, 9, 4064), (28, 17, 17, 17, 105000, 22500, 40000, 550, 2189, 13, 9, 4032)])]
/-- Table 2: number, T, N, T', bits, dev1, dev2, B, Lambda, chain and K_b. -/
def plain : List (Class × List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) :=
  [(c65, [(101, 5, 7, 5, 10, 115000, 20250, 910, 2000, 12, 8), (102, 6, 9, 6, 10, 117500, 20750, 1030, 2440, 13, 12),
    (103, 7, 10, 7, 10, 120000, 21250, 1100, 2790, 14, 18), (104, 8, 12, 8, 10, 122500, 22000, 1190, 3210, 15, 28),
    (105, 9, 13, 9, 10, 125000, 22500, 1250, 3560, 16, 41), (106, 11, 15, 11, 10, 127500, 23500, 1360, 4260, 18, 90),
    (107, 13, 19, 13, 10, 132500, 24250, 1520, 5150, 21, 249), (108, 13, 19, 19, 11, 120000, 21250, 858, 3569, 16, 39),
    (109, 14, 20, 14, 10, 132500, 24750, 1570, 5520, 22, 375), (110, 17, 25, 18, 11, 132500, 24000, 1399, 5583, 22, 372),
    (111, 17, 25, 25, 11, 122500, 22000, 931, 4435, 19, 95), (112, 8, 8, 8, 10, 115000, 20500, 890, 2410, 13, 12),
    (113, 12, 12, 12, 10, 122500, 22000, 1040, 3420, 16, 35), (114, 16, 16, 16, 10, 127500, 23250, 1160, 4390, 19, 100),
    (115, 20, 20, 20, 10, 130000, 24500, 1260, 5310, 21, 296)]),
   (one87, [(116, 13, 19, 13, 11, 115000, 22750, 1115, 3812, 17, 59), (117, 17, 25, 17, 11, 120000, 23750, 1287, 5006, 20, 228)]),
   (rime87, [(118, 13, 19, 13, 11, 112500, 21250, 808, 2781, 14, 18), (119, 13, 19, 19, 11, 105000, 19500, 466, 1975, 12, 8),
    (120, 17, 25, 17, 11, 120000, 22750, 908, 3565, 16, 47), (121, 17, 25, 25, 11, 107500, 20250, 496, 2418, 13, 12),
    (122, 17, 17, 17, 11, 110000, 20750, 619, 2456, 13, 13)])]

/-- **The numbered rows of the crate are those of Tables 1 and 2.** -/
def Tabled : Prop := list.ROWS ⦃ a => a.val.map shown =
  (centred.flatMap fun (c, rows) => rows.map fun (i, t, n, s, d₁, d₂, d₀, b, l, h, k, bar) =>
    (c, [i, t, n, s, 11, d₁, d₂, d₀, b, l, h, k, bar])) ++
  plain.flatMap fun (c, rows) => rows.map fun (i, t, n, s, bits, d₁, d₂, b, l, h, k) =>
    (c, [i, t, n, s, bits, d₁, d₂, 0, b, l, h, k, 0]) ⦄
/-- **params::derive** gives the numbers of each numbered row, in the ranges that the other claims ask. The 31 rows of Glaze's
own tables have no number and are not centred. -/
def RowsHold : Prop := (∀ r, IsListed r → params.derive r ⦃ d => Derives r d ∧ Sized r d ⦄) ∧
  ∀ r, IsRow r → r.number.val = 0 ∧ r.dev0.val = 0
/-- **list::row** finds the row of a number, and **list::scale** is lcm(1, ..., N - T + 1), at most 2,520. -/
def Finds : Prop := (∀ n, list.row n ⦃ o => ∀ r, o = some r ↔ IsListed r ∧ r.number = n ⦄) ∧
  ∀ r, IsListed r → list.scale r ⦃ d => d.val = (Finset.Icc 1 (r.n.val - r.t.val + 1)).lcm id ∧ d.val ≤ 2520 ⦄

/-- Witness: at each centred row some key has the row's three variances, the third one of its own, and lies in the ranges KeyIn. -/
def Met : Prop := ∀ r d, IsListed r → r.dev0.val ≠ 0 → params.derive r = .ok d → ∃ t : Nonce.Rest,
  [t.v₁, t.v₂, t.v₀] = (pairs [d.var1, d.var2, d.var0]).map (fun v => ((v.1 - 16 ^ 2 * v.2).toNat, v.2.toNat)) ∧ t.v₀ ≠ t.v₂ ∧
  Nonce.KeyIn (Mldsa.par (setOf r.format)).l (Mldsa.par (setOf r.format)).k t

def Claim : Prop := Tabled ∧ RowsHold ∧ Finds

end Refine.Glaze.Wide
