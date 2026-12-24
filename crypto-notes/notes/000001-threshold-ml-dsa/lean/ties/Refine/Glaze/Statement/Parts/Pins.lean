import Refine.Glaze.Statement.Parts.Normal
import Refine.Glaze.Statement.Parts.Steer
/-! # The rows, the ends of the shells and the weight of a challenge -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R real sampleInBall)
open Mldsa (read used)

/-- A row as the specification prints it: T, N, T', dev1, dev2, B in ten-thousandths, Lambda in thousandths of a nat, the
chain and K_b, after the format, the widths of the key in thousandths and the bits of a cell. -/
def printed (r : params.Row) : params.Format × List ℤ × ℕ × List ℤ :=
  (r.format, ints r.widths.val, r.cell_bits.val,
    [r.t.val, r.n.val, r.signers.val, r.dev1.val, r.dev2.val, r.b.val, r.level.val, r.chain.val, r.per_block.val])
/-- Table 1: T, N, dev1, dev2, B in thousandths, Lambda in hundredths, the chain and K_b. -/
def table1 : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(5, 7, 115000, 20250, 91, 200, 12, 8), (6, 9, 117500, 20750, 103, 244, 13, 12), (7, 10, 120000, 21250, 110, 279, 14, 18),
   (8, 12, 122500, 22000, 119, 321, 15, 28), (9, 13, 125000, 22500, 125, 356, 16, 41),
   (11, 15, 127500, 23500, 136, 426, 18, 90), (13, 19, 132500, 24250, 152, 515, 21, 249),
   (14, 20, 132500, 24750, 157, 552, 22, 375), (8, 8, 115000, 20500, 89, 241, 13, 12),
   (12, 12, 122500, 22000, 104, 342, 16, 35), (16, 16, 127500, 23250, 116, 439, 19, 100),
   (20, 20, 130000, 24500, 126, 531, 21, 296)]
/-- Table 3 at ML-DSA-87, on keys of widths (1.0, 0.663) and (1.0, 1.0). -/
def table3a : List (List ℤ) :=
  [[5, 5, 5, 105000, 18500, 388, 856, 9, 3], [8, 8, 8, 105000, 19000, 468, 1280, 10, 4],
   [17, 17, 17, 110000, 20750, 619, 2456, 13, 13], [5, 7, 5, 105000, 19250, 473, 1041, 9, 3],
   [5, 7, 6, 105000, 18500, 393, 941, 9, 3], [5, 7, 7, 105000, 18250, 354, 913, 9, 3],
   [13, 19, 13, 112500, 21250, 808, 2781, 14, 18], [13, 19, 19, 105000, 19500, 466, 1975, 12, 8],
   [17, 25, 17, 120000, 22750, 908, 3565, 16, 47], [17, 25, 25, 107500, 20250, 496, 2418, 13, 12]]
def table3b : List (List ℤ) := [[13, 19, 13, 115000, 22750, 1115, 3812, 17, 59], [17, 25, 17, 120000, 23750, 1287, 5006, 20, 228]]
/-- Table 3 at ML-DSA-65. -/
def table3c : List (List ℤ) :=
  [[5, 7, 5, 120000, 21000, 862, 1890, 12, 7], [5, 7, 6, 117500, 20500, 690, 1642, 11, 6],
   [5, 7, 7, 115000, 20250, 613, 1567, 11, 5], [13, 19, 13, 130000, 23500, 1515, 5141, 21, 222],
   [13, 19, 19, 120000, 21250, 858, 3569, 16, 39], [17, 25, 18, 132500, 24000, 1399, 5583, 22, 372],
   [17, 25, 25, 122500, 22000, 931, 4435, 19, 95]]

/-- **The rows of the crate are those of Tables 1 and 3** of specs/glaze.md. -/
def Tabled : Prop :=
  params.ROWS ⦃ a => a.val.map printed = table1.map fun (t, n, d₁, d₂, b, l, c, k) =>
    (.MlDsa65, [7200, 1475], 10, [t, n, t, d₁, d₂, 10 * b, 10 * l, c, k]) ⦄ ∧
  params.ROWS_87 ⦃ a => a.val.map printed =
    table3a.map (.MlDsa87, [1000, 663], 11, ·) ++ table3b.map (.MlDsa87, [1000, 1000], 11, ·) ⦄ ∧
  params.ROWS_65_GROUPS ⦃ a => a.val.map printed = table3c.map (.MlDsa65, [7200, 1475], 11, ·) ⦄

/-- **The ends of the shells are those of the radius program.** On each stream the radius of shell s, rounded to the grid of
2^-10 as Prove rounds it, lies from LOW[s] to HIGH[s]. LOW[s] is the radius at the least 16 bytes, rounded down to the grid,
and HIGH[s] is the next point of the grid above the radius at the largest 16 bytes. -/
def Shelled : Prop := ∀ s < 63, ∀ f i,
  let rho := Normal.radius s f i
  let u := Normal.wide (read f i 16)
  let low : ℤ := (nats tables.LOW.val)[s]!
  let high : ℤ := (nats tables.HIGH.val)[s]!
  low ≤ (rho + 2 ^ 53) / 2 ^ 54 ∧ (rho + 2 ^ 53) / 2 ^ 54 ≤ high ∧
  (u = 0 → low = rho / 2 ^ 54) ∧ (u = 2 ^ 128 - 1 → high = rho / 2 ^ 54 + 1)

/-- **A pick is admissible in the model's sense** where SampleInBall ends, since its challenge then has squared length tau. -/
def Weighs : Prop := ∀ f A t0 dev cell file mu x T, let S := Steering.keyOf f A t0 dev cell file
  ∀ y ∈ Steering.steer S mu x T, (sampleInBall S.P real used (y.ct.take (S.P.lambda / 4))).isSome →
    (y.c.toList.map (· ^ 2)).sum = (S.P.tau : ℤ) ∧
    Glaze.Admissible S.P.tau (S.spread / 100) fun k => (y.c[k] : ℤ)

end Refine.Glaze
