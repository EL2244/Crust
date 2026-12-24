import Refine.Glaze.Statement.Parts.Score
import Refine.GlazeProof.Statement.Sound
import Refine.Gauss.Statement
/-! # The rows and their derived numbers (section 3 of the specification) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives read intProduct par)

/-- ln 2 with 64 and with 126 bits after the point, rounded. -/
def ln2 : ℤ := 12786308645202655660
def ln2Wide : ℤ := 58966440806378323534486035691038621100
/-- Nats with 64 bits after the point, as score units. -/
def units (x : ℤ) : ℤ := let y := (x * (2 * 3 * 2 ^ 37)).tdiv ln2; (y + y.sign).tdiv 2
/-- The multiplier, the scale and B on the scale, from B in ten-thousandths. -/
def multiplier (B : ℤ) : ℤ := (702 * B + 99999) / 100000
def scale (B : ℤ) : ℤ := 9 ^ 6 * 6 * 2 ^ 64 * 2 ^ 64 / (multiplier B * ln2)
def scaled (B : ℤ) : ℤ := rounded (scale B * (B * 2 ^ 64 / 10000)) 64 / 2 ^ 64
/-- B^2 / 2 in nats, with B = b / S. -/
def halfSquare (B : ℤ) : ℤ := rounded ((scaled B * 2 ^ 64 * 2 ^ 64 / scale B) ^ 2) 64 / 2
/-- d holds the numbers of the row r. -/
structure Derives (r : params.Row) (d : params.Derived) : Prop where
  format : d.format = r.format ∧ d.cell_bits = r.cell_bits ∧ d.cell.val = (q - 1) / 2 ^ r.cell_bits.val
  scale : d.m0.val = multiplier r.b.val ∧ d.scale.val = scale r.b.val ∧ d.b.val = scaled r.b.val ∧
    d.inverse_scale.val = ln2Wide * multiplier r.b.val / (9 ^ 6 * 6)
  half : d.half_b2.val = halfSquare r.b.val ∧ d.half_b2_units.val = units (halfSquare r.b.val)
  window : d.level.val = units (r.level.val * 2 ^ 64 / 1000) ∧ d.window.val = units (350 * 2 ^ 64 / 100) ∧
    d.slack.val = Argument.slack
  variances : pairs [d.var1, d.var2] = [(r.dev1.val ^ 2, (r.signers.val : ℤ)),
    (12 * r.dev2.val ^ 2 - r.signers.val * d.cell.val ^ 2, 12 * (r.signers.val : ℤ))]
  wide : pairs [d.var0] = [(12 * (if r.dev0.val = 0 then r.dev2.val else r.dev0.val) ^ 2 - r.signers.val * d.cell.val ^ 2,
    12 * (r.signers.val : ℤ))]

/-- The 31 rows of the crate with no number. -/
def IsRow (r : params.Row) : Prop := (∃ a, params.ROWS = .ok a ∧ r ∈ a.val) ∨ (∃ a, params.ROWS_87 = .ok a ∧ r ∈ a.val) ∨
  ∃ a, params.ROWS_65_GROUPS = .ok a ∧ r ∈ a.val
/-- The 50 rows that a list may name (specs/glaze-centred.md). -/
def IsListed (r : params.Row) : Prop := ∃ a, list.ROWS = .ok a ∧ r ∈ a.val
/-- The real scale, 6 * 9^6 / (m0 ln 2). -/
def realScale (d : params.Derived) : ℝ := 6 * 9 ^ 6 / (d.m0.val * Real.log 2)
/-- What a row's numbers meet. B is b / S. -/
structure Sized (r : params.Row) (d : params.Derived) : Prop where
  signers : 5 ≤ r.t.val ∧ r.t.val ≤ r.signers.val ∧ r.signers.val ≤ r.n.val ∧ r.n.val ≤ 25
  spare : r.n.val - r.t.val ≤ 8
  sizes : (r.cell_bits.val = 10 ∨ r.cell_bits.val = 11) ∧ 1 ≤ r.per_block.val ∧ r.per_block.val ≤ 388 ∧ r.chain.val ≤ 23 ∧
    0 < r.dev2.val ∧ r.dev2.val < 2 ^ 15
  scaled : Scaled d ∧ 1 ≤ d.m0.val ∧ d.m0.val ≤ 12
  /-- The premises of PadsAsModel, and of AtRow and Tight in the verifier's tie. -/
  scale : 2 ^ 18 ≤ realScale d ∧ |d.inverse_scale.val - 2 ^ 126 / realScale d| ≤ 2 ∧
    realScale d * d.m0.val * Real.log 2 = 6 * 9 ^ 6
  length : |d.b.val / realScale d - r.b.val / 10000| ≤ 1 / 2 ^ 18
  half : |(d.b.val / realScale d) ^ 2 / 2 - Glaze.unit * d.half_b2_units.val| ≤ Glaze.unit
  window : |Glaze.unit * d.level.val - r.level.val / 1000| ≤ Glaze.unit ∧
    |Glaze.unit * d.window.val - 7 / 2| ≤ Glaze.unit ∧ 0 < r.level.val ∧ r.level.val < 6000
  /-- The sampler of the integer draw takes the variances less 16^2. -/
  draw : let less (v : I64 × I64) := ((v.1.val - 16 ^ 2 * v.2.val).toNat, v.2.val.toNat)
    Gauss.Fits (less d.var1) (less d.var2) (par (setOf r.format)).l (par (setOf r.format)).k ∧
    ∀ v ∈ pairs [d.var1, d.var2], 0 < v.2 ∧ v.2 ≤ 300 ∧ 16 ^ 2 * v.2 < v.1 ∧ v.1 < 2 ^ 35
  /-- The same for polynomial l, whose variance is the second one just where the row is not centred. -/
  wide : Gauss.FitsPlanes ((d.var0.1.val - 16 ^ 2 * d.var0.2.val).toNat, d.var0.2.val.toNat) 1 ∧ 0 < d.var0.2.val ∧
    d.var0.2.val ≤ 300 ∧ 16 ^ 2 * d.var0.2.val < d.var0.1.val ∧ d.var0.1.val < 2 ^ 36 ∧ (d.var0 = d.var2 ↔ r.dev0.val = 0)

/-- **params::derive** gives the numbers of each row, and they have the sizes that the other claims ask. A group on a row meets
Setting.Ok. The ends of the shells are below 2^15, a radius of 32. -/
def RowsHold : Prop :=
  (∀ r, IsRow r → params.derive r ⦃ d => Derives r d ∧ Sized r d ⦄) ∧
  (∀ g : session.Group, Sized g.row g.derived → g.per_block.val ≤ 2 ^ 10 → g.public.pk.length < 2 ^ 30 →
    g.proof.salt_bytes.val < 2 ^ 10 → (setting g).Ok g) ∧
  (∀ x ∈ nats tables.LOW.val ++ nats tables.HIGH.val, x ≤ 2 ^ 15) ∧ Glaze.unit ≤ 1 / 10 ^ 6

end Refine.Glaze
