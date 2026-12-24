import Refine.GlazeJoined.Statement.Relation
import Refine.Glaze.Statement.Parts.Centred
import Rust.GlazeJoinedKeys.Funs
/-! # Forms, rows and their numbers (section 2 of specs/glaze-joined.md), and how Rust's values read -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical
open Common (Bytes q)
open Mldsa (par)
open Glaze (F Four rounded roundedUp ln2 ln2Wide units pairs setOf fp Canon fourOf ip)
open Glaze.Centred (word formatOf)

/-! ## Forms -/

structure SizesAre (p : form.Params) (S : Sizes) : Prop where
  (hash : p.digest.val = S.hash) (width : p.width.val = 17) (rows : p.rows.val = S.rows) (layers : p.layers.val = S.layers)
  (points : p.points.val = S.points) (mixes : p.combinations.val = S.mixes) (leaves : p.log_leaves.val = 14)
  (positions : p.positions.val = S.positions) (tests : p.tests.val = S.tests) (work : nats p.work.val = [8, 14])
/-- The layout l holds the numbers of L, which is one of the two layouts. -/
structure LayoutIs (l : form.Layout) (L : Layout) : Prop where
  (known : L = narrow ∨ L = wide) (block : SizesAre l.block L.block) (key : SizesAre l.key L.key)
  test : l.test.rows.val = L.rows ∧ l.test.sigma.val = sigma ∧ l.test.bound.val = L.bound ∧ l.test.z_bits.val = 26 ∧
    l.test.per_square.val = 16605880064005514135954460904090 ∧ l.test.log_m.val = L.logM
/-- A form of the specifications: one of three kinds at 192 or 228 bits, or the tossed kind at 192 bits. The claims on keys, pools and signing
cover the plain kind. -/
def Known (f : form.Form) : Prop := f.kind.val ∈ [1, 2, 3] ∧ f.level.val ∈ [192, 228] ∨ f.kind.val = 4 ∧ f.level.val = 192
def Plain (f : form.Form) : Prop := f.kind.val = 1 ∧ f.level.val ∈ [192, 228]
def layoutOf (f : form.Form) : Layout := if f.level.val = 228 then wide else narrow
/-- Bytes of the secret of a toss, of the seed of the pads and of the hedged bytes of a call, in the plain kind. -/
def secretOf (f : form.Form) : ℕ := if f.level.val = 228 then 64 else 32

/-! ## Rows -/

/-- The columns of the record up to the bar. -/
def columns (r : rows.Row) : List ℤ := [(r.core.number.val : ℤ), formatOf r.core.format] ++ ints r.core.widths.val ++
  [(r.core.t.val : ℤ), r.core.n.val, r.core.signers.val, r.core.cell_bits.val, r.core.dev1.val, r.core.dev2.val, r.core.dev0.val, r.b5.val,
    r.m1.val, r.d0.val, r.slack.val, r.core.level.val, r.core.chain.val, r.core.per_block.val, r.comb.val, r.centrings.val, r.moves.val, r.core.bar.val]
/-- Table 1, with the slack in units. -/
def table : List (List ℤ) := [
  [201, 87, 1000, 663, 7, 10, 7, 11, 97500, 24000, 50000, 4646, 160, 164, 911000000, 1141, 9, 3, 128, 5, 10, 1008],
  [202, 87, 1000, 663, 13, 19, 13, 11, 105000, 25500, 50000, 6497, 160, 162, 1167000000, 2196, 12, 9, 128, 5, 10, 988],
  [203, 87, 1000, 663, 17, 25, 17, 11, 107500, 26500, 55000, 7438, 157, 160, 1305000000, 2883, 14, 18, 128, 5, 10, 958],
  [204, 87, 1000, 663, 13, 19, 19, 11, 102500, 24500, 55000, 3299, 67, 0, 746000000, 1354, 10, 4, 128, 5, 10, 1000],
  [205, 87, 1000, 663, 17, 25, 25, 11, 102500, 24500, 50000, 3670, 62, 0, 788000000, 1733, 11, 6, 128, 5, 10, 1000],
  [206, 87, 1000, 663, 17, 17, 17, 11, 100000, 25000, 50000, 5013, 106, 161, 959000000, 1945, 11, 7, 128, 5, 10, 996],
  [207, 87, 1000, 663, 5, 5, 5, 11, 95000, 23500, 45000, 3146, 129, 163, 730000000, 647, 8, 2, 128, 5, 10, 1010],
  [211, 65, 7200, 1475, 7, 10, 7, 11, 117500, 27000, 55000, 9225, 320, 163, 1577000000, 2262, 13, 10, 128, 5, 10, 988],
  [212, 65, 7200, 1475, 13, 19, 13, 11, 130000, 29500, 60000, 12893, 321, 260, 2145000000, 4335, 18, 79, 64, 5, 10, 895],
  [213, 65, 7200, 1475, 17, 25, 17, 11, 135000, 31000, 60000, 14828, 315, 0, 2450000000, 5692, 22, 306, 64, 5, 10, 795],
  [214, 65, 7200, 1475, 17, 25, 25, 11, 125000, 28500, 55000, 7328, 126, 0, 1288000000, 3436, 16, 32, 64, 5, 10, 946],
  [221, 87, 700, 450, 17, 25, 17, 11, 102500, 25000, 55000, 5480, 115, 161, 1023000000, 2128, 12, 9, 128, 5, 10, 996],
  [222, 87, 700, 450, 13, 19, 13, 11, 100000, 24500, 50000, 4745, 117, 162, 923000000, 1606, 10, 5, 128, 5, 10, 1000],
  [223, 87, 700, 450, 7, 10, 7, 11, 97500, 23500, 50000, 3429, 118, 163, 761000000, 842, 8, 2, 128, 5, 10, 1010],
  [225, 87, 700, 450, 17, 25, 25, 11, 100000, 24000, 50000, 2556, 44, 0, 670000000, 1212, 9, 3, 128, 5, 10, 1008]]
/-- The rows for keys on small groups (specs/glaze-groups.md), each with the size of a group and the variance of a rest. -/
def grouped : List (List ℤ × List ℤ) := [
  ([140, 87, 700, 450, 7, 10, 7, 11, 102500, 25000, 50000, 3603, 123, 163, 781000000, 885, 8, 2, 128, 5, 10, 996], [2, 2377]),
  ([141, 87, 700, 450, 17, 25, 17, 11, 100000, 26000, 50000, 6411, 137, 161, 1154000000, 2486, 13, 12, 128, 5, 10, 978], [3, 3598]),
  ([142, 87, 700, 450, 17, 25, 17, 11, 105000, 25500, 60000, 5981, 125, 161, 1093000000, 2320, 13, 10, 128, 5, 10, 984], [4, 3034]),
  ([143, 87, 700, 450, 17, 25, 17, 11, 105000, 25500, 50000, 5718, 121, 161, 1055000000, 2219, 12, 9, 128, 5, 10, 988], [5, 2736]),
  ([144, 87, 700, 450, 17, 25, 25, 11, 100000, 24000, 50000, 2856, 49, 0, 699000000, 1351, 10, 4, 128, 5, 10, 1006], [3, 440]),
  ([145, 87, 700, 450, 17, 25, 25, 11, 100000, 24000, 50000, 2737, 44, 0, 687000000, 1295, 9, 4, 128, 5, 10, 1006], [4, 404]),
  ([146, 87, 700, 450, 13, 19, 13, 11, 102500, 25500, 50000, 5858, 146, 162, 1076000000, 1980, 12, 7, 128, 5, 10, 988], [2, 3869]),
  ([147, 87, 700, 450, 13, 19, 13, 11, 102500, 24500, 50000, 5343, 132, 162, 1004000000, 1807, 11, 6, 128, 5, 10, 1002], [3, 2939]),
  ([148, 87, 700, 450, 7, 10, 7, 11, 97500, 23500, 50000, 3510, 120, 163, 770000000, 861, 8, 2, 128, 5, 10, 1010], [3, 1971]),
  ([149, 87, 1000, 663, 17, 25, 17, 11, 110000, 27000, 55000, 8191, 173, 0, 1417000000, 3171, 15, 25, 128, 5, 10, 938], [4, 3034])]
def allRows : List (List ℤ × List ℤ) := table.map (·, [0, 0]) ++ grouped
/-- The size of a group, which is zero off groups. -/
def groupSize (r : rows.Row) : ℤ := (ints r.groups.val)[0]!
/-- A row with groups of this size, which is zero off groups, takes the form f: rows on groups have the plain form at 192 bits and the tossed form alone. -/
def Takes (size : ℤ) (f : form.Form) : Prop := Known f ∧ (0 < size → f.kind.val ∈ [1, 4] ∧ f.level.val = 192)
/-- A row of the tables in one of its forms. -/
def IsRow (r : rows.Row) : Prop := (columns r, ints r.groups.val) ∈ allRows ∧ r.core.b.val = 0 ∧ Takes (groupSize r) r.form

/-- D = lcm(1, …, N - T + 1). -/
def scaleOf (r : rows.Row) : ℕ := (Finset.Icc 1 (r.core.n.val - r.core.t.val + 1)).lcm id

/-- The numbers that follow from B, m1 and D0: m0 and b are integers, scale and room have 64 bits after the point, inverse has 126, and the others have 120. -/
structure Follow where (m0 scale inverse b t root square Ct room : ℤ)
def follow (B m1 D0 : ℤ) : Follow :=
  let m0 := (4017 * B + 999999) / 10 ^ 6
  let scale := 6 * 2 ^ 21 * 2 ^ 64 * 2 ^ 64 / (m0 * ln2); let inverse := ln2Wide * m0 / (6 * 2 ^ 21)
  let b := scale * B / 10 ^ 5 / 2 ^ 64
  let t := ln2Wide * m1 / (3 * 2 ^ 22); let square := rounded ((b * inverse / 2 ^ 6) ^ 2) 120
  let log := ((List.range' 1 16).foldl (fun (s, p) (i : ℕ) => (if i % 2 = 1 then s + p / i else s - p / i, rounded (p * t) 120)) (0, t)).1
  ⟨m0, scale, inverse, b, t, ((2 ^ 120 + t) * 2 ^ 120).sqrt, square, 257 * (log / 2) - square * 2 ^ 120 / (2 ^ 120 + t) / 2,
    (square - 2 ^ 120 * D0 ^ 2 / 10 ^ 8) * 2 ^ 120 / (2 ^ 120 + t) / 2 ^ 56⟩
def followOf (r : rows.Row) : Follow := follow r.b5.val r.m1.val r.d0.val
def numbers (r : rows.Row) : Numbers := let f := followOf r
  ⟨f.m0, r.m1.val, f.b, units (roundedUp f.Ct 56), r.slack.val, (25998000 * f.b + 2 ^ 20 - 1) / 2 ^ 20⟩
/-- The level and the window in units, and the value of a chain of ones. -/
def level (r : rows.Row) : ℤ := units (r.core.level.val * 2 ^ 64 / 1000)
def window : ℤ := units (350 * 2 ^ 64 / 100)
def far (r : rows.Row) : ℕ := ((level r + window / 2).toNat + Moulin.P / 2) % Moulin.P
/-- The record, which names the groups if there are any, and kind and level off the plain form at 192 bits. -/
def record (r : rows.Row) : Bytes := let n := numbers r
  (columns r ++ [n.m0, n.b, n.C, n.N1, far r] ++ (if 0 < groupSize r then ints r.groups.val else []) ++
    if r.form.kind.val = 1 ∧ r.form.level.val = 192 then [] else [(r.form.kind.val : ℤ), r.form.level.val]).flatMap (word 8)
def numbersOf (n : relation.Numbers) : Numbers := ⟨n.m0.val, n.m1.val, n.b.val, n.constant.val, n.slack.val, n.n1.val⟩
/-- The variances of the nonce: on the first part, on the second part and on polynomial l. -/
def variances (r : rows.Row) : List (ℤ × ℤ) := let T : ℤ := r.core.signers.val
  [(r.core.dev1.val ^ 2, T), (12 * r.core.dev2.val ^ 2 - T * 4092 ^ 2, 12 * T), (12 * r.core.dev0.val ^ 2 - T * 4092 ^ 2, 12 * T)]
/-- What the score and the key check share. -/
def Shared (r : rows.Row) (d : glaze.params.Derived) : Prop := d.format = r.core.format ∧ d.cell_bits.val = 11 ∧ d.cell.val = 4092 ∧
  d.m0.val = (numbers r).m0 ∧ d.b.val = (numbers r).b ∧ d.level.val = level r ∧ d.window.val = window ∧ d.slack.val = r.slack.val ∧
  pairs [d.var1, d.var2, d.var0] = variances r ∧ d.half_b2_units.val = units (roundedUp (followOf r).square 57)
/-- f holds the numbers of the row r. -/
structure Follows (r : rows.Row) (f : rows.Follows) : Prop where
  numbers : numbersOf f.numbers = numbers r ∧ LayoutIs f.numbers.layout (layoutOf r.form)
  score : Shared r f.score ∧ f.score.scale.val = (followOf r).scale ∧ f.score.inverse_scale.val = (followOf r).inverse ∧
    f.score.half_b2.val = roundedUp (followOf r).square 57
  check : let x := followOf r; Shared r f.check ∧ f.check.scale.val = rounded (x.scale * x.root) 120 ∧
    f.check.inverse_scale.val = x.inverse * 2 ^ 120 / x.root ∧ f.check.half_b2.val = (x.room + 2 ^ 72 / 10 ^ 6) / 2
  widened : let x := followOf r; f.half_t.val = roundedUp x.t 25 ∧ f.lift.val = roundedUp (x.square / 2 + x.Ct) 40 ∧
    f.root.val = roundedUp x.root 24 ∧ f.far.val = far r

/-- **The forms.** layout gives the layout at the level of each Known form, and refuses each other form. The tossed kind commits to a block in another layout, which no claim states. -/
def Forms : Prop := ∀ f : form.Form, f.layout ⦃ o => if Known f then ∃ l ∈ o, LayoutIs l (layoutOf f) else o = none ⦄
/-- **The rows.** formed gives the row of the tables with this number in this form, or none. follows and record compute their programs,
and m0, b and N1 are those of Table 2. -/
def RowsHold : Prop :=
  (∀ n f, rows.formed n f ⦃ o => (∀ r ∈ o, IsRow r ∧ r.core.number = n ∧ r.form = f) ∧
    (o = none ↔ ∀ x ∈ allRows, x.1.head? = some (n.val : ℤ) → ¬ Takes x.2[0]! f) ⦄) ∧
  (∀ r, IsRow r → rows.follows r ⦃ f => Follows r f ⦄ ∧ rows.record r ⦃ v => bytes v.val = record r ⦄) ∧
  table.map (fun x => let f := follow x[11]! x[12]! x[13]!; (f.m0, f.b, (25998000 * f.b + 2 ^ 20 - 1) / 2 ^ 20)) =
    [(19, 44389, 1100565), (27, 43682, 1083036), (30, 45008, 1115912), (14, 42776, 1060573), (15, 44415, 1101209), (21, 43334, 1074407),
     (13, 43930, 1089184), (38, 44069, 1092631), (52, 45009, 1115937), (60, 44862, 1112292), (30, 44342, 1099399), (23, 43252, 1072374),
     (20, 43068, 1067812), (14, 44462, 1102375), (11, 42181, 1045820)]

end Refine.GlazeJoined
