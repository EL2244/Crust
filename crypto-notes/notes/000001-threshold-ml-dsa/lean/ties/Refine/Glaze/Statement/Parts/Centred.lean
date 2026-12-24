import Refine.Glaze.Statement.Parts.Rotation
import Refine.Glaze.Statement.Parts.Rows
import Refine.Glaze.Statement.Parts.Steer
/-! # The file of a centred row, its test and its name (sections 2, 4, 6 and 7 of specs/glaze-centred.md) -/
noncomputable section
namespace Refine.Glaze.Centred
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq highBits useHint)
open Mldsa (par read intProduct)

/-- The signed value of n bytes from place i on. -/
def signed (b : Bytes) (i n : ℕ) : ℤ := sgn (8 * n) (number ((b.drop i).take n))
/-- Table 3. -/
def decode (b : Bytes) : File where
  dual j p := (b[128 * j + p / 2]!).val / 16 ^ (p % 2) % 16
  mu j i := signed b (65536 + 2 * (∑ r ∈ range j, (511 - r) + (i - j - 1))) 2
  y j p := signed b (225088 + 768 * j + 3 * p) 3
  v0 p := signed b (618304 + 3 * p) 3

def formatOf : params.Format → ℕ | .MlDsa65 => 65 | .MlDsa87 => 87
/-- An integer in n bytes, in two's complement. -/
def word (n : ℕ) (v : ℤ) : Bytes := le n (v % 256 ^ n).toNat
def rowName (r : params.Row) : Bytes :=
  le 1 (formatOf r.format) ++ le 1 r.cell_bits.val ++ two r.signers.val ++ word 4 r.dev1.val ++ word 4 r.dev2.val ++ word 4 r.dev0.val
/-- The record of the row r with the numbers d. -/
def record (r : params.Row) (d : params.Derived) : Bytes :=
  ([(r.number.val : ℤ), formatOf r.format] ++ ints r.widths.val ++ [(r.t.val : ℤ), r.n.val, r.signers.val, r.cell_bits.val, r.dev1.val,
    r.dev2.val, r.dev0.val, r.b.val, r.level.val, r.chain.val, r.per_block.val, r.bar.val, d.m0.val, d.b.val, d.half_b2_units.val,
    d.level.val, ((d.level.val + d.window.val / 2).toNat + Moulin.P / 2) % Moulin.P]).flatMap (word 8)
def basis (rho file : Bytes) : Bytes := digest cshake "glaze/basis" [rho, file]
def steeringName (r : params.Row) (d : params.Derived) (bd pd : Bytes) : Bytes :=
  le 1 r.number.val ++ digest cshake "glaze/steer-name" [record r d, bd, pd]

/-- noise(dev), from place i of the stream. -/
def noise (dev : ℤ) (f : Flow) (i : ℕ) : Option (List ℤ × ℕ) :=
  (draws (Rotation.pair f) 128 i).map fun p => ((p.1.flatMap fun g => [g.1, g.2]).map (Rotation.mul dev), p.2)
variable (S : Steering.Key) (r : params.Row) (bd : Bytes)
/-- Trial t of Rate: its verdict and the commitment hash of its pick. -/
def trial (t : ℕ) : Option (Bool × Bytes) :=
  let f := stream cshake "glaze/rate" [bd, rowName r, two t]
  let k := S.P.k
  let value (x : ℕ) := number (read f (64 + 2 * x) 2)
  let x := (List.range (k * 256)).map fun x => value x % 2 ^ r.cell_bits.val
  let t0 : List R := (List.range k).map fun a => .ofFn fun j => (value ((k + a) * 256 + j) % 8192 : ℕ) - 4095
  match steer { S with t0 } (read f 0 64) x r.signers.val with
  | none => some (false, .replicate 64 0)
  | some pick => do
    let (y, i) ← noise r.dev1.val f (64 + 1024 * k)
    let (e, _) ← (List.range k).foldlM (fun (es, i) a =>
      (noise (if a = 0 then r.dev0.val else r.dev2.val) f i).map fun (e, i) => (es ++ [e], i)) ([], i)
    let seen (a j : ℕ) : Fq := ((placed S (image S x r.signers.val)).2.1 a j - (e[a]!)[j]! + (intProduct t0[a]! pick.c)[j]! : ℤ)
    let hint (a j : ℕ) : Bool := highBits S.P (seen a j) ≠ (pick.w1[a]!)[j]!
    pure (decide ((∀ j < 256, |y[j]! + pick.shift 0 j| < S.P.gamma1 - S.P.beta) ∧
      (∀ a < k, ∀ j < 256, useHint S.P (hint a j) (seen a j) = (pick.w1[a]!)[j]!) ∧
      ∑ a ∈ range k, (List.range 256).countP (hint a) ≤ S.P.omega), pick.ct)
/-- The count of passes and the picks, up to the trial at which the bar is out of reach. -/
def trials : Option (ℤ × Bytes) := (List.range 4096).foldlM (fun (n, picks) t =>
  if n + (4096 - t : ℕ) < r.bar.val then some (n, picks)
  else (trial S r bd t).map fun y => (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) (0, [])
/-- Rate: the count and pd, or none under the bar. -/
def rate : Option (Option (ℤ × Bytes)) :=
  (trials S r bd).map fun (n, picks) => if n < r.bar.val then none else some (n, digest cshake "glaze/rate-picks" [picks])

/-- Install: the digests bd and pd, for the row r with the number that was asked for. A kept pass for this row and file
stands in for Rate. -/
def install (p : fips.Public) (A : Vector (Vector Rq (par (setOf p.format)).l) (par (setOf p.format)).k) (rows : List ℕ)
    (row : Option params.Row) (file : Bytes) (kept : Option (ℕ × Bytes × Bytes)) : Option (Except centred.Refused (Bytes × Bytes)) :=
  if file.length ≠ 619072 then some (.error .Length) else
  match row with
  | none => some (.error .Row)
  | some r =>
    if r.dev0.val = 0 ∨ r.number.val ∉ rows ∨ r.format ≠ p.format then some (.error .Row) else
    let bd := basis (bytes p.rho.val) file
    match kept.filter fun x => x.1 = r.number.val ∧ x.2.1 = bd with
    | some x => some (.ok (bd, x.2.2))
    | none => (rate (Steering.keyOf p.format A [] r.dev2.val ((q - 1) / 2 ^ r.cell_bits.val) (some (decode file))) r bd).map fun
      | none => .error .Rate
      | some y => .ok (bd, y.2)

/-! ## Claims -/

/-- **File::read decodes each string of 619,072 bytes**, and refuses each other length. -/
def Reads : Prop := Words64 → ∀ b : Slice U8, centred.File.read b ⦃ o =>
  if b.length = 619072 then ∃ f, o = some f ∧ FileIs f (decode (bytes b.val)) else o = none ⦄
/-- **centre computes Centre**, and its values lie in [-2^19, 2^19). -/
def Centres : Prop := ∀ f F, FileIs f F → ∀ w : Std.Array U32 256#usize, (∀ v ∈ w.val, v.val < q) → f.centre w ⦃ y => ∀ p < 256,
  (y.val[p]!).val = F.centre (fun i => (w.val[i]!).val) p ∧ -2 ^ 19 ≤ (y.val[p]!).val ∧ (y.val[p]!).val < 2 ^ 19 ⦄
/-- **The names.** -/
def Names : Prop := ∀ r, list.name r ⦃ a => bytes a.val = rowName r ⦄ ∧ ∀ d, params.derive r = .ok d → Sized r d →
  list.record r ⦃ a => bytes a.val = record r d ⦄ ∧
  ∀ bd pd, centred.name r bd pd ⦃ a => bytes a.val = steeringName r d (bytes bd.val) (bytes pd.val) ⦄
/-- **rate computes Rate** on the table of each file, at each row in range. It never panics. -/
def Rates : Prop := Words64 → ∀ p A (r : params.Row) d f F, r.format = p.format → Derives r d → Sized r d → TableIn p A r.dev2 d.cell →
  FileIs f F → ∀ table, steer.Table.impl.centred p r.dev2 d.cell f = .ok table → ∀ bd,
    Runs (centred.rate table r bd) (rate (Steering.keyOf p.format A [] r.dev2.val d.cell.val (some F)) r (bytes bd.val)) fun x y =>
      (x.1.map fun v => (v.1.val, bytes v.2.val)) = y
/-- **The early stop changes no verdict.** If all trials end, Rate passes just if bar trials pass, and pd covers all picks. -/
def Counts : Prop := ∀ S r bd (y : ℕ → Bool × Bytes), (∀ t < 4096, trial S r bd t = some (y t)) →
  let n : ℤ := (List.range 4096).countP (y · |>.1)
  rate S r bd = some (if n < r.bar.val then none else
    some (n, digest cshake "glaze/rate-picks" [(List.range 4096).flatMap fun t => (y t).2.take (S.P.lambda / 4)]))
/-- **install computes Install**, on all bytes, numbers and kept passes. It never panics. What it installs holds the number,
tr, the steering name and the pass, and its table steers by SteerC on these bytes under the t0 of the key. -/
def Installs : Prop := Words64 → ∀ p A, (∀ dev cell : I64, 0 ≤ dev.val ∧ dev.val < 2 ^ 17 → 0 ≤ cell.val ∧ cell.val < 2 ^ 14 →
    TableIn p A dev cell) → ∀ (l : list.List) n (b : Slice U8) kept row, b.length < 2 ^ 61 → list.row n = .ok row →
  Runs (centred.install p l n b kept)
    (install p A (nats l.rows.val) row (bytes b.val) (kept.map fun x => (x.row.val, bytes x.bd.val, bytes x.pd.val))) fun x y =>
    match x, y with
    | .Err e, .error e' => e = e'
    | .Ok x, .ok (bd, pd) => ∃ r ∈ row, ∃ d, params.derive r = .ok d ∧ x.row = n ∧ x.tr = p.tr ∧
        bytes x.«name».val = steeringName r d bd pd ∧ x.passed.row = n ∧ bytes x.passed.bd.val = bd ∧ bytes x.passed.pd.val = pd ∧
        SteersAs x.table (Steering.keyOf p.format A (p.t0.val.map ip) r.dev2.val d.cell.val (some (decode (bytes b.val))))
    | _, _ => False

/-- Witness: on some file and matrix, SteerC gives a pick and Combine a signature on it, and one trial at row 1 ends and passes.
In the proof the file and the matrix are zero. No witness shows a pass of Rate. -/
def Met : Prop := ∃ file : Bytes, file.length = 619072 ∧ ∃ A, let S dev := Steering.keyOf .MlDsa65 A [] dev 4092 (some (decode file))
  (∃ pk mu x, ∃ y : List Bytes, y.length = 5 ∧ ∃ pick ∈ steer (S 24000) mu x 5, (combine (par .MlDsa65) A pk none pick y).isSome) ∧
  ∃ r bd, IsListed r ∧ r.number.val = 1 ∧ ∃ t < 4096, ∃ ct, trial (S r.dev2.val) r bd t = some (true, ct)

def Claim : Prop := Reads ∧ Centres ∧ Names ∧ Rates ∧ Counts ∧ Installs

end Refine.Glaze.Centred
