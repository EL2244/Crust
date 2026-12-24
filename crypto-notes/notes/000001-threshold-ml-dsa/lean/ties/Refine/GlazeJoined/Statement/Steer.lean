import Refine.GlazeJoined.Statement.Proofs
import Refine.GlazeDealer.Statement.Groups
/-! # Steering, the test of a file, Install and the rotation (sections 3 and 4 of specs/glaze-joined.md) -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_joined Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq real decompose highBits useHint w1Encode sampleInBall)
open Mldsa (par read used intProduct ri)
open Glaze (Hash Runs Words64 Small Rot cshake stream digest two ip cellsOf setOf text)
open Glaze.Steering (Key File FileIs grid sign turn product image centring centredScore near commitment challenge Admits keyOf)
open Glaze.Dealer (Matrix KeyIs)

/-- What steering picks: the offset U, w1, the commitment hash filled up to 64 bytes, the challenge and the score. -/
structure Pick where
  (offset w1 : List R)
  ct : Bytes
  c : R
  score : ℕ
def pickOf (x : steer.Pick) : Pick := ⟨x.offset.val.map ip, x.w1.val.map ri, bytes x.c_tilde.val, ip x.c, x.score.val⟩

variable (S : Key) (Φ : File)
/-- Lines 3 and 4: the offset U and W + A U mod q, at the first index (b, e) of least score. -/
def placedAt (W : ℕ → ℕ → ℤ) : List R × (ℕ → ℕ → ℤ) :=
  let o := ((grid 32 512).argmin (centredScore S W Φ)).getD (0, 0)
  let U (i : ℕ) := Common.modpm (centring S W Φ o.1 i + sign o.2 * turn Φ.v0 (o.2 % 256) i) q
  ((List.range S.P.l).map fun j => .ofFn fun i => if j = 0 then U i else if j = 1 ∧ i.val = o.1 then 1 else 0,
    fun k i => (W k i + product (S.col 0 k) U i + turn (S.col 1 k) o.1 i) % q)
/-- Line 6: the move of a choice at each place, and its score with the challenge c. -/
def move (lo : ℕ → ℕ → ℤ) (choice k i : ℕ) : ℤ :=
  if ∃ n < 10, choice.testBit n ∧ (near S lo 10)[n]! = (k, i) then (if 0 ≤ lo k i then 1 else -1) else 0
def hints (lo : ℕ → ℕ → ℤ) (choice : ℕ) (c : R) : ℤ := ∑ k ∈ range S.P.k, ∑ i ∈ range 256,
  let r := S.dev * 24 / 10 / 64
  let g := 4092 - |lo k i / 64 - 8184 * move S lo choice k i + (intProduct (S.t0[k]!.map fun t => (t + 32) / 64) c)[i]!|
  if 0 ≤ g then max (r - |g|) 0 ^ 2 else 2 * r ^ 2 - max (r - |g|) 0 ^ 2
/-- SteerJ for T signers, with W + A U. It is void on cells of another length, and if no choice is admissible. -/
def steering (mu : Bytes) (x : List ℕ) (T : ℕ) : Option (Pick × (ℕ → ℕ → ℤ)) :=
  if x.length ≠ S.P.k * 256 then none else
  let (U, V) := placedAt S Φ (image S x T)
  let parts (k i : ℕ) := decompose S.P (V k i : Fq)
  let lo (k i : ℕ) := (parts k i).2
  let w1 (choice : ℕ) : Vector R S.P.k := .ofFn fun k => .ofFn fun i => ((parts k i).1 + move S lo choice k i) % 16
  let ct (choice : ℕ) := commitment S mu (w1 choice)
  let score (choice : ℕ) := hints S lo choice (challenge S (ct choice))
  let admitted := (List.range 1024).filter fun choice => Admits S (challenge S (ct choice))
  (if x[0]! % 256 = 0 then admitted.head? else admitted.argmin score).map fun choice =>
    (⟨U, (w1 choice).toList, ct choice, challenge S (ct choice), (score choice).toNat⟩, V)
def steer (mu : Bytes) (x : List ℕ) (T : ℕ) : Option Pick := (steering S Φ mu x T).map (·.1)

variable (r : rows.Row) (bd : Bytes)
/-- Trial t of Rate: its verdict and the commitment hash of its pick. -/
def trial (t : ℕ) : Option (Bool × Bytes) :=
  let f := stream cshake "glaze-joined/rate" [bd, record r, two t]
  let k := S.P.k
  let value (x : ℕ) := number (read f (64 + 2 * x) 2)
  let t0 : List R := (List.range k).map fun a => .ofFn fun j => (value ((k + a) * 256 + j) % 8192 : ℕ) - 4095
  match steering { S with t0 } Φ (read f 0 64) ((List.range (k * 256)).map (value · % 2 ^ 11)) r.core.signers.val with
  | none => some (false, zeros 64)
  | some (pick, V) => do
    let (y, i) ← Glaze.Centred.noise r.core.dev1.val f (64 + 1024 * k)
    let (e, _) ← (List.range k).foldlM (fun (es, i) a =>
      (Glaze.Centred.noise (if a = 0 then r.core.dev0.val else r.core.dev2.val) f i).map fun (e, i) => (es ++ [e], i)) ([], i)
    let seen (a j : ℕ) : Fq := (V a j - (e[a]!)[j]! + (intProduct t0[a]! pick.c)[j]! : ℤ)
    let hint (a j : ℕ) : Bool := highBits S.P (seen a j) ≠ (pick.w1[a]!)[j]!
    pure (decide ((∀ j < 256, |y[j]! + (pick.offset[0]!)[j]!| < (S.P.gamma1 - S.P.beta : ℤ)) ∧
      (∀ a < k, ∀ j < 256, useHint S.P (hint a j) (seen a j) = (pick.w1[a]!)[j]!) ∧
      ∑ a ∈ range k, (List.range 256).countP (hint a) ≤ S.P.omega), pick.ct)
/-- Rate: the digest pd of the picks, or none once the bar is out of reach. -/
def rate : Option (Option Bytes) := ((List.range 1024).foldlM (fun ((n, picks) : ℤ × Bytes) t =>
    if n + (1024 - t : ℕ) < r.core.bar.val then some (n, picks)
    else (trial S Φ r bd t).map fun (y : Bool × Bytes) => (n + y.1.toInt, picks ++ y.2.take (S.P.lambda / 4))) (0, [])).map fun (n, picks) =>
  if n < r.core.bar.val then none else some (digest cshake "glaze-joined/rate-picks" [picks])
def steeringName (pd : Bytes) : Bytes := le 1 r.core.number.val ++ digest cshake "glaze-joined/steer-name" [record r, bd, pd]
/-- The key has the format of the row, k polynomials in t1 and t0, and a t0 in (-4096, 4096]. -/
def KeyFits (p : glaze.fips.Public) : Prop := let k := (par (setOf r.core.format)).k
  p.format = r.core.format ∧ p.t1.length = k ∧ p.t0.length = k ∧ ∀ x ∈ p.t0.val, ∀ v ∈ ip x, -4095 ≤ v ∧ v ≤ 4096
/-- What steering reads of a key and a row. -/
def steerKey (p : glaze.fips.Public) (A : Matrix p.format) : Key := keyOf p.format A (p.t0.val.map ip) r.core.dev2.val 4092
/-- What a pass keeps of the digest of a file. Off the plain form at 192 bits it binds the record. -/
def keptDigest : Bytes := if r.form.kind.val = 1 ∧ r.form.level.val = 192 then bd else digest cshake "glaze-joined/pass" [bd, record r]
/-- Install at the row that the list gives for the number: the digests bd and pd. A kept pass for this row, form and file stands in for Rate. -/
def install (p : glaze.fips.Public) (A : Matrix p.format) (row : Option rows.Row) (file : Bytes) (kept : Option (ℕ × Bytes × Bytes)) :
    Option (Except glaze.centred.Refused (Bytes × Bytes)) :=
  if file.length ≠ 619072 then some (.error .Length) else
  match row with
  | none => some (.error .Row)
  | some r =>
    if ¬ KeyFits r p then some (.error .Row) else
    let bd := Glaze.Centred.basis (bytes p.rho.val) file
    match kept.filter fun x => x.1 = r.core.number.val ∧ x.2.1 = keptDigest r bd with
    | some x => some (.ok (bd, x.2.2))
    | none => (rate (steerKey r p A) (Glaze.Centred.decode file) r bd).map (·.elim (.error .Rate) fun pd => .ok (bd, pd))

/-- The rotation of a party and a block, and its matrix at 13 bits, by rows. -/
def turning (H : Hash) (toss : Bytes) (party b : ℕ) : Option Rot := Glaze.Rotation.expand H (digest H "glaze-joined/rotations" [toss]) party b
def rotation (H : Hash) (toss : Bytes) (party b : ℕ) : Option (List ℤ) := (turning H toss party b).map fun x =>
  let f := stream H "glaze-joined/rotation-round" [toss, two party, le 4 b]
  (List.range (257 * 257)).map fun n => (Glaze.Rotation.column x (n % 257) (n / 257) + (number (read f (4 * n) 4) % 2 ^ 27 : ℕ)) / 2 ^ 27

/-! ## Claims -/

/-- On this table, steer returns the pick of the text on all cells. -/
def SteersAs (t : steer.Table) (S : Key) (Φ : File) (T : ℕ) : Prop := ∀ mu (x : Slice (Std.Array U16 256#usize)),
  steer.steer t mu x ⦃ y => y.map pickOf = steer S Φ (bytes mu.val) (cellsOf x.val) T ⦄
/-- **steer computes SteerJ**, on the table of each row, key that fits and file whose v0 has 24 bits, as decode gives. -/
def Steers : Prop := Words64 → ∀ r p A f Φ, IsRow r → KeyIs p.format p A → KeyFits r p → FileIs f Φ → (∀ i < 256, |Φ.v0 i| ≤ 2 ^ 23) →
  steer.Table.new p r f ⦃ t => SteersAs t (steerKey r p A) Φ r.core.signers.val ⦄
def Pick.Ok (y : Pick) (l k : ℕ) : Prop := y.offset.length = l ∧ (∀ u ∈ y.offset, Small 23 u) ∧ y.w1.length = k ∧ y.ct.length = 64 ∧ Small 1 y.c
/-- **What a pick is.** It has the shape that Combine reads, its hash is that of mu and w1, its challenge is that of SampleInBall where
that ends, and it passes the test. -/
def Picks : Prop := ∀ f A t0 dev Φ mu x T, let S := keyOf f A t0 dev 4092
  ∀ y ∈ steer S Φ mu x T, y.Ok S.P.l S.P.k ∧ Admits S y.c ∧ y.c = challenge S y.ct ∧
    y.ct = real.h (mu ++ w1Encode S.P (.ofFn fun k => y.w1[k.val]!)) (S.P.lambda / 4) ++ zeros (64 - S.P.lambda / 4) ∧
    ∀ c ∈ sampleInBall S.P real used (y.ct.take (S.P.lambda / 4)), y.c = c
/-- What Install gives: tr, t0, form and name, the pass, and a table that steers on these bytes under the t0 of the key. -/
def InstalledAs (x : install.Installed) (r : rows.Row) (p : glaze.fips.Public) (A : Matrix p.format) (file bd pd : Bytes) : Prop :=
  x.tr = p.tr ∧ x.t0 = p.t0 ∧ x.form = r.form ∧ bytes x.«name».val = steeringName r bd pd ∧
  (x.passed.row, bytes x.passed.bd.val, bytes x.passed.pd.val) = (r.core.number, keptDigest r bd, pd) ∧
  SteersAs x.table (steerKey r p A) (Glaze.Centred.decode file) r.core.signers.val
/-- **install computes Install**, on all bytes, numbers and kept passes. -/
def Installs : Prop := Words64 → ∀ p A (l : keys.List) n (b : Slice U8) kept row, b.length < 2 ^ 61 → l.row n = .ok row →
  (∀ r ∈ row, KeyFits r p → KeyIs p.format p A) →
  Runs (install.install p l n b kept) (install p A row (bytes b.val) (kept.map fun x => (x.row.val, bytes x.bd.val, bytes x.pd.val)))
    fun x y => match x, y with
    | .Err e, .error e' => e = e'
    | .Ok x, .ok (bd, pd) => ∃ r ∈ row, InstalledAs x r p A (bytes b.val) bd pd
    | _, _ => False
/-- **expand and matrix compute the rotation and its rounded matrix.** The matrix stretches no vector by more than 8,450. -/
def Rotates : Prop := Words64 → ∀ toss (i b : Usize),
  Runs (rotation.expand toss i b) (turning cshake (bytes toss.val) i.val b.val) (fun x y => Glaze.rotOf x = y ∧ Glaze.ranges.rotation y) ∧
  Runs (rotation.matrix toss i b) (rotation cshake (bytes toss.val) i.val b.val) fun x y => ints x.val = y ∧
    ∀ a : ℕ → ℤ, ∑ t ∈ range 257, (∑ j ∈ range 257, y[257 * t + j]! * a j) ^ 2 ≤ 8450 ^ 2 * ∑ j ∈ range 257, a j ^ 2

end Refine.GlazeJoined
