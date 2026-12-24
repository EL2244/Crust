import Refine.Glaze.Statement.Combine
import Glaze.Statement.KeyCheck
/-! # Steering (section 8 of specs/glaze.md, and sections 4 and 5 of specs/glaze-centred.md) -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq real pkDecode pkEncode expandA sampleInBall w1Encode decompose)
open Mldsa (par used intProduct IsMatrix ballLoop matrixOf)

namespace Steering
/-- The four parts of the file of a centred row. -/
structure File where
  (dual mu y : ℕ → ℕ → ℤ)
  v0 : ℕ → ℤ
/-- What steering reads of a group: the format, its bound on the spread in hundredths, the width of a cell, the deviation
dev2, the coefficients in [0, q) of the entry of A in column s and row r, t0, and on a centred row the file. -/
structure Key where
  P : Fips204.Params
  (spread cell dev : ℤ)
  col : ℕ → ℕ → ℕ → ℤ
  t0 : List R
  file : Option File

def phase (v : ℤ) : ℤ := (v * 2 ^ 16 + q / 2) / q % 2 ^ 16
def coarse (v : ℤ) : ℤ := (v + 8) / 16 % 256
/-- Coefficient i of X^e f, for e and i below 256. -/
def turn (f : ℕ → ℤ) (e i : ℕ) : ℤ := if e ≤ i then f (i - e) else -f (i + 256 - e)
def sign (e : ℕ) : ℤ := if e < 256 then 1 else -1
/-- a*(X) = a(1/X). -/
def adjoint (a : R) : R := .ofFn fun i => if i.val = 0 then a[0] else -a[256 - i.val]!
/-- All pairs (i, j) with i < m and j < n, in order. -/
def grid (m n : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap fun i => (List.range n).map (i, ·)

/-- Coefficient i of a y modulo q. -/
def product (a y : ℕ → ℤ) (i : ℕ) : ℤ := (∑ j ∈ range 256, y j * turn a j i) % q
def sgn (n : ℕ) (a : ℤ) : ℤ := (a + 2 ^ (n - 1)) % 2 ^ n - 2 ^ (n - 1)
/-- Centre(w), steps 1 and 2, step 3 at row j, and step 4. -/
def File.start (F : File) (w : ℕ → ℤ) (j : ℕ) : ℤ := (∑ p ∈ range 256, F.dual j p * ((phase (w p) + 128) / 256 % 16) + 8) % 16 - 8
def File.plane (F : File) (g : ℕ → ℤ) (j : ℕ) : ℕ → ℤ :=
  Function.update g j (sgn 16 (g j - 16 * (sgn 32 (512 * g j + ∑ i ∈ Ioo j 512, F.mu j i * g i + 4096) / 2 ^ 13)))
def File.centre (F : File) (w : ℕ → ℤ) (p : ℕ) : ℤ :=
  sgn 24 (∑ j ∈ range 512, (List.range 192).reverse.foldl F.plane (F.start w) j * F.y j p) / 16

variable (S : Key)
/-- The test on u = c c*. -/
def Admits (c : R) : Prop := 10 ^ 4 * (((intProduct (adjoint c) c).toList.map (· ^ 2)).sum - S.P.tau ^ 2) ≤ S.spread ^ 2
/-- The two reaches r_0 and r_1 of line 2. -/
def reach : ℤ := Nat.sqrt (S.dev ^ 2 + S.P.tau * 2 ^ 26 / 12).toNat * 24 / 10 * 2 ^ 16 / q / 16
def reach' : ℤ := S.dev * 24 / 10
/-- Line 1: the summed image that the cells x of T signers give, at row k and place i. -/
def image (x : List ℕ) (T k i : ℕ) : ℤ := (x[k * 256 + i]! * S.cell + T * S.cell / 2) % q

variable (W : ℕ → ℕ → ℤ)
/-- Line 3: the score of the offset (b, e) on the image W. -/
def offsetScore (o : ℕ × ℕ) : ℤ := ∑ k ∈ range S.P.k, ∑ i ∈ range 256,
  let u := (coarse (phase (W k i) + turn (fun j => phase (S.col 1 k j)) o.1 i + 2048) +
    coarse (sign o.2 * turn (fun j => phase (S.col 0 k j)) (o.2 % 256) i)) % 256
  max (reach S - min u (256 - u)) 0 ^ 2
/-- The first offset of least score. -/
def best : ℕ × ℕ := ((grid 8 512).argmin (offsetScore S W)).getD (0, 0)
/-- Line 4: W + A U mod q. -/
def moved (o : ℕ × ℕ) (k i : ℕ) : ℤ := (W k i + sign o.2 * turn (S.col 0 k) (o.2 % 256) i + turn (S.col 1 k) o.1 i) % q

/-- SteerC, line 3: the offset y_b, and the score of (b, e), where P = A_0 v0. -/
def centring (F : File) (b : ℕ) : ℕ → ℤ := F.centre fun i => (W 0 i + turn (S.col 1 0) b i) % q
def centredScore (F : File) (o : ℕ × ℕ) : ℤ := ∑ k ∈ range S.P.k, ∑ i ∈ range 256,
  let V := (W k i + turn (S.col 1 k) o.1 i + product (S.col 0 k) (centring S W F o.1) i) % q
  let u := (coarse (phase V + 2048) + coarse (sign o.2 * turn (fun j => phase (product (S.col 0 k) F.v0 j)) (o.2 % 256) i)) % 256
  max (reach S - min u (256 - u)) 0 ^ 2
/-- Lines 3 and 4 of Steer, or of SteerC if the key has a file: the index (b, e), W + A U mod q, and U_0 on a centred row. -/
def placed : (ℕ × ℕ) × (ℕ → ℕ → ℤ) × Option R :=
  match S.file with
  | none => (best S W, moved S W (best S W), none)
  | some F =>
    let o := ((grid 8 512).argmin (centredScore S W F)).getD (0, 0)
    let U (i : ℕ) := Common.modpm (centring S W F o.1 i + sign o.2 * turn F.v0 (o.2 % 256) i) q
    (o, fun k i => (W k i + product (S.col 0 k) U i + turn (S.col 1 k) o.1 i) % q, some (.ofFn fun i => U i))

variable (hi lo : ℕ → ℕ → ℤ)
/-- Line 5: the n places of largest |lo|, the first at a tie. -/
def near : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => near n ++ [(((grid S.P.k 256).filter (· ∉ near n)).argmax fun p => |lo p.1 p.2|).getD (0, 0)]
/-- Line 6: the move m of a choice at each place, toward the nearer edge. -/
def move (choice k i : ℕ) : ℤ :=
  if ∃ n < 6, choice.testBit n ∧ (near S lo 6)[n]! = (k, i) then (if 0 ≤ lo k i then 1 else -1) else 0
def w1 (choice : ℕ) : Vector R S.P.k := .ofFn fun k => .ofFn fun i => (hi k i + move S lo choice k i) % 16
/-- The commitment hash, filled up to 64 bytes with zeros. The hash X is SHAKE256 unless it is named. -/
def commitment (mu : Bytes) (w : Vector R S.P.k) (X : Fips204.Xof := real) : Bytes :=
  X.h (mu ++ w1Encode S.P w) (S.P.lambda / 4) ++ .replicate (64 - S.P.lambda / 4) 0
/-- SampleInBall, as it stands after 256 bytes. -/
def challenge (ct : Bytes) (X : Fips204.Xof := real) : R := (ballLoop X used S.P.tau (ct.take (S.P.lambda / 4))).1
/-- The expected hints of a choice with the challenge c. -/
def hintScore (choice : ℕ) (c : R) : ℤ := ∑ k ∈ range S.P.k, ∑ i ∈ range 256,
  let g := S.P.gamma2 - |lo k i - 2 * S.P.gamma2 * move S lo choice k i + (intProduct S.t0[k]! c)[i]!|
  let cost := max (reach' S - |g|) 0 ^ 2
  if 0 ≤ g then cost else 2 * reach' S ^ 2 - cost

/-- Steer(mu, x) or SteerC(mu, x) for T signers. It is void on cells of another length, and if no choice is admissible. -/
def steer (mu : Bytes) (x : List ℕ) (T : ℕ) (X : Fips204.Xof := real) : Option Pick :=
  if x.length ≠ S.P.k * 256 then none else
  let (o, V, U) := placed S (image S x T)
  let parts (k i : ℕ) := decompose S.P (V k i : Fq)
  let (hi, lo) := (fun k i => (parts k i).1, fun k i => (parts k i).2)
  let ct (choice : ℕ) := commitment S mu (w1 S hi lo choice) X
  let admitted := (List.range 64).filter fun choice => Admits S (challenge S (ct choice) X)
  let chosen := if x[0]! % 16 = 0 then admitted.head?
    else admitted.argmin fun choice => hintScore S lo choice (challenge S (ct choice) X)
  chosen.map fun choice => ⟨(o.2, o.1), (w1 S hi lo choice).toList, ct choice, challenge S (ct choice) X, U⟩

/-- The bound on the spread, in hundredths. -/
def spreadOf : params.Format → ℤ | .MlDsa65 => 4476 | .MlDsa87 => 5490
/-- The key of a format, a matrix A of transforms, t0, dev2, the width of a cell and a file or none. -/
def keyOf (f : params.Format) (A : Vector (Vector Rq (par (setOf f)).l) (par (setOf f)).k) (t0 : List R) (dev cell : ℤ)
    (file : Option File := none) : Key :=
  ⟨par (setOf f), spreadOf f, cell, dev, fun s r i => ((Fips204.intt (A[r]!)[s]!)[i]!).val, t0, file⟩
/-- The tables f hold the file F. Row j of Mu is zero up to place j. -/
structure FileIs (f : centred.File) (F : File) : Prop where
  lengths : f.dual.length = 512 ∧ f.mu.length = 192 ∧ f.y.length = 512
  dual : ∀ j < 512, ∀ p < 256, (((f.dual.val[j]!).val[p]!).val : ℤ) = F.dual j p
  mu : ∀ j < 192, ∀ i < 512, ((f.mu.val[j]!).val[i]!).val = if j < i then F.mu j i else 0
  y : ∀ j < 512, ∀ p < 256, ((f.y.val[j]!).val[p]!).val = F.y j p
  v0 : ∀ p < 256, (f.v0.val[p]!).val = F.v0 p
end Steering

/-- What Table::new asks of its arguments. The rows have dev2 below 30,000 and cells of width 8,184 or 4,092. -/
structure TableIn (p : fips.Public) (A : Vector (Vector Rq (par (setOf p.format)).l) (par (setOf p.format)).k) (dev cell : I64) :
    Prop where
  matrix : IsMatrix p.a A
  t0 : (par (setOf p.format)).k ≤ p.t0.length ∧ ∀ x ∈ p.t0.val, Small 40 (ip x)
  dev : 0 ≤ dev.val ∧ dev.val < 2 ^ 17
  cell : 0 ≤ cell.val ∧ cell.val < 2 ^ 14

/-- On this table, steer returns the pick under the key S for all cells and fewer than 2^16 signers. -/
def SteersAs (table : steer.Table) (S : Steering.Key) : Prop :=
  ∀ mu (x : Slice (Std.Array U16 256#usize)) (T : Usize), T.val < 2 ^ 16 →
    steer.steer table mu x T ⦃ r => r.map pickOf = Steering.steer S (bytes mu.val) (cellsOf x.val) T.val ⦄
/-- **steer computes Steer and SteerC.** Table::new returns, and so does Table::centred on each file. -/
def Steers : Prop := ∀ p A dev cell, TableIn p A dev cell →
  steer.Table.new p dev cell ⦃ table => SteersAs table (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val) ⦄ ∧
  ∀ f F, Steering.FileIs f F → steer.Table.impl.centred p dev cell f ⦃ table =>
    SteersAs table (Steering.keyOf p.format A (p.t0.val.map ip) dev.val cell.val (some F)) ⦄
/-- **What a pick is.** It has the shape that Combine reads, its hash is that of mu and w1, its challenge is that of
SampleInBall where that ends, and it passes the test. -/
def Picks : Prop := ∀ f A t0 dev cell file mu x T, let S := Steering.keyOf f A t0 dev cell file
  ∀ y ∈ Steering.steer S mu x T, y.Ok S.P.k ∧
    y.ct.take (S.P.lambda / 4) = real.h (mu ++ w1Encode S.P (.ofFn fun k => y.w1[k.val]!)) (S.P.lambda / 4) ∧
    (∀ c ∈ sampleInBall S.P real used (y.ct.take (S.P.lambda / 4)), y.c = c) ∧ Steering.Admits S y.c
/-- **The test is the model's.** steer::admissible computes the test on challenges with coefficients in {-1, 0, 1}, and for a
challenge of squared length tau the test is Admissible at a hundredth of the bound. -/
def Admitted : Prop :=
  (∀ f (c : Ints) A t0 dev cell file, Small 1 (ip c) →
    steer.admissible f c ⦃ r => r = true ↔ Steering.Admits (Steering.keyOf f A t0 dev cell file) (ip c) ⦄) ∧
  ∀ (S : Steering.Key) (a : R), 0 ≤ S.spread → (a.toList.map (· ^ 2)).sum = (S.P.tau : ℤ) →
    (Steering.Admits S a ↔ Glaze.Admissible S.P.tau (S.spread / 100) fun k => (a[k] : ℤ))
/-- **from_parts makes the public part of a key**, from a t1 with values below 2^10. Its matrix is that of ExpandA where
that ends. -/
def Publics : Prop := ∀ f rho (t1 t0 : Slice Ints), let P := par (setOf f)
  P.k ≤ t1.length → (∀ x ∈ t1.val, ∀ v ∈ ip x, 0 ≤ v ∧ v < 2 ^ 10) → fips.Public.from_parts f rho t1 t0 ⦃ p =>
    p.format = f ∧ p.t0.val = t0.val ∧ text p.pk = pkEncode P (bytes rho.val) (.ofFn fun r => ip t1.val[r.val]!) ∧
    ((pkDecode P (text p.pk)).1 = bytes rho.val ∧ p.rho = rho) ∧ ∀ g : session.Group, g.public = p → g.row.format = f →
      (∀ u ∈ g.centre, (setting g).l ≤ u.length ∧ ∀ x ∈ u.val, Small 40 (ip x)) →
      PublicIs g (matrixOf _ real used (bytes rho.val)) ⦄
/-- **Verify of FIPS 204 accepts each signature that combine gives on a pick of Steer or SteerC** for the mu of a message M under the
empty context, whatever cells and responses the parties sent. Verify has no value if a sampler passes its bound. -/
def Signs : Prop := ∀ [Ext] g A, Words64 → PublicIs g A →
  let P := par (setOf g.row.format)
  A ∈ expandA P real used (pkDecode P (setting g).pk).1 → ∀ t0 dev cell file M x T (pick : steer.Pick) (y : Slice (Slice U8)) σ,
    some (pickOf pick) = Steering.steer (Steering.keyOf g.row.format A t0 dev cell file)
      (real.h ((setting g).tr ++ [0, 0] ++ M) 64) x T →
    session.combine g pick y = .ok (some σ) → ∀ v ∈ Fips204.verify P real used (setting g).pk M (text σ) [], v = some true

end Refine.Glaze
