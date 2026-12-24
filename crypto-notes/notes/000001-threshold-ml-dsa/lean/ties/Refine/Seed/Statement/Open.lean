import Refine.Seed.Statement.Field
import Seed.Statement.Dealing

/-!
# Decoding and opening refine the model

Senders at distinct points each post a vector, and each column of these vectors should lie on one polynomial of low
degree. The decoder keeps a list of active senders. It accepts them if they agree in every column, and else drops
senders by the method of Berlekamp and Welch. It first tests that the points differ, that each has a full row, that
points and values lie below 3329 and that the degree is below 387. The functions below follow the code step by step, so
that the claims on the decoder bind its whole result on any input. The claims on these functions then say what the model needs: an accepted
set lies on one polynomial in each column (Seed.Dealing.OnPoly), the values read are those of this polynomial
(Seed.through), true values come out when at most f senders lie, and a list that is cut, spread and decoded
(Seed.Dealing.basis) comes back.
-/

namespace Refine.Seed

open Aeneas Aeneas.Std Aeneas.Std.WP Finset Polynomial varve

/-! ## Rust values as model values -/

/-- Values as the words that hold them, each below 3329. -/
def residues (l : List F) : List ℕ := l.map ZMod.val
/-- Vectors of words as rows of values. -/
def rowVals (m : List (alloc.vec.Vec U16)) : List (List F) := m.map fun r => fvs r.val
/-- One row of len values or more for each sender, with points and values below 3329. -/
def Sent (xs : List U16) (rows : List (alloc.vec.Vec U16)) (len : ℕ) : Prop :=
  Reduced xs ∧ rows.length = xs.length ∧ xs.length < Usize.max ∧ ∀ r ∈ rows, len ≤ r.length ∧ Reduced r.val
/-- What the decoder tests first: a degree below need, and below 387 so that no sum wraps, distinct points and full rows,
all below 3329. -/
def Decodable (d need : ℕ) (xs : List U16) (rows : List (alloc.vec.Vec U16)) (len : ℕ) : Prop :=
  d < need ∧ d < 387 ∧ Sent xs rows len ∧ (fvs xs).Nodup
/-- Each place names a sender. -/
def Places (act : List Usize) (xs : List U16) : Prop := act.length < Usize.max ∧ ∀ i ∈ act, i.val < xs.length

/-! ## The decoder

xs holds the senders' points and rows their vectors. A sender is named by its place in xs. -/

/-- Entry c of row i. -/
def cell (rows : List (List F)) (i c : ℕ) : F := (rows.getD i []).getD c 0
/-- The value at x of the polynomial through the senders of base, in column c. -/
def interp (xs : List F) (rows : List (List F)) (base : List ℕ) (x : F) (c : ℕ) : F :=
  (List.zipWith (fun w i => w * cell rows i c) (lagrange (base.map (xs.getD · 0)) x) base).sum
/-- The values at x of the polynomials through the first d + 1 senders of act, in the columns below len. -/
def valueAt (d : ℕ) (xs : List F) (rows : List (List F)) (act : List ℕ) (len : ℕ) (x : F) : List F :=
  (List.range len).map (interp xs rows (act.take (d + 1)) x)
/-- Among the n columns from a on: the first in which the first sender of act that differs at all lies off the
polynomial through the first d + 1. -/
def misfitAt (d : ℕ) (xs : List F) (rows : List (List F)) (act : List ℕ) (a n : ℕ) : Option ℕ :=
  (act.drop (d + 1)).findSome? fun s => (List.range' a n).find? fun c =>
    interp xs rows (act.take (d + 1)) (xs.getD s 0) c ≠ cell rows s c

/-- The first row from r on with a nonzero entry in column c. -/
def pivotAt (m : List (List F)) (r c : ℕ) : Option ℕ := (List.range' r (m.length - r)).find? (cell m · c ≠ 0)
/-- The row times a, and the row less a times another, both from column c on. -/
def scaleFrom (row : List F) (a : F) (c : ℕ) : List F := row.mapIdx fun k x => if c ≤ k then x * a else x
def subtractFrom (row : List F) (a : F) (top : List F) (c : ℕ) : List F :=
  row.mapIdx fun k x => if c ≤ k then x - a * top.getD k 0 else x
/-- Each row but r less its entry in column c times top. -/
def clearRows (m : List (List F)) (r : ℕ) (top : List F) (c : ℕ) : List (List F) :=
  m.mapIdx fun i row => if i = r then row else subtractFrom row (row.getD c 0) top c
/-- One column of Gauss-Jordan elimination, on the rows and the columns that have a pivot so far. -/
def eliminate (st : List (List F) × List ℕ) (c : ℕ) : List (List F) × List ℕ :=
  match pivotAt st.1 st.2.length c with
  | none => st
  | some i =>
    let top := scaleFrom (st.1.getD i []) (cell st.1 i c)⁻¹ c
    (clearRows ((st.1.set i (st.1.getD st.2.length [])).set st.2.length top) st.2.length top c, st.2 ++ [c])
/-- A solution in n unknowns of the rows m, whose last entries are the right sides, with 0 for each free unknown.
It means nothing if the system has no solution. -/
def solveRows (m : List (List F)) (n : ℕ) : List F :=
  let st := (List.range n).foldl eliminate (m, [])
  (List.range n).map fun j => ((st.2.idxOf? j).map (cell st.1 · n)).getD 0
/-- The equation Q(x) = y E(x) in the d + e + 1 coefficients of Q and the e lower ones of a monic E of degree e. -/
def equationOf (d e : ℕ) (x y : F) : List F :=
  (List.range (d + e + 1)).map (x ^ ·) ++ (List.range e).map (fun k => -(y * x ^ k)) ++ [y * x ^ e]
/-- E(x) by Horner's rule, from a solution that ends in the lower coefficients of E. -/
def locatorAt (d e : ℕ) (sol : List F) (x : F) : F :=
  (List.range e).foldl (fun v k => v * x + sol.getD (d + 2 * e - k) 0) 1
/-- The first d + 1 senders of act at which E does not vanish, for the E that column c gives, of the largest degree
that the number of senders allows. -/
def trustedAt (d : ℕ) (xs : List F) (rows : List (List F)) (act : List ℕ) (c : ℕ) : List ℕ :=
  let e := (act.length - d - 1) / 2
  let sol := solveRows (act.map fun i => equationOf d e (xs.getD i 0) (cell rows i c)) (d + 2 * e + 1)
  (act.filter fun i => locatorAt d e sol (xs.getD i 0) ≠ 0).take (d + 1)
/-- The senders of act that lie, in column c, on the polynomial through the trusted ones. -/
def keptAt (d : ℕ) (xs : List F) (rows : List (List F)) (act : List ℕ) (c : ℕ) : List ℕ :=
  act.filter fun i => interp xs rows (trustedAt d xs rows act c) (xs.getD i 0) c = cell rows i c
/-- The decoder on the active senders act, which agree in all columns below a. It tests 4,096 columns at a time. A
column with a misfit must drop a sender, and fewer than need senders are too few. Each turn passes a column or drops
a sender, so it ends. -/
def agreeFrom (d need : ℕ) (xs : List F) (rows : List (List F)) (len : ℕ) (act : List ℕ) (a : ℕ) : Option (List ℕ) :=
  if act.length < need then none
  else if a < len then
    match misfitAt d xs rows act a (min (len - a) 4096) with
    | none => agreeFrom d need xs rows len act (a + min (len - a) 4096)
    | some c =>
      if (keptAt d xs rows act c).length < act.length then agreeFrom d need xs rows len (keptAt d xs rows act c) a
      else none
  else some act
termination_by act.length + (len - a)
decreasing_by all_goals omega
/-- The senders that the decoder accepts, if any. -/
def agreed (d need : ℕ) (xs : List F) (rows : List (List F)) (len : ℕ) : Option (List ℕ) :=
  agreeFrom d need xs rows len (List.range xs.length) 0

/-! ## Vectors on the log, and long lists -/

/-- A range lies in the delivery, and the bytes that it holds. -/
def Within (b : List U8) (s : log.Span) : Prop := s.«from».val ≤ s.«to».val ∧ s.«to».val ≤ b.length
def spanOf (b : List U8) (s : log.Span) : List ℕ := Rust.nats ((b.take s.«to».val).drop s.«from».val)
/-- The senders whose range holds len packed values, with these values. -/
def gathered (b : List U8) (len : ℕ) (l : List (U16 × log.Span)) : List (U16 × List ℕ) :=
  l.filterMap fun q => (unpack12 (spanOf b q.2) len).map (q.1, ·)
/-- p holds these senders and vectors, of length len. -/
def PointsAre (p : open.Points) (len : ℕ) (l : List (U16 × List ℕ)) : Prop :=
  p.len.val = len ∧ p.xs.val = l.map (·.1) ∧ p.rows.val.map (fun r => Rust.nats r.val) = l.map (·.2)
/-- The number of columns when len values are cut into f + 1 rows. -/
def columnsOf (f len : ℕ) : ℕ := (len + f) / (f + 1)
/-- The slice for the reader at x: each column of the list l, filled with zeros, is the polynomial of degree f with
its values at -1, ..., -(f + 1), and the slice holds their values at x. -/
noncomputable def sliceFor (f : ℕ) (l : List F) (x : F) : List F :=
  (List.range (columnsOf f l.length)).map fun c =>
    ∑ k : Fin (f + 1), (_root_.Seed.Dealing.basis f k).eval x * l.getD (k.val * columnsOf f l.length + c) 0
/-- The first n values at -1, ..., -(f + 1), row after row, of w columns that 2f + 1 senders agree on. -/
def listed (f : ℕ) (xs : List F) (rows : List (List F)) (w n : ℕ) : Option (List F) :=
  (agreed f (2 * f + 1) xs rows w).map fun act =>
    ((List.range (f + 1)).flatMap fun k => valueAt f xs rows act w (-((k : F) + 1))).take n

/-! ## The claims on the code -/

open Classical in
/-- The decoder on any input, and the reading of values, an inner call. -/
def Decoder : Prop :=
  (∀ (d need : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (len : Usize),
    decode.agree d need xs rows len ⦃ r => r.map (fun v => Rust.nats v.val) =
      if Decodable d.val need.val xs.val rows.val len.val then agreed d.val need.val (fvs xs.val) (rowVals rows.val) len.val
      else none ⦄) ∧
  ∀ (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (len : Usize) (x : U16),
    d.val < act.length → d.val < 387 → Sent xs.val rows.val len.val → Places act.val xs.val →
    decode.value_at d xs rows act len x ⦃ r => Rust.nats r.val =
      residues (valueAt d.val (fvs xs.val) (rowVals rows.val) (Rust.nats act.val) len.val (fv x)) ⦄

/-- Vectors from a delivery, on any bytes: a range counts exactly if it holds len packed values. The ranges are those
that the reading of the log gave (Refine.Seed.Log.Reading). -/
def Gathering : Prop :=
  (∀ (p : open.Points) (l : List (U16 × List ℕ)) (j : U16) (b : Slice U8) (s : log.Span),
    PointsAre p p.len.val l → l.length < Usize.max → packedLen p.len.val ≤ Usize.max → Within b.val s →
    open.Points.add p j b s ⦃ q => PointsAre q p.len.val (l ++ gathered b.val p.len.val [(j, s)]) ⦄) ∧
  (∀ (posts : Slice log.Post) (b : Slice U8) (len : Usize),
    packedLen len.val ≤ Usize.max → (∀ q ∈ posts.val, Within b.val q.body) →
    open.Points.of_bodies posts b len ⦃ p =>
      PointsAre p len.val (gathered b.val len.val (posts.val.map fun q => (q.sender, q.body))) ⦄) ∧
  ∀ (posts : Slice log.Post) (b : Slice U8) (len : Usize),
    packedLen len.val ≤ Usize.max → (∀ q ∈ posts.val, ∀ s ∈ q.part, Within b.val s) →
    open.Points.of_parts posts b len ⦃ p =>
      PointsAre p len.val (gathered b.val len.val (posts.val.filterMap fun q => q.part.map (q.sender, ·))) ⦄

open Classical in
/-- Openings, on any senders, rows and degrees: the values at 0, the values at given points, and a long list
whose f + 1 rows fit a word together. -/
def Opening : Prop :=
  (∀ (p : open.Points) (d need : Usize),
    open.Points.open p d need ⦃ r => r.map (fun v => Rust.nats v.val) =
      if Decodable d.val need.val p.xs.val p.rows.val p.len.val then
        (agreed d.val need.val (fvs p.xs.val) (rowVals p.rows.val) p.len.val).map fun act =>
          residues (valueAt d.val (fvs p.xs.val) (rowVals p.rows.val) act p.len.val 0)
      else none ⦄) ∧
  (∀ (p : open.Points) (f : Usize) (ys : Slice U16),
    open.Points.show p f ys ⦃ r => r.map (fun m => m.val.map fun v => Rust.nats v.val) =
      if Decodable f.val (2 * f.val + 1) p.xs.val p.rows.val p.len.val then
        (agreed f.val (2 * f.val + 1) (fvs p.xs.val) (rowVals p.rows.val) p.len.val).map fun act =>
          ys.val.map fun y => residues (valueAt f.val (fvs p.xs.val) (rowVals p.rows.val) act p.len.val (fv y))
      else none ⦄) ∧
  ∀ (p : open.Points) (f n : Usize),
    (Decodable f.val (2 * f.val + 1) p.xs.val p.rows.val p.len.val → (f.val + 1) * p.len.val ≤ Usize.max) →
    open.Points.list p f n ⦃ r => r.map (fun v => Rust.nats v.val) =
      if Decodable f.val (2 * f.val + 1) p.xs.val p.rows.val p.len.val then
        (listed f.val (fvs p.xs.val) (rowVals p.rows.val) p.len.val n.val).map residues
      else none ⦄

/-- The first round of a long list: the number of columns, one packed slice for each reader and nothing for the other
parties, and packing. -/
def Spreading : Prop :=
  (∀ f len : Usize, f.val < Usize.max → open.columns f len ⦃ r => r.val = columnsOf f.val len.val ⦄) ∧
  (∀ (n f : Usize) (readers l : Slice U16), f.val < 387 → readers.val.Nodup →
    (∀ x ∈ readers.val, 1 ≤ x.val ∧ x.val ≤ n.val) → Reduced l.val → packedLen (l.length + f.val) ≤ Usize.max →
    open.spread n f readers l ⦃ r => r.val.map (fun v => Rust.nats v.val) = (List.range' 1 n.val).map fun j =>
      if j ∈ Rust.nats readers.val then pack12 (residues (sliceFor f.val (fvs l.val) j)) else [] ⦄) ∧
  ∀ v : Slice U16, (∀ x ∈ v.val, x.val < 4096) → packedLen v.length ≤ Usize.max →
    open.packed v ⦃ r => Rust.nats r.val = pack12 (Rust.nats v.val) ⦄

/-- The private steps, lowest first. -/
def DecoderSteps : Prop :=
  (∀ (xs : Slice U16) (act : Slice Usize), Places act.val xs.val →
    decode.points xs act ⦃ r => r.val = act.val.map fun i => xs.val[i.val]! ⦄) ∧
  (∀ a b : Slice U16, a.length ≤ b.length → decode.first_difference a b ⦃ r =>
    r.map (·.val) = (List.range a.length).find? fun i => a.val[i]! ≠ b.val[i]! ⦄) ∧
  (∀ (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (a n : Usize),
    d.val < act.length → d.val < 387 → Sent xs.val rows.val (a.val + n.val) → Places act.val xs.val →
    decode.misfit d xs rows act a n ⦃ r =>
      r.map (·.val) = misfitAt d.val (fvs xs.val) (rowVals rows.val) (Rust.nats act.val) a.val n.val ⦄) ∧
  (∀ (m : Slice (alloc.vec.Vec U16)) (r c : Usize), (∀ v ∈ m.val, c.val < v.length ∧ Reduced v.val) →
    decode.pivot m r c ⦃ o => o.map (·.val) = pivotAt (rowVals m.val) r.val c.val ⦄) ∧
  (∀ (row : Slice U16) (a : U16) (c : Usize), Reduced row.val →
    decode.scale row a c ⦃ r => Rust.nats r.val = residues (scaleFrom (fvs row.val) (fv a) c.val) ⦄) ∧
  (∀ (row : Slice U16) (a : U16) (top : Slice U16) (c : Usize), Reduced row.val → top.length ≤ row.length →
    decode.subtract row a top c ⦃ r =>
      Rust.nats r.val = residues (subtractFrom (fvs row.val) (fv a) (fvs top.val) c.val) ⦄) ∧
  (∀ (m : Slice (alloc.vec.Vec U16)) (r : Usize) (top : Slice U16) (c : Usize),
    (∀ v ∈ m.val, c.val < v.length ∧ top.length ≤ v.length ∧ Reduced v.val) →
    decode.clear m r top c ⦃ o => o.val.map (fun v => Rust.nats v.val) =
      (clearRows (rowVals m.val) r.val (fvs top.val) c.val).map residues ⦄) ∧
  (∀ (m : alloc.vec.Vec (alloc.vec.Vec U16)) (n : Usize), (∀ v ∈ m.val, v.length = n.val + 1 ∧ Reduced v.val) →
    decode.solve m n ⦃ r => Rust.nats r.val = residues (solveRows (rowVals m.val) n.val) ⦄) ∧
  (∀ (d e : Usize) (x y : U16), d.val + 2 * e.val + 2 ≤ Usize.max →
    decode.equation d e x y ⦃ r => Rust.nats r.val = residues (equationOf d.val e.val (fv x) (fv y)) ⦄) ∧
  (∀ (d e : Usize) (sol : Slice U16) (x : U16), d.val + 2 * e.val < sol.length →
    decode.locator d e sol x ⦃ r => r.val = (locatorAt d.val e.val (fvs sol.val) (fv x)).val ⦄) ∧
  (∀ (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (c : Usize),
    d.val < act.length → Sent xs.val rows.val (c.val + 1) → Places act.val xs.val →
    decode.trusted d xs rows act c ⦃ r =>
      Rust.nats r.val = trustedAt d.val (fvs xs.val) (rowVals rows.val) (Rust.nats act.val) c.val ⦄) ∧
  (∀ (d : Usize) (xs : Slice U16) (rows : Slice (alloc.vec.Vec U16)) (act : Slice Usize) (c : Usize),
    d.val < act.length → d.val < 387 → Sent xs.val rows.val (c.val + 1) → Places act.val xs.val →
    decode.survivors d xs rows act c ⦃ r => r.map (fun v => Rust.nats v.val) =
      let kept := keptAt d.val (fvs xs.val) (rowVals rows.val) (Rust.nats act.val) c.val
      if kept.length < act.length then some kept else none ⦄) ∧
  (∀ v : Slice U16, decode.reduced v ⦃ r => (r = true ↔ Reduced v.val) ⦄) ∧
  (∀ xs : Slice U16, decode.distinct xs ⦃ r => (r = true ↔ xs.val.Nodup) ⦄) ∧
  (∀ (rows : Slice (alloc.vec.Vec U16)) (len : Usize),
    decode.full rows len ⦃ r => (r = true ↔ ∀ v ∈ rows.val, len.val ≤ v.length ∧ Reduced v.val) ⦄) ∧
  (∀ f : Usize, f.val < 3329 → open.slots f ⦃ r => Rust.nats r.val = (List.range (f.val + 1)).map (3328 - ·) ⦄) ∧
  ∀ (l : Slice U16) (k w : Usize), k.val * w.val + w.val ≤ Usize.max →
    open.cut l k w ⦃ r => r.val = (List.range w.val).map fun c => l.val.getD (k.val * w.val + c) 0#u16 ⦄

/-! ## What the decoder means -/

/-- The points of some senders, and the value that the sender at a point sent in column c. -/
def pointsOf (xs : List F) (act : List ℕ) : Finset F := (act.map (xs.getD · 0)).toFinset
def sent (xs : List F) (rows : List (List F)) (c : ℕ) (x : F) : F := cell rows (xs.idxOf x) c

/-- Reading at a point is the model's interpolation through the senders of the base. -/
def Interpolates : Prop := ∀ (xs : List F) (rows : List (List F)) (base : List ℕ) (x : F) (c : ℕ),
  xs.Nodup → base.Nodup → (∀ i ∈ base, i < xs.length) →
    interp xs rows base x c = _root_.Seed.through (pointsOf xs base) (sent xs rows c) x

/-- Soundness, whatever was sent. Accepted senders number need or more and lie on one polynomial of degree at most d
in each column, and the values read are those of this polynomial. -/
def AgreedSound : Prop := ∀ (d need len : ℕ) (xs : List F) (rows : List (List F)), xs.Nodup → d < need →
  ∀ act ∈ agreed d need xs rows len, act.Sublist (List.range xs.length) ∧ need ≤ #(pointsOf xs act) ∧
    ∀ c < len, _root_.Seed.Dealing.OnPoly d (pointsOf xs act) (sent xs rows c) ∧
      ∀ Q : F[X], Q.natDegree ≤ d → (∀ j ∈ pointsOf xs act, Q.eval j = sent xs rows c j) →
        ∀ x, (valueAt d xs rows act len x).getD c 0 = Q.eval x

/-- Progress. If need or more senders H agree in each column, and they outnumber the others by more than d, the
decoder accepts a set that holds them all. -/
def AgreedComplete : Prop := ∀ (d need len : ℕ) (xs : List F) (rows : List (List F)) (H : Finset F),
  xs.Nodup → d < need → H ⊆ xs.toFinset → need ≤ #H → xs.length + d < 2 * #H →
  (∀ c < len, _root_.Seed.Dealing.OnPoly d H (sent xs rows c)) →
    ∃ act ∈ agreed d need xs rows len, H ⊆ pointsOf xs act

/-- True values. Let at most f senders lie, one set of liars for all columns, and the others send points of
polynomials Q c of degree at most f. Then a decoding on 2f + 1 senders reads these polynomials, and there is one if
2f + 1 senders are true. -/
def TrueValues : Prop := ∀ (f len : ℕ) (xs : List F) (rows : List (List F)) (liars : Finset F) (Q : ℕ → F[X]),
  xs.Nodup → #liars ≤ f →
  (∀ c < len, (Q c).natDegree ≤ f ∧ ∀ j ∈ xs.toFinset \ liars, sent xs rows c j = (Q c).eval j) →
    (∀ act ∈ agreed f (2 * f + 1) xs rows len, ∀ x,
      valueAt f xs rows act len x = (List.range len).map fun c => (Q c).eval x) ∧
    (2 * f + 1 ≤ #(xs.toFinset \ liars) → (agreed f (2 * f + 1) xs rows len).isSome)

/-- A long list comes back. Let at most f senders lie and the others post their slices of the list l. Then the second
round gives l or nothing, and l if 2f + 1 senders are true. -/
def ListReturns : Prop := ∀ (f : ℕ) (l xs : List F) (rows : List (List F)) (liars : Finset F),
  f < 3329 → xs.Nodup → #liars ≤ f → (∀ j ∈ xs.toFinset \ liars, rows.getD (xs.idxOf j) [] = sliceFor f l j) →
    (∀ y ∈ listed f xs rows (columnsOf f l.length) l.length, y = l) ∧
    (2 * f + 1 ≤ #(xs.toFinset \ liars) → listed f xs rows (columnsOf f l.length) l.length = some l)

/-- A packed opening's first round. Let at most f senders lie, and the others post their slices, at the reader r, of the
values at their points h of polynomials G i of degree at most f. Then r's decoding at 0 is its slice of the values at 0
of the G i, and there is one if 2f + 1 senders are true. -/
def SliceReturns : Prop := ∀ (f len : ℕ) (xs : List F) (rows : List (List F)) (liars : Finset F) (G : ℕ → F[X]) (r : F),
  xs.Nodup → #liars ≤ f → (∀ i < len, (G i).natDegree ≤ f) →
  (∀ h ∈ xs.toFinset \ liars, rows.getD (xs.idxOf h) [] = sliceFor f ((List.range len).map fun i => (G i).eval h) r) →
    (∀ act ∈ agreed f (2 * f + 1) xs rows (columnsOf f len),
      valueAt f xs rows act (columnsOf f len) 0 = sliceFor f ((List.range len).map fun i => (G i).eval 0) r) ∧
    (2 * f + 1 ≤ #(xs.toFinset \ liars) → (agreed f (2 * f + 1) xs rows (columnsOf f len)).isSome)

/-- Points gathered from the posts of rising senders below 3329 suit the decoder: their points are distinct and below
3329, and each row holds len values below 3329. -/
def GatheredSent : Prop := ∀ (p : open.Points) (b : List U8) (len : ℕ) (l : List (U16 × log.Span)),
  PointsAre p len (gathered b len l) → (l.map (·.1.val)).Pairwise (· < ·) → (∀ q ∈ l, q.1.val < 3329) →
  p.xs.length < Usize.max → Sent p.xs.val p.rows.val p.len.val ∧ (fvs p.xs.val).Nodup

end Refine.Seed
