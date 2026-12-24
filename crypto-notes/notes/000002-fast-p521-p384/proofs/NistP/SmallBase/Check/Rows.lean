import NistP.SmallBase.Check.Model
/-!
# Combs with the column step R ← 2R + T, on lists

As in `Model`: a point is a pair (X, N), and the square and the cube of a denominator are rescaled like a point.
-/
namespace NistP.SmallBase

/-- Twice the number of the entry of table m for column j, plus 1 if it is negated. -/
def Shape.mark (s : Shape) (u m j : Nat) : Nat :=
  let t := s.first (m + 1) - s.first m - 1
  let low := s.index u j (s.first m) t
  if u.testBit (s.columns * (s.first m + t) + j) then 2 * low else 2 * (2 ^ t - 1 - low) + 1

/-- What is added to the half scalar to get the signs, for a sum that starts at 2P. -/
def Shape.ahead (s : Shape) (n : Nat) : Nat := (2 ^ (s.columns * s.teeth) - n) / 2 - 2 ^ s.columns

/-- The same for a sum without a start; with a shift, the last tooth has the sign + in the top column alone. -/
def Shape.bare (s : Shape) (n : Nat) : Nat :=
  if s.shift = 0 then (2 ^ (s.columns * s.teeth) - n) / 2 else (2 ^ (s.columns * (s.teeth - 1)) - n) / 2 - 2 ^ (s.shift - 1) + 2 ^ (s.columns * s.teeth - 1)

/-- Points are added in pairs, by their places in a pool.  The next pool has the sums, the differences, and the points that pass. -/
structure Level where
  pairs : List (Nat × Nat)
  pass : List Nat
  deriving Repr, Inhabited

/-- How a table is made from its teeth: levels, then the pairs of each piece. -/
structure Plan where
  levels : List Level
  pieces : List (List (Nat × Nat))
  deriving Repr, Inhabited

/-- A signed sum of teeth: the teeth, and those among them with the sign +. -/
abbrev Signed := Nat × Nat
def Signed.both (pool : List Signed) (l : List (Nat × Nat)) : List Signed :=
  let p := l.map fun x => (pool.getD x.1 (0, 0), pool.getD x.2 (0, 0))
  p.map (fun x => (x.1.1 ||| x.2.1, x.1.2 ||| x.2.2)) ++ p.map fun x => (x.1.1 ||| x.2.1, x.1.2 ||| (x.2.1 ^^^ x.2.2))
def Signed.next (pool : List Signed) (L : Level) : List Signed := both pool L.pairs ++ L.pass.map (pool.getD · (0, 0))
/-- There are pairs, and those of a pair have no tooth in common. -/
def Signed.apart (pool : List Signed) (l : List (Nat × Nat)) : Bool :=
  !l.isEmpty && l.all fun x => x.1 < pool.length && x.2 < pool.length && (pool.getD x.1 (0, 0)).1 &&& (pool.getD x.2 (0, 0)).1 == 0
def Signed.sound : List Signed → List Level → Bool
  | _, [] => true
  | pool, L :: r => apart pool L.pairs && L.pass.all (· < pool.length) && sound (next pool L) r
def Signed.teeth (order : List Nat) : List Signed := order.map fun v => (2 ^ v, 2 ^ v)

/-- The entries that the pieces give, for teeth that come in this order. -/
def Plan.entries (P : Plan) (order : List Nat) : List (List Nat) :=
  P.pieces.map fun l => (Signed.both (P.levels.foldl Signed.next (Signed.teeth order)) l).map (·.2 - 2 ^ (order.length - 1))
/-- All points of the pieces have all teeth, the top one with the sign +. -/
def Plan.fine (P : Plan) (order : List Nat) : Bool :=
  let t := order.length
  let pool := P.levels.foldl Signed.next (Signed.teeth order)
  order.all (· < t) && Signed.sound (Signed.teeth order) P.levels &&
    P.pieces.all fun l => Signed.apart pool l && (Signed.both pool l).all fun x => x.1 == 2 ^ t - 1 && x.2.testBit (t - 1)
/-- And all entries are made. -/
def Plan.ok (P : Plan) (order : List Nat) : Bool := P.fine order && (List.range (2 ^ (order.length - 1))).all (P.entries order).flatten.contains

/-- U[i] with V[j], at j·|U| + i. -/
def cross (u v : List Nat) : List (Nat × Nat) := v.flatMap fun b => u.map (·, b)
/-- grow: n levels, each of which adds the next row to all points and takes it off; then the places of the points and of the rows that are left. -/
def grow : Nat → List Nat → List Nat → List Level × List Nat × List Nat
  | 0, pts, rows => ([], pts, rows)
  | n + 1, pts, rows =>
    let r := grow n (List.range (2 * pts.length)) (List.range' (2 * pts.length) (rows.length - 1))
    (⟨pts.map (·, rows.headD 0), rows.tail⟩ :: r.1, r.2)
/-- kept_table for t teeth in their order, 32 points at a time: a plan for each piece. -/
def Plan.kept (t : Nat) : List Plan :=
  let low := min (t - 1) 5
  let h := grow (t - 1 - low) [t - 1] (List.range' low (t - 1 - low) ++ List.range low)
  h.2.1.map fun j => let l := (grow low [j] h.2.2).1; ⟨h.1 ++ l.dropLast, [(l.getLastD default).pairs]⟩
def Plan.keptPlaces (t : Nat) : List Nat := (Plan.kept t).flatMap fun P => (P.entries (List.range t)).flatten
/-- once_table, for teeth in this order. -/
def sixOrder : List Nat := [2, 5, 0, 3, 1, 4]
def Plan.six : Plan := ⟨[⟨[(0, 2), (1, 3)], [4, 5]⟩, ⟨[(0, 4), (1, 5), (2, 4), (3, 5)], []⟩], [cross [1, 3, 5, 7] [0, 2, 4, 6]]⟩

/-- The state of the loop of join: z and e are F² and F³, w = N + m·e for the entry m before, and b = x·z for the entry to come. -/
structure Turn (α : Type) where
  z : α
  e : α
  X : α
  w : α
  b : α

namespace Ops
variable {α : Type} (A : Ops α)

def dbl (a : α) : α := A.add a a
def nth (l : List (α × α)) (i : Nat) : α × α := l.getD i (A.zero, A.zero)

def others : List α → List α × α
  | [q] => ([A.one], q)
  | h => A.cofactors h

/-- One sum, from minus the numerator m of its slope and the sums s of its operands' coordinates. -/
def secant (w c m : α) (s : α × α) : α × α :=
  let ws := A.mul s.1 w
  let x := A.sub (A.mul m m) ws
  (x, A.sub (A.mul m (A.add (A.sub x ws) x)) (A.mul s.2 c))
def secants (w c : α) (l : List α) (ps : List ((α × α) × (α × α))) : List (α × α) :=
  List.zipWith (fun l p => A.secant w c (A.mul (A.sub p.2.2 p.1.2) l) (A.add p.1.1 p.2.1, A.add p.1.2 p.2.2)) l ps

/-- level for one group: the sums (and the differences, if both), the further points, and the factor of the denominator. -/
def adds (both : Bool) (ps : List ((α × α) × (α × α))) (more : List (α × α)) : List (α × α) × List (α × α) × α :=
  let r := A.others (ps.map fun p => A.sub p.1.1 p.2.1)
  let d := A.dbl r.2
  let w := A.mul d d
  let c := A.mul r.2 w
  (A.secants w c r.1 ps ++ if both then A.secants w c r.1 (ps.map fun p => (p.1, A.neg p.2)) else [], more.map fun z => (A.mul z.1 w, A.mul (A.dbl z.2) c), d)

/-- level for pairs that are each over a denominator of their own: the sums over one F, and (F², F³). -/
def merge (ps : List (((α × α) × (α × α)) × α)) : List (α × α) × (α × α) :=
  let h := ps.map fun p => A.sub p.1.1.1 p.1.2.1
  let r := A.cofactors (List.zipWith (fun p h => A.dbl (A.mul p.2 h)) ps h)
  let zz := A.mul r.2 r.2
  ((List.zipWith (fun p (x : α × α) =>
      let q := A.mul x.1 x.2
      let w := A.mul (A.dbl q) (A.dbl q)
      A.secants w (A.mul q w) [x.2] [p.1]) ps (h.zip r.1)).flatten, zz, A.mul r.2 zz)

/-- The tree of one column down to two points, with their denominator.  Of an odd number, the point in the middle waits. -/
def thin : Nat → List (α × α) × α → List (α × α) × α
  | 0, st => st
  | f + 1, st =>
    let n := st.1.length
    if n ≤ 2 then st else
      let r := A.adds false ((st.1.take (n / 2)).zip (st.1.drop (n - n / 2))) ((st.1.take (n - n / 2)).drop (n / 2))
      thin f (r.1 ++ r.2.1, A.mul st.2 r.2.2)

/-- The sums of the c columns of two or more rows, over one denominator. -/
def cols (c : Nat) (ps : List (α × α)) : List (α × α) × (α × α) :=
  let rows := ps.length / c
  A.merge ((List.range c).map fun j =>
    let t := A.thin rows ((List.range rows).map fun m => A.nth ps (c * m + j), A.one)
    ((A.nth t.1 0, A.nth t.1 1), t.2))

/-- step-5r4 for the entry t, with N of the entry before and X of the next. -/
def turn (s : Turn α) (m : α) (t : α × α) (v : α) : Turn α :=
  let h := A.sub s.b s.X
  let i := A.dbl (A.mul h h)
  let n := A.sub s.w (A.mul m s.e)
  let r := A.sub (A.mul t.2 s.e) n
  let E := A.sub (A.mul r r) (A.dbl (A.mul i (A.add s.b (A.dbl s.X))))
  let d := A.dbl (A.mul n h)
  let f := A.mul d i
  let k := A.add (A.mul E r) f
  let EE := A.mul E E
  let z := A.mul s.z EE
  ⟨z, A.mul s.e (A.mul EE E), A.add (A.mul t.1 z) (A.mul (A.dbl k) d), A.mul (A.dbl k) (A.add (A.dbl (A.mul (A.add k f) n)) EE), A.mul v z⟩

/-- The columns, top first. -/
def turns : Turn α → α → List (α × α) → Turn α × α
  | s, m, [] => (s, m)
  | s, m, t :: r => turns (A.turn s m t (A.nth r 0).1) t.2 r

/-- join: R ← 2R + T from the last column down.  R and its (F², F³), where F = 1 unless begun. -/
def chainUp (begun : Bool) (r z : α × α) (ts : List (α × α)) : (α × α) × (α × α) :=
  let x := (A.nth ts.reverse 0).1
  let s := A.turns ⟨z.1, z.2, r.1, r.2, if begun then A.mul x z.1 else x⟩ A.zero ts.reverse
  ((s.1.X, A.sub s.1.w (A.mul s.2 s.1.e)), s.1.z, s.1.e)

/-- sum for rows of c columns, from start on: the point, and the (F², F³) by which the denominator has grown. -/
def rowsSum (c : Nat) (start : α × α) (ps : List (α × α)) : (α × α) × (α × α) :=
  if ps.length = c then A.chainUp false start (A.one, A.one) ps else
  let t := A.cols c ps
  let r := A.chainUp false (A.raise start t.2) (A.one, A.one) t.1
  (r.1, A.raise t.2 r.2)

/-- sum with a key seen once, whose start and columns ks are over scale: its lowest c columns take those of the rows. -/
def bothSum (c : Nat) (ps : List (α × α)) (start scale : α × α) (ks : List (α × α)) : (α × α) × (α × α) :=
  let t := A.cols c ps
  let l := A.adds false ((t.1.map (A.raise · scale)).zip ((ks.take c).map (A.raise · t.2))) [t.2]
  let z := A.nth l.2.1 0
  let a := A.chainUp false start (A.one, A.one) (ks.drop c)
  let b := A.chainUp true (A.raise a.1 z) a.2 l.1
  (b.1, A.raise (A.raise z scale) b.2)

/-- sum from the top column down -/
def topSum (c : Nat) (ps : List (α × α)) : (α × α) × (α × α) :=
  let t := A.cols c ps
  let r := A.chainUp false (A.nth t.1 (c - 1)) (A.one, A.one) (t.1.take (c - 1))
  (r.1, A.raise t.2 r.2)

/-- levels, down to four points -/
def thin4 : Nat → List (α × α) × α → List (α × α) × α
  | 0, st => st
  | f + 1, st =>
    let n := st.1.length
    if n ≤ 4 then st else
      let r := A.adds false ((st.1.take (n / 2)).zip (st.1.drop (n - n / 2))) ((st.1.take (n - n / 2)).drop (n / 2))
      thin4 f (r.1 ++ r.2.1, A.mul st.2 r.2.2)

/-- The chord of p and q, with the cofactor l and the product Q -/
def meet (Q l : α) (p q : α × α) : α × α :=
  let w := A.mul (A.dbl Q) (A.dbl Q)
  A.secant w (A.mul Q w) (A.mul (A.sub q.2 p.2) l) (A.add p.1 q.1, A.add p.2 q.2)
/-- Twice the denominator of a column of four points, times the differences in its pairs -/
def ahead4 (t : List (α × α) × α) : α := A.mul (A.dbl (A.mul (A.sub (A.nth t.1 0).1 (A.nth t.1 2).1) (A.sub (A.nth t.1 1).1 (A.nth t.1 3).1))) t.2
/-- two_sums: R and its denominator but for that of the next column, then the columns, top first -/
def twoUp : Option (α × α) → α → List (List (α × α) × α) → (α × α) × α
  | R, z, [] => (R.getD (A.zero, A.zero), z)
  | R, z, t :: l =>
    let h0 := A.sub (A.nth t.1 0).1 (A.nth t.1 2).1
    let h1 := A.sub (A.nth t.1 1).1 (A.nth t.1 3).1
    let Q := A.mul (A.mul h0 h1) z
    let a := A.meet Q (A.mul h1 z) (A.nth t.1 0) (A.nth t.1 2)
    let b := A.meet Q (A.mul h0 z) (A.nth t.1 1) (A.nth t.1 3)
    let F := A.mul (A.ahead4 t) z
    let u : ((α × α) × (α × α)) × α := match R with
      | none => ((a, b), F)
      | some r => let e0 := A.sub r.1 a.1; let e1 := A.sub r.1 b.1; ((A.meet (A.mul e0 e1) e1 r a, A.meet (A.mul e0 e1) e0 r b), A.mul (A.dbl F) (A.mul e0 e1))
    let q := A.sub u.1.1.1 u.1.2.1
    let g := l.head?.elim A.one A.ahead4
    twoUp (some (A.meet (A.mul q g) g u.1.1 u.1.2)) (A.mul (A.dbl u.2) q) l
def twoSums (c : Nat) (ps : List (α × α)) : (α × α) × (α × α) :=
  let rows := ps.length / c
  let r := A.twoUp none A.one ((List.range c).reverse.map fun j => A.thin4 rows ((List.range rows).map fun m => A.nth ps (c * m + j), A.one))
  (r.1, A.mul r.2 r.2, A.mul r.2 (A.mul r.2 r.2))

/-- What pick and scan give for the rows: row i has table i of t, or behind these of t'. -/
def rows (s : Shape) (sides : Nat) (t t' : List (List (α × α))) (u u' : Nat) : List (α × α) :=
  (List.range (sides * s.count * s.columns)).map fun k =>
    let i := k / s.columns
    A.entry ((if i < s.count then t else t').getD (i % s.count) []) (s.mark (if i < s.count then u else u') (i % s.count) (k % s.columns))

/-! ## The slope plane, with η six times as large -/

def plane (σ η t H : α) : Plane α := let w := A.sub H σ; ⟨A.sub w t, t, w, σ, η⟩
def triple (a : α) : α := A.add (A.dbl a) a

/-- plane_enter: σ, η, t and H of the point (x, n), and n² − 4·(x³ − 3x). -/
def entry6 (x n : α) : List α × α :=
  let u := A.sub (A.mul x x) A.one
  let g := A.mul n n
  let l := A.triple u
  let c := A.dbl (A.mul (A.sub (A.sub u A.one) A.one) x)
  let gg := A.mul g g
  let d := A.sub (A.mul g (A.triple x)) (A.mul l l)
  let r := A.sub (A.dbl (A.mul l d)) gg
  ([A.mul (A.mul d d) d, A.mul (A.triple n) (A.dbl r), A.mul r r, A.mul gg r], A.sub (A.sub g c) c)

/-- plane_leave: the point (X, N·Z²) over Z/3. -/
def exit3 (p : Plane α) : (α × α) × α :=
  let H := A.add p.w p.σ
  let v := A.dbl (A.dbl (A.mul p.t p.σ))
  let l := A.add H p.t
  let b := A.mul H v
  let a := A.add v (A.mul l l)
  ((A.triple (A.mul (A.sub (A.mul a a) (A.dbl (A.triple (A.mul l b)))) a), A.dbl b), A.mul (A.mul p.η p.η) (A.mul p.σ p.η))

/-- common: such points over the product F of their Z, and (F², F³). -/
def common3 (ps : List ((α × α) × α)) : List (α × α) × (α × α) :=
  let r := A.cofactors (ps.map (·.2))
  let qq := A.mul r.2 r.2
  let k := A.triple (A.triple qq)
  (List.zipWith (fun p l => let l := A.triple l; (A.mul p.1.1 (A.mul l l), A.mul (A.mul p.1.2 l) k)) ps r.1, qq, A.mul r.2 qq)

/-- The states of 2P and of the teeth. -/
def states (s : Shape) (p : Plane α) : Plane α × List (Plane α) :=
  let two := A.double p
  let l := p :: A.chain s.columns (s.teeth - 1) (A.doubles (s.columns - 1) two)
  (two, if s.shift = 0 then l else l.dropLast ++ [A.doubles s.shift p])

/-! ## Tables -/

def picked (pool : List (α × α)) (l : List (Nat × Nat)) : List ((α × α) × (α × α)) := l.map fun x => (A.nth pool x.1, A.nth pool x.2)
/-- The pool, and points that are carried along. -/
def next (st : List (α × α) × List (α × α)) (L : Level) : List (α × α) × List (α × α) :=
  let r := A.adds true (A.picked st.1 L.pairs) (L.pass.map (A.nth st.1) ++ st.2)
  (r.1 ++ r.2.1.take L.pass.length, r.2.1.drop L.pass.length)
/-- For each piece its points, and what was carried. -/
def made (P : Plan) (teeth more : List (α × α)) : List (List (α × α) × List (α × α)) :=
  let st := P.levels.foldl A.next (teeth, more)
  P.pieces.map fun l => let r := A.adds true (A.picked st.1 l) st.2; (r.1, r.2.1)

/-- new_comb before the inversions: the pieces of all tables, each with its (F², F³), and the start behind the first table. -/
def keptComb (s : Shape) (p : Plane α) : List (List (α × α) × (α × α)) :=
  let st := A.states s p
  (List.range s.count).flatMap fun m =>
    let ts := (st.2.take (s.first (m + 1))).drop (s.first m)
    let c := A.common3 ((ts ++ if m = 0 ∧ s.join = 0 then [st.1] else []).map A.exit3)
    ((Plan.kept ts.length).flatMap fun P => (A.made P (c.1.take ts.length) [c.2]).map fun x => (x.1, A.nth x.2 0)) ++
      if m = 0 ∧ s.join = 0 then [(c.1.drop ts.length, c.2)] else []

/-- new_comb for a point seen once, with the random scale f in the denominator: the entries, the start, and (F², F³). -/
def onceComb (s : Shape) (p : Plane α) (f : α) : List (α × α) × (α × α) × (α × α) :=
  let st := A.states s p
  let c := A.common3 ((sixOrder.map (st.2.getD · p) ++ [st.1]).map A.exit3 ++ [((A.zero, A.zero), f)])
  let r := (A.made Plan.six (c.1.take 6) [A.nth c.1 6, c.2]).headD ([], [])
  (r.1, A.nth r.2 0, A.nth r.2 1)

end Ops

/-- Table and entry of what keptComb gives, in order; the start is entry 0 of table count. -/
def Shape.places (s : Shape) : List (Nat × Nat) :=
  (List.range s.count).flatMap fun m => (Plan.keptPlaces (s.first (m + 1) - s.first m)).map (m, ·) ++ if m = 0 ∧ s.join = 0 then [(s.count, 0)] else []
def sixPlaces : List Nat := (Plan.six.entries sixOrder).flatten

end NistP.SmallBase
