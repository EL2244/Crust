import Refine.SeedEngineFirm.Statement.Claims
import Refine.SeedEngineFirm.Statement.Vectors
import Refine.SeedEngineFirm.Statement.ProveCalls
import Refine.SeedEngineFirm.Statement.Record
/-! # Sheets

Rows in section 4 of specs/exact-robust.md and section 3 of specs/frazil-robust.md. A holder's sheet holds its points of the rows on a
prover j, and a shadow's sheet their public terms. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.SeedEngine.Batch.Check
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.program.firm (Test)
open Prove (Book Rows IsBook)

/-- The terms, the prover, the set-up and number of the holder if any, the rows, and what names them. -/
structure Page where
  terms : keys.Terms
  j : ℕ
  owner : Option (Bytes × ℕ)
  book : Book
  named : Bytes
def ownerOf (keys : Option keys.Keys) : Option (Bytes × ℕ) := keys.map fun k => (bytes k.«name».val, k.me.val)
structure IsSheet (s : Sheet) (p : Page) : Prop where
  fixed : s.terms = p.terms ∧ s.j.val = p.j ∧ s.owner.map (fun a => (bytes a.1.val, a.2.val)) = p.owner ∧ bytes s.named.val = p.named
  book : IsBook s.book p.book ∧ p.book.Ok ∧ p.book.Closed ∧ ∀ y ∈ p.book.stars, y.m = degreeOf p.terms
/-- All entries of a book, and a sheet with room for n more entries or bytes. -/
def entries (y : Book) : ℕ := y.sizes.flatten.sum + y.shorts + y.stars.length + y.grids.length + y.spent.length +
  (y.grids.map fun g => g.left.length + g.right.length).sum + (y.stars.map fun s => (s.lefts.map (·.2.2.length)).sum).sum
def Page.Room (p : Page) (n : ℕ) : Prop := Valid p.terms ∧ entries p.book + n < 2 ^ 30 ∧ p.named.length + n < 2 ^ 40
def Page.note (p : Page) (b : Bytes) : Page := { p with named := p.named ++ b }
/-- The byte that names a ring. -/
def ringByte (ring : Ring) : ℕ := classOf ring + 8 * ((match ring with | .Z n | .L n => n.val | _ => 0) % 32)
def IsWholeRing (r : Ring) : Prop := r ∈ [program.Ring.K, .F, .Six, .P26, .Large6] ∨ ∃ n, r = .L n

/-! ## Rows with no place -/
def rowsOn {R : Type} [CommRing R] (r : Rows R) (l : List R) : Rows R := l.foldl Rows.row r
/-- One row for each lane of v, in the ring of accounts that holds it. -/
def plainRows (ring : Ring) (v : Vec) (y : Book) : Option Book := match ring with
  | .Bit | .K => some { y with k := rowsOn y.k v.ks }
  | .Residue => some { y with f := rowsOn y.f (v.qs.map inF) }
  | .F => some { y with f := rowsOn y.f v.fs }
  | .Short => some { y with p := rowsOn y.p (v.ss.map inP) }
  | .P26 => some { y with p := rowsOn y.p v.ts }
  | .L n => if n.val = 22 then some { y with b := rowsOn y.b (v.ls 22) } else none
  | .Large => some { y with g := rowsOn y.g (v.larges.map Large.inSix) }
  | .Large6 => some { y with g := rowsOn y.g v.large6s }
  | _ => none
/-- One row from the products of two vectors and a linear part. -/
def productRow (ring : Ring) (a b c : Vec) (y : Book) : Book := match ring with
  | .K => { y with k := y.k.append (a.ks.zip b.ks, c.ks.getD 0 0) }
  | .F => { y with f := y.f.append (a.fs.zip b.fs, c.fs.getD 0 0) }
  | .P26 => { y with p := y.p.append (a.ts.zip b.ts, c.ts.getD 0 0) }
  | _ => { y with g := y.g.append (a.large6s.zip b.large6s, c.large6s.getD 0 0) }
/-- The word of j that hides a value of a ring, as whole values or points, times the weight of j among U at slot 0. -/
def weighedWord (t : keys.Terms) (ring : Ring) (lanes U j : ℕ) (word : Vec) : Vec :=
  narrowed ring ((wholeOf (degreeOf t) ring lanes word).scale (weightsAt t U j 0))
/-- The words hold count rows of a ring. Elements over 2^22 may hold higher bits. -/
def AreRows (m : ℕ) (ring : Ring) (count : ℕ) (d : store.Data) (v : Vec) : Prop := match ring with
  | .L n => ∃ l, d = .L l ∧ l.val.length = count ∧ v = .two n.val (l.val.map (elL n.val))
  | .Bit => ∃ l, d = .Words l ∧ l.val.length = m * upto count 64 ∧ v = .k ((List.range count).map (lane m (upto count 64) l.val))
  | _ => IsVec m m ring count d v ∧ v.There
/-- The result and the sheet after a call that names its rows first, and adds them if it can. -/
def Added (p : Page) (title : Bytes) (y : Option Book) (r : core.result.Result Unit Abort) (s : Sheet) : Prop :=
  r = (if y.isSome then .Ok () else .Err .Order) ∧ IsSheet s { p.note title with book := y.getD p.book }
/-- The words have the form and the length of count rows of a ring. -/
def Sized (m : ℕ) (ring : Ring) (count : ℕ) : store.Data → Prop
  | .Words l => ring = .Bit ∧ l.val.length = m * upto count 64
  | .Residues l => (ring = .Residue ∨ ring = .Short) ∧ l.val.length = count
  | .K l => ring = .K ∧ l.val.length = count
  | .F l => ring = .F ∧ l.val.length = count
  | .P l => ring = .P26 ∧ l.val.length = count
  | .L l => ring = .L 22#usize ∧ l.val.length = count
  | .Wide l => ring = .Large ∧ l.val.length = count
  | .Large l => ring = .Large6 ∧ l.val.length = count
  | _ => False

/-! ## Rows of a run -/
/-- Places on bits and residues have forms. A place with an inner dot is not packed, and the right side of its dot has the lanes of that dot. -/
def Rowed (P : Plan) : Prop := ∀ s ∈ P.steps.val, (IsWholeRing s.ring ∨ s.form.isSome) ∧
  ∀ d ∈ s.dot, ∀ e ∈ s.inner, s.packed = none ∧ d.cols.val * d.inner.val * d.outer.val = e.rows.val * e.cols.val * e.outer.val
/-- The rows so far, the words or messages of the check by place, the dots that have inputs, and the words or reveals of the tally. -/
structure Making where
  book : Book
  rest : ℕ → Vec
  inner : List (Dot × ℕ)
  ends : List Vec
/-- Steps that may refuse, and keep what they have added. They give nothing where no claim is made. -/
abbrev Rowing := ExceptT Abort (StateT Making Option)
/-- The plan, the points x of the mirror, the prover, the digests, the messages, and the word of j for an ask of a round at a holder. -/
structure Scene where
  P : Plan
  x : Mem
  j : ℕ
  views : Slice (Array U8 64#usize)
  msg : ℕ → Bytes
  word : Option (ℕ → ℕ → Vec)
  check : Option ℕ
namespace Scene
variable (c : Scene)
/-- The places of the levels and of Open of the check, and the round of its commit. -/
def tests : List Test := c.check.elim [] fun n => (tallies c.P)[n]!.tests.val
def whole : List ℕ := c.tests.flatMap fun t => nats t.levels.val ++ t.lasts.val.map (·.place.val)
def commit : ℕ := c.check.elim 0 fun n => (tallies c.P)[n]!.commit.val
/-- The bytes a to b of the message of round r, if it has its length. -/
def bytesIn (r a b : ℕ) : Rowing Bytes :=
  if (c.msg r).length = sentFirm c.P r c.j then pure (((c.msg r).drop a).take (b - a)) else throw .Order
/-- The weight of j on a place of a vector in slot s. -/
def factor (l : Load) (s : ℕ) : Weights := if l.Packed then indicatorAt c.P.terms l.slots c.j s else weightsAt c.P.terms l.senders c.j s
/-- The weighted word of vector i of round r at a holder, or minus the message in a shadow. -/
def other (r i : ℕ) : Rowing Vec := do
  let l := (loads c.P r)[i]!; let m := deg c.P
  let lanes := ((l.places c.P).map fun a => (step c.P a.1).count.val).sum
  match c.word with
  | some w => pure (l.word.elim (.zero l.ring l.count) fun n => if IsWholeRing l.ring then weighedWord c.P.terms l.ring lanes l.senders c.j (w r n)
      else narrowed l.ring (if l.Plain then (w r n).scale (c.factor l 0) else w r n))
  | none =>
    let a := loadAt (loads c.P r) i c.j
    let b ← c.bytesIn r a (a + l.bytes)
    Vec.neg <$> (orElse .Malformed (if IsWholeRing l.ring then decode l.ring lanes b else takeBundle m l b) : Except Abort Vec)
/-- The plan with no dots, and the linear part of the term of j. -/
def flat : Plan := { c.P with steps := Build.vec (c.P.steps.val.map fun s => { s with dot := none, inner := none }) }
def linear (l : Load) : Vec := match l.carry with
  | .bare p => masked c.x.points (step c.flat p) .none
  | _ => termOf c.flat c.x.points l c.j
/-- One row in K for each element of E, with the products of the dots of its lanes. -/
def bitRows (l : Load) (lin : List K) (r : Rows K) : Rows K := (List.range l.count).foldl (init := r) fun r i => r.append
  ((l.places c.P).flatMap fun a => (step c.P a.1).dot.toList.flatMap fun d => (List.range (deg c.P)).flatMap fun b =>
    let n := b * l.count + i - a.2.2; let o := n % d.outer.val; let cell := n / d.outer.val
    let lane (v : View) (e t : ℕ) := (Batch.entryOf v ((node c.P v.wire.val).count.val / d.outer.val) e t).map fun u =>
      (c.x.points v.wire.val).ks.getD (u * d.outer.val + o) 0
    if a.2.2 ≤ b * l.count + i ∧ n < (step c.P a.1).count.val then (List.range d.inner.val).filterMap fun t =>
      (lane d.left (cell / d.cols.val) t).bind fun u => (lane d.right (cell % d.cols.val) t).map fun v =>
        ((c.factor l a.2.1).k * zeta (deg c.P) ^ b * u, v) else [], lin.getD i 0)
/-- The grid of a dot modulo p, with zeros on the right where inputs stand for that side. -/
def grid (d : Dot) (lin : List Fs) (ends reads : Option ℕ) : Prove.Grid :=
  let side (v : View) (n : ℕ) := Batch.laid (c.x.points v.wire.val).ss v n d.inner.val d.outer.val
  ⟨d.outer.val, d.rows.val, d.cols.val, d.inner.val, side d.left d.rows.val,
    if reads.isSome then .replicate (d.cols.val * d.inner.val * d.outer.val) 0 else side d.right d.cols.val, lin, ends, reads⟩
/-- The first input for the lanes of a dot, which are made at their first use. -/
def inputs (d : Dot) : Rowing ℕ := modifyGet fun w => (w.inner.find? (·.1 = d)).elim
  (let a := w.book.shorts; let n := d.rows.val * d.cols.val * d.outer.val
    (a, { w with book.grids := w.book.grids ++ [c.grid d (.replicate n 0) (some a) none], book.shorts := a + n, inner := w.inner ++ [(d, a)] }))
  fun y => (y.2, w)
/-- The dot of place p takes inputs if it reads no other dot, and shares its lanes or serves another dot. -/
def Shared (l : Load) (p : ℕ) (d : Dot) : Prop := (step c.P p).inner = none ∧ (1 < l.slots.2 ∨ ∃ s ∈ c.P.steps.val, s.inner = some d)
/-- The rows modulo p: grids for dots, one row for each other lane, and the inputs that join these rows. -/
def shortRows (l : Load) (lin : List Fs) : Rowing Unit := do
  let dots := (l.places c.P).filterMap fun a => (step c.P a.1).dot.map (a, ·)
  let later ← dots.mapM fun (a, d) => do
    let s := step c.P a.1; let f := (c.factor l a.2.1).s
    if c.Shared l a.1 d then return [(a.2.2, s.count.val, ← c.inputs d, f)] else
      let reads ← s.inner.mapM c.inputs
      modify fun w => { w with book.grids := w.book.grids ++ [c.grid d (((lin.drop a.2.2).take s.count.val).map (· * Ring.inverse f)) none reads] }
      return []
  let free := (List.range l.count).filter fun i => ∀ y ∈ dots, c.Shared l y.1.1 y.2 ∨ i < y.1.2.2 ∨ y.1.2.2 + (step c.P y.1.1).count.val ≤ i
  modify fun w => let first := w.book.p.lin.length
    { w with book.p := rowsOn w.book.p (free.map fun i => inP (lin.getD i 0))
             book.spent := w.book.spent ++ later.flatten.flatMap fun y => (List.range y.2.1).map fun i =>
               (first + (if y.1 + i ∈ free then free.idxOf (y.1 + i) else 0), y.2.2.1 + i, y.2.2.2) }
/-- The rows of a bundle modulo 2^17: linear parts, and stars with each right side once. -/
def star (l : Load) (lin : List (Lam 17)) : Prove.Star :=
  let m := deg c.P; let places := l.places c.P; let f (a : ℕ × ℕ × ℕ) := (c.factor l a.2.1).l 17; let pts (w : Wire) := (c.x.points w.val).ls 17
  let stars := places.filterMap fun a => ((step c.P a.1).form.bind (·.star)).map (a, ·)
  let rights := (stars.map (·.2.2)).eraseDups
  ⟨m, (List.range l.count).map fun i => lin.getD i 0 + (places.map fun a => ((step c.P a.1).form.bind (·.linear)).elim 0 fun w =>
      ∑ k ∈ Finset.range (step c.P a.1).count.val with (a.2.2 + k) % l.count = i, zetaL m 17 ^ ((a.2.2 + k) / l.count) * (f a * (pts w).getD k 0)).sum,
    stars.flatMap fun y => let len := (node c.P y.2.2.val).count.val
      (List.range ((node c.P y.2.1.val).count.val / len)).map fun n =>
        (y.1.2.2 + 256 * n, rights.idxOf y.2.2, (((pts y.2.1).drop (n * len)).take len).map (f y.1 * ·)),
    rights.map pts⟩
/-- The rows of vector i of round r. Whole values wait for the rows of the check. -/
def vector (r i : ℕ) : Rowing Unit := do
  let l := (loads c.P r)[i]!
  let v ← c.other r i
  let lin := v.add (c.linear l)
  match l.ring with
  | .Bit => modify fun w => { w with book.k := c.bitRows l lin.ks w.book.k }
  | .Residue => modify fun w => { w with book.f := rowsOn w.book.f (lin.qs.map inF) }
  | .Short => c.shortRows l lin.ss
  | .Z _ => modify fun w => { w with book.stars := w.book.stars ++ [c.star l (v.ls 17)] }
  | _ =>
    let p := ((l.places c.P).headD default).1
    if p ∈ c.whole then modify fun w => { w with rest := Function.update w.rest p v } else throw .Order
/-- In the round of the commit, the weighted words of the tally at a holder, or minus the reveal in a shadow. -/
def ends (r : ℕ) : Rowing Unit := if c.check.isSome ∧ r = c.commit then do
    let rings := c.tests.map (·.ring)
    let e ← match c.word with
      | some w => pure (rings.mapIdx fun i ring => weighedWord c.P.terms ring 1 (preparers c.P) c.j (w r ((worded c.P r).length + i)))
      | none => do
        let b ← c.bytesIn (r + 1) (loadAt (loads c.P (r + 1)) (loads c.P (r + 1)).length c.j) (c.msg (r + 1)).length
        List.map Vec.neg <$> (orElse .Malformed (entryOf rings b) : Except Abort (List Vec))
    modify fun w => { w with ends := e }
  else pure ()
/-- The rows of a test in one ring, up to a level whose coin is a node. -/
def toldIn {R T : Type} [CommRing R] (C : Field R T) (t : Test) (n : ℕ) (rest opened : List Vec) (y : Rows R) : Option (Bool × Rows R) := do
  let len := t.levels.val.length
  let Node (l : ℕ) := ∃ z ∈ C.draw (Slots.coins t c.views n (l + 1)) 1 0, SeedEngine.Meets C.nodes (z.1.getD 0 0)
  let stop := (List.range len).findIdx Node
  let σ ← (List.range (stop + 1)).mapM (Slots.after C c.P t c.x c.views n true)
  let levels (k : ℕ) := Prove.levels C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) k y
  if stop < len then pure (false, levels (stop + 1)) else pure (true, Prove.tally C c.P t c.x c.j (fun l => C.values rest[l]!)
    ((σ.getD len []).map (· c.x.points)) (fun i => (C.values opened[i]!).getD 0 0) c.word.isNone (levels len))
/-- The rows of the levels, of Open and of the tally in the ring of test number i. -/
def told (n : ℕ) (opened : List Vec) (i : ℕ) : Rowing Unit := do
  let t := c.tests[i]!; let w ← get
  let rest := (nats t.levels.val ++ t.lasts.val.map (·.place.val)).map w.rest ++ [w.ends[i]!]
  let o := opened.drop ((c.tests.take i).map (·.lasts.val.length)).sum
  if t.ring ∉ [program.Ring.K, .F, .P26, .L 17#usize] then throw .Order
  let y ← (match t.ring with
    | .K => (c.toldIn fieldK t n rest o w.book.k).map fun y => (y.1, { w.book with k := y.2 })
    | .F => (c.toldIn fieldF t n rest o w.book.f).map fun y => (y.1, { w.book with f := y.2 })
    | .P26 => (c.toldIn fieldP t n rest o w.book.p).map fun y => (y.1, { w.book with p := y.2 })
    | _ => (c.toldIn (fieldL (deg c.P) 17) t n rest o w.book.a).map fun y => (y.1, { w.book with a := y.2 }) : Option (Bool × Book))
  set { w with book := y.2 }
  if y.1 = false then throw .Test
/-- Vector i of round r has rows: j sends it, and one of its places stands under a line or belongs to the check. -/
def Taken (lines : List ℕ) (r i : ℕ) : Prop := let l := (loads c.P r)[i]!
  l.senders.testBit c.j ∧ ∃ a ∈ l.places c.P, a.1 ∈ c.whole ∨ ∃ n ∈ lines, let L := line c.P n
    if L.wire.isSome then L.wire = (step c.P a.1).out else L.public = (step c.P a.1).public
def taken (lines : List ℕ) (r : ℕ) : List ℕ := (List.range (loads c.P r).length).filter (c.Taken lines r)
/-- The wires that the rows up to round last read. -/
def wanted (lines : List ℕ) (last : ℕ) : List ℕ := lines.flatMap (readBy <| line c.P ·) ++
  (c.check.elim [] fun n => let w := (tallies c.P)[n]!.wires; List.range' w.1.val (w.2.val - w.1.val)) ++
  (List.range' 1 last).flatMap fun r => (c.taken lines r).flatMap fun i => ((loads c.P r)[i]!.places c.P).flatMap fun a => let s := step c.P a.1
    dotWires s ++ s.form.toList.flatMap reads ++ nats s.mask.toList ++ nats s.parts.val
/-- The words of round r that a holder draws. -/
def marks (lines : List ℕ) (r : ℕ) : List Bool := (List.range (asks c.P r).length).map fun n =>
  decide (((worded c.P r).length ≤ n ∧ r = c.commit) ∨ ∃ i ∈ c.taken lines r, (loads c.P r)[i]!.word = some n)
/-- All that the tests of the check read is there: the wires and replies of their lines, kept values, masks and blinds. -/
def Ready : Prop := ∀ t ∈ c.tests, Slots.RowsThere c.P t c.x ∧ (∀ l < t.levels.val.length, Slots.KeptThere c.P t c.x l ∧
    ∀ a ∈ (step c.P (nats t.levels.val)[l]!).mask, (c.x.points a.val).There) ∧
  (∀ a ∈ t.lasts.val, (c.x.points a.blind.val).There) ∧ ∀ a, some a ∈ t.rows.val → (c.x.points a.val).There
/-- All rows, round by round and then test by test. -/
def all (lines : List ℕ) (last : ℕ) (y : Log) : Rowing Unit := do
  (List.range' 1 last).forM fun r => do (c.taken lines r).forM (c.vector r); c.ends r
  c.check.toList.forM fun n => do
    let opened ← (orElse .Malformed (y.replies c.P n) : Except Abort (List Vec))
    (List.range c.tests.length).forM (c.told n opened)
end Scene

end Refine.SeedEngineFirm
