import NistP.Small.Check.A64Whole
import Isa.Text
import Isa.Word.Text
import NistP.SmallBase.Check.Blocks
open Isa Isa.Sym NistP.Small NistP.Small.A64
/-- Without the statements that flip every other bit. -/
def unveil (f : Fn) : Fn := Id.run do
  let mut place : Array Atom := (Array.range f.nIn).map .n
  let mut (next, out) := (f.nIn, #[])
  let odd (v : W) := [0x5555555555555555, 0x55555555, 0x5555555500000000].contains v
  for s in f.body do
    let move : Atom → Atom := fun | .n i => place[i]! | a => a
    match s with
    | .op .xor a (.c v) _ | .op .xor (.c v) a _ => if odd v then place := place.push (move a); continue
    | _ => pure ()
    out := out.push (match s with
      | .op o a b c => Stmt.op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app g l k => .app g (l.map move) k
      | .assert a => .assert (move a))
    place := place ++ (Array.range' next s.width).map .n
    next := next + s.width
  return ⟨f.nIn, out.toList, f.outs.map fun | .n i => place[i]! | a => a⟩

/-- The function up to the words that are flipped twice, and from there on. -/
def halve (f : Fn) : Fn × Fn := Id.run do
  let mut (at', once, twice) := (f.nIn, ([] : List (Nat × Atom)), ([] : List (Nat × Atom)))
  for s in f.body do
    if let .op .xor a (.c 0x5555555555555555) _ := s then
      once := (at', a) :: once
      if let .n j := a then if let some w := once.lookup j then if !f.outs.contains (.n at') then twice := twice ++ [(at', w)]
    at' := at' + s.width
  let k := twice.length
  let move : Atom → Atom := fun | .n i => if let some j := (twice.map (·.1)).idxOf? i then .n j else .n (i + k) | a => a
  let body := f.body.map fun
    | .op o a b c => Stmt.op o (move a) (move b) (move c)
    | .cat l => .cat (l.map fun x => { x with src := move x.src })
    | s => s
  return ({ f with outs := twice.map (·.2) }, ⟨f.nIn + k, body, f.outs.map fun | .c v => .c v | a => move a⟩)

/-- The statements that make outs from the words ins; bits that a word of ins is put together from are read from it. -/
def slice (f : Fn) (ins outs : List Atom) : Except String Fn := do
  let defs := (f.body.foldl (fun (a : Std.HashMap Nat Stmt × Nat) s => (a.1.insert a.2 s, a.2 + s.width)) ({}, f.nIn)).1
  let inside := ins.flatMap fun a => match a with
    | .n i => match defs[i]? with
      | some (.cat l) => (l.foldl (fun (r : List (Slice × Atom × Nat) × Nat) x => ((x, a, r.2) :: r.1, r.2 + x.len)) ([], 0)).1
      | _ => []
    | _ => []
  let far := 10 ^ 7      -- the upper halves of ins
  let defs := ins.foldl (fun d a => match a with | .n i => d.insert (far + i) (.cat [⟨a, 32, 32⟩]) | _ => d) defs
  let half (a : Atom) : Atom := match inside.find? fun y => y.1.src == a && a matches .n _ && y.1.lo == 0 && y.1.len == 32 with
    | some (_, .n i, at') => .n (if at' = 0 then i else far + i)
    | _ => a
  let width (l : List Slice) := (l.map (·.len)).sum
  let plain := Std.HashMap.ofList (defs.toList.filterMap fun | (i, .cat l) => some (toString (repr l), i) | _ => none)
  let read : Stmt → Stmt
    | .cat l =>
      let m : List Slice := (l.map fun (x : Slice) => match inside.find? fun y => y.1.src == x.src && y.1.src matches .n _ && y.1.lo ≤ x.lo && x.lo + x.len ≤ y.1.lo + y.1.len with
        | some y => (⟨y.2.1, y.2.2 + x.lo - y.1.lo, x.len⟩ : Slice)
        | none => x).foldr (fun (x : Slice) (r : List Slice) => match r with | y :: t => if x.src == y.src && x.src matches .n _ && x.lo + x.len == y.lo then { x with len := x.len + y.len } :: t else x :: r | [] => [x]) []
      let top (x : Slice) := ins.contains x.src && match x.src with | .n i => (match defs[i]? with | some (.cat k) => width k == x.lo + x.len | _ => false) | _ => false
      match m.reverse with      -- above a word of ins that ends in zeros: these zeros, or a constant that is added
      | ⟨.c v, 0, n⟩ :: x :: r => if !top x then .cat m else
        .op .xor (if r.isEmpty && x.lo == 0 then x.src else .n (plain.getD (toString (repr l.dropLast)) 0)) (.c (v <<< (64 - n))) (.c 0)
      | x :: r => if top x then .cat ({ x with len := x.len + 64 - width m } :: r).reverse else .cat m
      | [] => .cat m
    | .op (.sext 32) a b c => .op (.sext 32) (half a) b c
    | .op .mul32s a b c => .op .mul32s (half a) (half b) c
    | s => s
  let mut (need, todo) : Std.HashSet Nat × List Atom := ({}, outs)
  while !todo.isEmpty do
    let a := todo.head!
    todo := todo.tail
    if let .n i := a then unless ins.contains a || need.contains i do
      let some s := defs[i]? | throw s!"input {i} is needed"
      if (← pure (inside.any (·.1.src == a))) then throw s!"a limb is read apart from its word: {i}, by {(defs.toList.filter fun e => need.contains e.1 && (read e.2).atoms.contains a).map (repr ·.2)}"
      (need, todo) := (need.insert i, (read s).atoms ++ todo)
  let order := need.toArray.qsort fun a b => (a + far) % (2 * far) < (b + far) % (2 * far)
  let place := Std.HashMap.ofList order.toList.zipIdx
  let move : Atom → Atom := fun a => match a with | .n i => .n (if ins.contains a then ins.idxOf a else ins.length + place.getD i 0) | a => a
  return ⟨ins.length, order.toList.map fun i => match read (defs.getD i default) with
    | .op o a b c => .op o (move a) (move b) (move c)
    | .cat l => .cat (l.map fun x => { x with src := move x.src })
    | s => s, outs.map move⟩

/-- The products of TWICE.  Those that are not results are gotten among the words that are stored, by their values on a sample. -/
def products (p : Isa.Core.Program) (F : Field) (j : Job) : Except String (List Fn) := do
  let (L, g) := (F.limbs, j.cfg p)
  let some S0 := j.init p | throw "start"
  let mut (S, G) := (S0, Guard.init j S0)
  let mut log : Array (Nat × SV) := #[]
  for _ in [0:j.steps] do
    let some x := stepG g S G | throw "step"
    for k in [scratchAt:fieldAt] do
      if let some v := x.1.mem.getCell (p.data.length + 1) k then if S.mem.getCell (p.data.length + 1) k != some v then log := log.push (k, v)
    (S, G) := x
  let all := { S with mem := log.zipIdx.foldl (fun (m : SMem) (e : (Nat × SV) × Nat) => m.setCell 99 e.2 e.1.2) S.mem }
  let some (_, f) := Job.finish { j with outs := j.outs.take (4 * L) ++ (List.range log.size).map (Place.cell 99) } all fun _ _ => false | throw "finish"
  let (bits, sve) := (if L = 8 then 48 else 58, F.name.endsWith "s")
  let x := (List.range (4 * L)).map fun i => BitVec.ofNat 64 (if sve || i / 9 = 1 then 7 ^ (40 + i) % 2 ^ (bits - 2) else 7 ^ (40 + i) % 2 ^ 26 + 5 ^ (40 + i) % 2 ^ 26 * 2 ^ 32)
  let y := (f.eval ⟨fun _ _ => [], fun _ _ => True⟩ x).toArray
  let q : Int := if L = 8 then 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1 else 2 ^ 521 - 1
  let value (l : List W) : Int := (if sve then l.zipIdx.map fun (e : W × Nat) => (2 : Int) ^ (bits * e.2) * e.1.toInt else
    [0, 1, 6, 2, 3, 7, 4, 5, 8].zipIdx.map fun (e : Nat × Nat) => (2 : Int) ^ (29 * e.2) * ((l[e.1]!.setWidth 32).toInt + 2 ^ 261 * ((l[e.1]! >>> 32).setWidth 32).toInt)).sum % q
  let v (e : Nat) := value ((x.drop (L * e)).take L)
  let limbs (r : Int) : Option (List Atom) := [0, 1, -1, 2, -2, 3].findSome? fun (j : Int) => do      -- wherever they lie
    let (l, rest) ← (List.range L).foldlM (fun (s : List Atom × Int) k => do
      let i ← (List.range' (4 * L) log.size).find? fun i => if k + 1 < L then (s.2 - y[i]!.toInt) % 2 ^ bits == 0 else s.2 == y[i]!.toInt
      pure (s.1 ++ [f.outs[i]!], (s.2 - y[i]!.toInt) / 2 ^ bits)) ([], r % q + j * q)
    if rest == 0 then some l else none
  let find (r : Int) : Except String (List Atom) := need "product" <| if sve then limbs r else ((List.range' scratchAt 200).flatMap fun a => [1, 2].flatMap fun s => (List.range 4).map (a, s, ·)).findSome? fun (a, s, n) => do
    let at' ← (List.range L).mapM fun k => ((List.range log.size).filter (fun i => (log.getD i (0, .poison)).1 == a + s * k))[n]?
    if value (at'.map (y[4 * L + ·]!)) == r % q then some (at'.map (f.outs[4 * L + ·]!)) else none
  let seen := if sve then let (w, e) := (v 3 - v 0, v 3 - v 0 - v 2); [w * w, e * e, e * v 0, v 2 * v 2] else let e := v 3 - v 2; [e * e, v 2 * v 2, e * v 0, e * v 0 - v 3 * v 3]
  let elements := (List.range 4).map (fun e => (List.range' (L * e) L).map Atom.n) ++ (← seen.mapM find) ++ (List.range 4).map fun e => (f.outs.drop (L * e)).take L
  F.parts.zipIdx.mapM fun (s : List Nat × Nat) => (slice f (s.1.flatMap (elements[·]!)) elements[4 + s.2]!).mapError (s!"part {s.2}: " ++ ·)

/-- The links of a piece of neon521.  Elements that are not results are gotten among the words that are stored, by their values on a sample. -/
def links (p : Isa.Core.Program) (x : Piece) (j : Job) : Except String (List Fn) := do
  let g := j.cfg p
  let some S0 := j.init p | throw "start"
  let mut (S, G) := (S0, Guard.init j S0)
  let mut log : Array ((Nat × Nat) × SV) := #[]
  let cells := (List.range' scratchAt 130).map (p.data.length + 1, ·) ++ (List.range 130).map (p.data.length + 2, ·)
  for _ in [0:j.steps] do
    let some y := stepG g S G | throw "step"
    for c in cells do
      if let some v := y.1.mem.getCell c.1 c.2 then if S.mem.getCell c.1 c.2 != some v then log := log.push (c, v)
    (S, G) := y
  log := log.filter fun e => !(e.2 matches .p .. | .code _ | .cp .. | .poison)
  if x.links.length = 1 then log := #[]
  let n := ((x.outs.map fun k => size521 (x.classes.getD k 0))).sum
  let all := { S with mem := log.zipIdx.foldl (fun (m : SMem) e => m.setCell 99 e.2 e.1.2) S.mem }
  let some (_, f) := if log.isEmpty then check p j else Job.finish { j with outs := j.outs.take n ++ (List.range log.size).map (Place.cell 99) } all fun _ _ => false | throw "finish"
  let at' := behind 0 (x.ins.map size521)
  let s := (List.range f.nIn).map fun i => BitVec.ofNat 64 (7 ^ (40 + i) % 2 ^ 26 + 5 ^ (40 + i) % 2 ^ 26 * 2 ^ 32)
  let y := (f.eval ⟨fun _ _ => [], fun _ _ => True⟩ s).toArray
  let q : Int := 2 ^ 521 - 1
  let value (l : List W) : Int := (if l.length = 18 then l.zipIdx.map fun (e : W × Nat) => (2 : Int) ^ (29 * (e.2 / 2 + e.2 % 2 * 9)) * e.1.toInt else
    [0, 1, 6, 2, 3, 7, 4, 5, 8].zipIdx.map fun (e : Nat × Nat) => (2 : Int) ^ (29 * e.2) * ((l[e.1]!.setWidth 32).toInt + 2 ^ 261 * ((l[e.1]! >>> 32).setWidth 32).toInt)).sum % q
  let rec worth (v : List Int) : Expr → Int
    | .var i => v[i]! | .num k => k | .add a b => worth v a + worth v b | .sub a b => worth v a - worth v b | .mul a b => worth v a * worth v b | _ => 0
  let writes := log.zipIdx.foldl (fun (m : Std.HashMap (Nat × Nat) (Array Nat)) e => m.insert e.1.1 ((m.getD e.1.1 #[]).push e.2)) {}
  let results := x.outs.zip (behind 0 (x.outs.map fun k => size521 (x.classes.getD k 0)))
  let mut (values, elements, out) := (at'.map fun l => value (l.map (s[·]!)), at'.map (·.map Atom.n), [])
  for l in x.links do
    let r := worth (l.1.map (values[·]!)) l.2.1 % q
    let seen := ((results.lookup values.length).map (·.map (f.outs[·]!))).orElse fun _ => (cells.flatMap fun c => (List.range 4).map (c, ·)).findSome? fun (c, k) => do
      let w ← (List.range 9).mapM fun i => (writes.getD (c.1, c.2 + i) #[])[k]?
      if value (w.map (y[n + ·]!)) == r then some (w.map (f.outs[n + ·]!)) else none
    let e ← need s!"element {values.length} of {x.name}" seen
    out := out ++ [← (slice f (l.1.flatMap (elements[·]!)) e).mapError (s!"{x.name} {values.length}: " ++ ·)]
    (values, elements) := (values ++ [r], elements ++ [e])
  return out
def scansOf (F : Field) : Scans := ⟨F.limbs, fun k i j => (i / 4 * F.limbs + j) * 4 + i % 4 + 0 * k, 0, 0, []⟩

/-- smallx64 FILE.S FIELD DUMP NUMBERS.fn FIELD.fn I..: runs the programs I, lists the units gotten and writes the base functions.  Not trusted. -/
def main (args : List String) : IO UInt32 := do
  let file :: name :: dump :: out :: outField :: is := args | return 2
  let p := (← Isa.Core.readFiles [file] (a64 := true)).prog
  let D := Dump.parse (← IO.FS.readFile dump)
  let D ← match ← IO.getEnv "METHOD" with | some f => pure (D.under (.parse (← IO.FS.readFile f))) | none => pure D
  let F := field name 0 0
  let early (l : List Nat) := (l.zip (0 :: l)).takeWhile (fun w => w.2 % 256 == 18 || ![7, 21, 22].contains (w.1 % 256)) |>.map (·.1)
  let D := if (← IO.getEnv "EARLY").isSome then { D with programs := D.programs.map fun l => early l ++ [0] } else D      -- up to the first INVERT, TWICE or STEP
  let mut known := #[]
  for (i, cpu) in is.flatMap fun i => [(i, 0), (i, 264)] do
    let t ← IO.monoMsNow
    match find p F 0 (Dump.run { D with constants := D.constants.set 129 cpu } i.toNat!) known with
    | .error e => IO.println s!"{i}: {e.take 1500}"
    | .ok (n, k) => known := k; IO.println s!"{i}: {n} steps, {k.size} units, {(← IO.monoMsNow) - t} ms"
  if let .ok (_, k) := find p F 0 { D.run 9 with prog := [1 + 160 * 2 ^ 32, 0] } known then known := k      -- CHECK against p
  for w in (D.programs.flatten.filter (· % 256 == 7)).eraseDups do      -- INVERT with all passes
    match find p F 0 { D.run 9 with prog := [w - w / 4096 % 2 * 4096, 0] } known with
    | .ok (_, k) => known := k
    | .error e => IO.println (e.take 1500)
  if let some dir ← IO.getEnv "TURNS" then      -- for turns.py
    for (j, _, _, u) in known do
      let some (n, _) := straight.find? fun s => p.labels.lookup ("Lm_" ++ s.1) == some j.entry | continue
      let some (c, f) := check p j | continue
      let some h := NistP.Word.flatten .nil 0 f | continue
      let at' : Place → String
        | .reg l => s!"reg {l}"
        | .cell b k => match c.pre.find? fun | (.reg _, .ptr a _) => a == b | _ => false with
          | some (.reg r, .ptr _ o) => s!"mem {r} {(8 * k : Int) - o.toInt}" | _ => "cell"
      IO.FS.writeFile s!"{dir}/{n}{moved n c.pre}@{name}" (String.join (c.pre.filterMap fun | (l, .inp k) => some s!"in {k} {at' l}\n" | _ => none) ++
        String.join (c.post.filterMap fun | (l, .inp k) => if at' l == "cell" || c.pre.contains (l, .inp k) then none else some s!"copy {k} {at' l}\n" | _ => none) ++
        String.join (j.outs.zipIdx.map fun e => s!"out {e.2} {at' e.1}\n") ++ Isa.Word.fnText u.f n h)
    return 0
  for (j, _, jd, _) in known do
    if let .look l := jd then IO.println s!"look-up of {l.length} in {(l.headD default).size}: {(check p j).any fun r => l.all (Seek.eightOk F.limbs r.2)} {if (← IO.getEnv "PRE").isSome then (toString (repr (j.pre.filter fun e => !(e.2 matches .inp _), j.aligns, j.regions.map fun r => (r.base, r.lo, r.hi)))).replace "\n" "" |>.replace "Isa." "" |>.replace "  " "" else ""}"
  if name == "384w" then match find p F 0 { D.run 9 with prog := [21 + 2 ^ 8 + (fieldAt + 600) * 2 ^ 16, 22 + 2 ^ 8 + (fieldAt + 600) * 2 ^ 16 + (fieldAt + 60) * (2 ^ 32 + 2 ^ 48), 0] } known with      -- TWICE and STEP
    | .ok (_, k) => known := k
    | .error e => IO.println (e.take 600)
  if (← IO.getEnv "JUDGE").isSome then      -- with the base functions in the two files: units and whole calls are judged, with a copy of the order of classes
    let table (f : String) : IO (List (Option Fn)) := do pure ((← IO.ofExcept (Isa.Word.parseTable (← IO.FS.readFile f))).toList.map (·.2))
    let F := field name (D.constant 0) (D.constant 4)
    let span (c : Nat) : Int × Int := if (c == 8 || c == 0) && F.limbs == 8 then (-1, 17) else let k := if c == 4 then 2 else if c == 3 then c else if c == 5 then 0 else 1; (-20 * k, 20 * k)      -- Words/Format
    let U : Setup := ⟨F, F.table (← table out) (← table outField) (← try table s!"l{name}.fn" catch _ => pure []), if name == "384w" then lanes384w else if name == "521" then lanes521 else if name == "384" then lanes384 else fieldLanes F.limbs, scansOf F, if name == "521" then fun c d => c == d || ![4, 9, 10].contains c && ![5, 9, 10].contains d else if name == "384w" then fun c d => (c == 9) == (d == 9) else fun c d => (span d).1 ≤ (span c).1 && (span c).2 ≤ (span d).2⟩
    let mut d0 := Done.start U.table
    for (j, us, jd, _) in known do
      let test := U.test
      if let some e := d0.unit test p (j, us, jd) then d0 := e else
        IO.println s!"unit at {(where_ p j.entry).take 50} fails, runs: {(check p { j with uses := d0.uses.filter (us.contains ·.f) }).isSome} {us} of {d0.fns.size} {U.table.length} {bases.length}"; d0 := (d0.unit test p (j, us, .nothing)).getD d0
    let all := d0
    if (← IO.getEnv "EXITS").isSome then IO.println s!"exits: {(U.contracts p D (publicInverts p U.F D.programs)).map (U.early p D)}"
    for (i, d) in is.map fun i => (i.toNat!, if (D.run i.toNat!).secret then all else all.plain) do
      let g := call p F (D.run i)
      let .ok (n, _) := find p F 0 (D.run i) known | continue
      let some (_, f) := check p (g.job (aapcs 0) p.data.length n d.uses.reverse) | IO.println s!"{i}: refused"; continue
      let f := (NistP.Word.flatten (inner d (pieces p U d)) 1 f).getD f
      IO.println s!"{i}: judged {D.judged i U.le d.means f true}, accepts {D.accepts i U.le d.means f true}, tape {D.tapeOk i}"
      let r := D.run i
      let B := atomsOf fun look back => net look back U.le d.means (rawBase + ·) r.given f r.want
      if let (some (.ret n' v'), .ret n v) := (net B.look B.back U.le d.means (rawBase + ·) r.given f r.want, Expect.program B.sig (D.consts true) i) then
        let short (x : Std.Format) := ((x.pretty.replace "\n" "").replace "NistP.SmallBase.Trace.DT." "").replace "  " "" |>.take 260
        IO.println s!"  more {((n'.reverse.filter fun x => !noNeed x.1 && !n.contains (x.1, x.2.map some)).take 2).map fun x => (x.1, short (repr x.2))} results {(((v.zip v').zipIdx.filter fun x => x.1.1 != some x.1.2).take 4).map (·.2)}"
      let A := atomsOf fun look back => net look back U.le d.means (rawBase + ·) r.given f (r.want.take 1)
      let some s := (NistP.SmallBase.Trace.each (Given.fact A.look A.back) r.given).bind (Net.through A.look A.back U.le d.means (rawBase + ·) · [] f) | do
        let ok (n : Nat) := ((NistP.SmallBase.Trace.each (Given.fact A.look A.back) r.given).bind (Net.through A.look A.back U.le d.means (rawBase + ·) · [] { f with body := f.body.take n, outs := [] })).isSome
        let n := (List.range 20).foldl (fun a k => if ok (a + 2 ^ (19 - k)) && a + 2 ^ (19 - k) ≤ f.body.length then a + 2 ^ (19 - k) else a) 0
        IO.println s!"  stops at {n} of {f.body.length}: {((repr (f.body[n]?)).pretty.replace "\n" "").take 300}"; continue
      let mut (k, seen) := (f.nIn, 0)
      for a in f.body do
        if let .app g args _ := a then
          if let some L := (d.means g).head? then if seen < 2 ∧ L.name == "" ∧ (s.near [.n k]).isEmpty then
            seen := seen + 1; IO.println s!"  call {g} at {k}: {repr (L.ins.map fun | Arg.elem c pos => (c, (s.near (pos.map (args.getD · (.c 0)))).map fun | Fact.elem c .. => c | _ => 999) | _ => (0, []))} {repr (L.ins.filterMap fun | Arg.elem _ pos => if (s.near (pos.map (args.getD · (.c 0)))).isEmpty then some (pos.map (args.getD · (.c 0))) else none | _ => none)}"
        k := k + a.width
    return 0
  -- parts that occur inside other units only
  let label (n : String) := (p.labels.lookup ("Lm_" ++ n)).getD 0
  let mut extra : List (Nat × Fn) := []
  for (j, _, jd, _) in known do
    if let .sign d lo a .. := jd then
      if let some (_, f) := check p j then
        if let some h := (fix f d 1 1 lo).bind (cutOut · 0 ⟨0, a, a.length⟩) then extra := (baseOf "neg", h) :: extra
  for (j, _, jd, _) in known do
   for (a, b, name, k) in [("WMUL", "WMUL_reduce", "front", 18), ("GET" ++ name, s!"GET{name.take 3}_reduce", "join", F.limbs)] do
    if j.entry == label a && jd matches .wrap .. then
      for n in [0:j.steps] do
        if let some (c, _) := (if j.steps < n + 40 then check p { j with steps := n, outs := [] } else none) then
          if c.exit == .code (label b) then
            if let some (_, f) := check p { j with steps := n, outs := (xs 5 9).map .reg } then
              if let some h := cutOut f 0 ⟨0, List.range k, 9⟩ then extra := (baseOf name, h) :: extra
  for (j, _, jd, _) in known do
    if let .most [y] := jd then if y.base == baseOf "twice" then extra := (List.range' (baseOf "part0") 8).zip ((products p F j).toOption.getD []) ++ extra
  for (j, _, jd, _) in known do
    if let .chain (y :: _) _ _ := jd then if let some z := pieces521.find? (baseOf "chain0" + firstLink ·.name == y.base) then if (extra.lookup y.base).isNone then
      match links p z j with
      | .ok l => extra := (List.range' y.base l.length).zip l ++ extra
      | .error e => IO.println e
  if let some out ← IO.getEnv "LINKS" then if name == "521" then
    let rec text : Expr → String
      | .var i => s!"v{i}" | .num k => s!"{k}" | .add a b => s!"({text a} + {text b})" | .sub a b => s!"({text a} - {text b})" | .mul a b => s!"({text a} * {text b})" | _ => ""
    IO.FS.writeFile out (String.join (links521.map fun l => s!"{l.1}; {l.2.2}; {text l.2.1}\n"))
  let x := Isa.A64.xLoc
  let short := [x 13, x 14, x 26, x 17]
  for (a, b, name, ins, outs) in [("INVERT_group", "INVERT_steps", "open", [x 13, x 14], [x 10, x 12, x 16]), ("INVERT_steps", "INVERT_step1", "first", [x 13, x 14, x 26, x 16], short),
      ("INVERT_above", "INVERT_next", "next", [x 10, x 12, Isa.Core.Loc.v 9 0], [x 22, x 21]), ("INVERT_close", "INVERT_count", "close", [x 13, x 14, x 10, x 12, x 22, x 21], xs 5 4 ++ [x 13, x 14])] ++
      (List.range 6).map fun k => (s!"INVERT_step{k + 6}", s!"INVERT_step{k + 7}", s!"step{k}", short, short) do
    match infer p { entry := label a, stop := .at (label b), ins := regs ins, outs := some (regs outs) } with
    | .ok y => if let some h := cutOut y.fn 0 ⟨0, List.range ins.length, outs.length⟩ then extra := (baseOf name, h) :: extra
    | .error e => IO.println s!"{name}: {e}"
  for (j, _, jd, _) in known do
    let .wrap _ [y] := jd | continue
    for m in ["P", "N"] do
      for (a, b, ins, sums) in [("pass", "update", List.range' 36 4 ++ List.range 36, [2, 3]), ("end", "last", List.range 37, [3])] do      -- with the limbs that are dropped, and the multiples of m
        if y.base == baseOf (a ++ m) then
          let some (_, f) := check p { j with outs := j.outs.take 36 } | continue
          let j := { j with outs := (sums.flatMap fun r => [Isa.Core.Loc.v r 0, Isa.Core.Loc.v r 1]).map Place.reg ++ [Place.reg (Isa.Core.Loc.v 28 0)] }
          let some (_, g) := check p { j with steps := NistP.SmallBase.Asm.stepsTo p j (.code (label "INVERT_low")) 10000 } | continue
          let shift : Atom → Atom := fun | .n i => .n (if i < f.nIn then i else i + (g.body.map (·.width)).sum) | a => a
          let n := f.nIn + ((g.body ++ f.body).map (·.width)).sum
          let body := g.body ++ f.body.map (fun | .op o a b c => Stmt.op o (shift a) (shift b) (shift c) | .cat l => .cat (l.map fun x => { x with src := shift x.src }) | s => s) ++
            sums.zipIdx.map fun e => .cat [⟨g.outs[2 * e.2]!, 0, 30⟩, ⟨.c 0, 0, 2⟩, ⟨g.outs[2 * e.2 + 1]!, 0, 30⟩]
          if let some h := cutOut ⟨f.nIn, body, f.outs.map shift ++ Inv.nodes n sums.length ++ [g.outs.getLast!]⟩ 0 ⟨0, ins, 37 + sums.length⟩ then extra := (baseOf (b ++ m), h) :: extra
      if y.base == baseOf ("invert" ++ m) then
        let j := { j with outs := (lanes 8 36).map .reg }
        if let some (_, f) := check p { j with steps := NistP.SmallBase.Asm.stepsTo p j (.code (label "INVERT_group")) 10000 } then
          if let some h := cutOut f 0 ⟨0, List.range 9, 36⟩ then
            let (a, b) := halve h
            extra := (baseOf ("start" ++ m), h) :: (baseOf "sixty", (cutOut a 0 ⟨0, List.range 9, 9⟩).getD a) :: (baseOf ("split" ++ m), (cutOut b 0 ⟨0, List.range 9, 36⟩).getD b) :: extra
  for (names, out) in [(cut, out), (cutField, outField)] do
   let mut text := ""
   for (b, k) in names.zipIdx do
    let i := baseOf b
    let mut seen := extra.lookup i
    for (j, us, jd, _) in known do
      let parts := match jd with | .wrap _ l | .most l => l | _ => []
      let mut at' := 0
      for y in parts do
        if seen.isNone && y.base == i && y.args.Nodup then
          if let some (_, f) := check p { j with uses := (known.toList.map (·.2.2.2)).filter (us.contains ·.f) } then seen := cutOut f at' y
        at' := at' + y.width
    let h := seen.getD ⟨0, [], []⟩
    let h := if ["start", "split"].any (b.startsWith ·) then (cutOut (unveil h) 0 ⟨0, List.range h.nIn, h.outs.length⟩).getD h else h
    text := text ++ Isa.Word.fnText k b h
    IO.println s!"{b}: {h.nIn} -> {h.outs.length}, {h.body.length} nodes"
   IO.FS.writeFile out text
   if names == cut && (← IO.getEnv "TRY").isSome then      -- the units on numbers against their parts
     let .ok t := Isa.Word.parseTable text | return 1
     let fns := t.toList.map (·.2.getD default) ++ ties F.passes
     let test (j : Judge) := j.test (fun i => (fns.getD i default).outs.length) (fun _ => []) ⟨0, fun _ _ _ => 0, 0, 0, []⟩
     let mut d := Done.start (fns ++ .replicate (bases.length - fns.length) default)
     for (j, us, jd, _) in known do
       match d.unit test p (j, us, jd) with
       | some e => d := e
       | none => IO.println s!"fails: {(where_ p j.entry).take 40}"; d := (d.unit test p (j, us, .nothing)).getD d
  return 0
