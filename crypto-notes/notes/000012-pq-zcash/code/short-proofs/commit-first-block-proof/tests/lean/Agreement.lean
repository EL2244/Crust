import CommitFirst.OneTreeChecker
import CommitFirst.RealCompressionOracle
import CommitFirst.CarryUniquenessTest
import CommitFirst.CounterCensusTest
import CommitFirst.RelationTest
import CommitFirst.CarryHalfCheck
import CommitFirst.GlueHalfCheck
/-! Runs the executable definitions of the Lean development on files that the C++ programs write.

    agreement verify SHAPE CIRCUIT LAYOUT        reads lines "w FILE" (a wire) or "r FILE" (a record) and prints each verdict, 0 for accept
    agreement layout SHAPE CIRCUIT LAYOUT HINTS  runs the layout checker fitF, part by part
    agreement four-layer SHAPE CIRCUIT LAYOUT HINTS  runs admitS, on the digest in LAYOUT.digest
    agreement relation SHAPE LAYOUT CELLS WITNESS  runs relT, the test of the relation RelF, on the prover's table and on altered copies
    agreement back SHAPE CIRCUIT LAYOUT HINTS [alter]  runs cgOk and backOk, the tests behind completeness, also on altered layouts
    agreement census CIRCUIT CERTIFICATE         runs the census of counters cenOk

LAYOUT and HINTS are the files that the C++ verifier writes under XDUMP and DEFS. Everything that this file
computes itself is untrusted advice for the checkers. -/
open CommitFirst TowerField RowChecker CompiledCircuits LayoutChecks

def numbers (s : String) : List Nat := ((s.replace ":" ",").splitOn ",").map (·.toNat!)
def fields (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

/-- The verifier of the theorems: chkW and chkR (chkW1 and chkR1 for one tree), under real BLAKE3. -/
def verify (shape : String) (circuit layout : ByteArray) : IO UInt32 := do
  let oneTree := (numbers shape)[15]! = 0
  let some s := if oneTree then ByteVerifier.Sh.read1 shape layout else ByteVerifier.Sh.read shape layout
    | IO.println "shape not understood"; return 2
  let cid := if oneTree then ByteVerifier.cid1 s realB circuit layout else ByteVerifier.cidOf s realB circuit layout
  IO.println s!"admitted {if oneTree then s.adm1 layout else s.adm layout}"
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    let [kind, path] := fields line.trimAscii.toString | break
    let b ← IO.FS.readBinFile path
    let run :=
      if kind = "w" then (if oneTree then ByteVerifier.chkW1 s cid layout b else ByteVerifier.chkW s cid layout b)
      else if oneTree then ByteVerifier.chkR1 s cid layout (ByteVerifier.parse1 s b)
      else ByteVerifier.chkR s cid layout (ByteVerifier.parse s b)
    IO.println s!"{run.run realB} {path}"
    (← IO.getStdout).flush
  return 0

/-- Each word of the circuit as a form in cells. A line of HINTS gives a word (block · 128 + place) and pairs (cell, coefficient);
a negative cell names a value without a cell. Such a value is an output of some call, or is read nowhere. -/
def readForms (text : String) : Std.HashMap Nat (List (Nat × K)) := Id.run do
  let lines := ((text.splitOn "\n").drop 1).filterMap fun line => (fields line).mapM String.toInt?
  let mut output : Std.HashMap Int Nat := {}
  for line in lines do
    let [u, c, 1] := line | continue
    let w := u.toNat
    if c < 0 ∧ 62 ≤ w % 128 ∧ w % 128 < 66 then output := output.insert c (OB (w / 128) (w % 128 - 62))
  let rec pairs (output : Std.HashMap Int Nat) : List Int → List (Nat × K)
    | c :: a :: l =>
      ((if 0 ≤ c then some c.toNat else output[c]?).map (·, .ofNat 64 a.toNat)).toList ++ pairs output l
    | _ => []
  let mut D : Std.HashMap Nat (List (Nat × K)) := {}
  for line in lines do
    let u :: rest := line | continue
    D := D.insert (256 * (u.toNat / 128) + u.toNat % 128 + 122) (pairs output rest)
  return D

/-- The two values of a cell v that a row a v² + b v + c = 0 allows, for the rows that the loader keeps: v (v + p) = 0 shifted by q. -/
def roots (o v : Nat) (p : Lc) : Option (K × K) :=
  let co := fun k => ((p.lookup k).map T.c0).getD 0
  let a := co (2147483648 * v + v); let inv := fun (x : K) => (invU ⟨x⟩).toBitVec
  let sum := kmul (co (2147483648 * o + v)) (inv a); let prod := kmul (co (2147483648 * o + o)) (inv a)
  -- x² + sum x + prod: with x = sum y, y² + y = prod / sum²; solve over GF(2) by elimination on the 64 basis vectors
  if a = 0 ∨ sum = 0 ∨ p.length > 3 then none else
  let t := kmul prod (inv (kmul sum sum))
  let basis := (List.range 64).foldl (fun (B : List (K × K)) i =>
    let y := BitVec.twoPow 64 i
    let r := B.foldl (fun (r : K × K) e => if r.1.getLsbD e.1.toNat.log2 then (r.1 ^^^ e.1, r.2 ^^^ e.2) else r) (kmul y y ^^^ y, y)
    if r.1 = 0 then B else (B ++ [r]).mergeSort fun x y => y.1.toNat.log2 ≤ x.1.toNat.log2) []
  let r := basis.foldl (fun (r : K × K) e => if r.1.getLsbD e.1.toNat.log2 then (r.1 ^^^ e.1, r.2 ^^^ e.2) else r) (t, 0)
  if r.1 = 0 then some (kmul sum r.2, kmul sum (r.2 ^^^ 1)) else none

/-- Advice for fitF. For a call whose control word varies, vs lists the two-valued cells behind it, and Q the rows that tie them
to one another and to the word cur. -/
def advice (Cn : Nat) (B : DB) (layout circuit : ByteArray) (D : Std.HashMap Nat (List (Nat × K))) : Hint :=
  let o := 1024 * Cn; let M := 2147483648
  let form := fun x => D.getD x []
  let place : Std.HashMap Nat Nat := B.BT.zipIdx.foldl (fun m (q, i) => m.insert q[3]! i) {}
  let isB := place.contains
  let named : Std.HashSet Nat := (rowsG (glueC circuit)).foldl (fun m r => (cols r).foldl (·.insert ·) m) {}
  let table := tabB layout B Cn isB
  let R := fun i => (table.getD i ⟨[], []⟩).c
  -- rows with a product, by the variables that they read linearly, and by the cells that they square
  let quadratic := (List.range table.size).filter fun i => (R i).any (·.1 / M ≠ o)
  let linear : Std.HashMap Nat (List Nat) := quadratic.foldl (fun m i =>
    (R i).foldl (fun m e => if e.1 / M = o then m.insert (e.1 % M) (i :: m.getD (e.1 % M) []) else m) m) {}
  let vars := fun (p : Lc) => (p.flatMap fun e => [e.1 / M, e.1 % M]).eraseDups.filter (· ≠ o)
  let defines := fun v => (linear.getD v []).find? fun i =>
    (vars (R i)).all isB && (R i).all fun e => e.1 / M = o || (e.1 / M ≠ v && e.1 % M ≠ v)
  let close := fun (start : List Nat) => (8).repeat (fun (s : List Nat × List Nat) =>
    let rows := (s.2 ++ s.1.filterMap defines).eraseDups
    ((s.1 ++ rows.flatMap fun i => vars (R i)).eraseDups, rows)) (start, [])
  let selectors := fun I => ((form (256 * I + 167)).filter fun e => e.1 ≠ o && (!isB e.1 || e.2.toNat / 2 ^ 57 ≠ 0)).map (·.1)
  { D := form
    H := fun I => { (default : HB) with
      m := if form (256 * I + 167) = [] then 0 else 2
      ad := [190, 191, 192].any fun j => named.contains (256 * I + j) }
    pi := id
    f := (place.getD · 0)
    vs := fun I => (close (selectors I)).1.map fun v => if isB v then (v, 0, 1) else
      let r := ((linear.getD v []).findSome? fun i => if vars (R i) = [v] then roots o v (R i) else none).getD (0, 0); (v, r)
    Q := fun _ I => if selectors I = [] then [] else
      ((close (selectors I)).2 ++ (List.range 4).flatMap fun t => (form (256 * I + 180 + t)).flatMap fun e => linear.getD e.1 []).eraseDups }

def layoutCheck (shape : String) (circuit b : ByteArray) (hints : String) : IO UInt32 := do
  let s := numbers shape; let Cn := cnOf s; let h := advice Cn (parseF b) b circuit (readForms hints); let d := (parseF b).d
  let parts := [("id", decide (wd circuit 0 = s[7]!)), ("framed", framed circuit), ("exF", exF b Cn h.D circuit s[30]! h.f),
    ("leF", leF b Cn h.D h.H circuit s[7]! 0 h.pi h.f h.vs h.Q), ("gateF", gateF b d), ("gwF", gwF b d), ("wfF", wfF (parseF b) Cn 4)]
  IO.println s!"fitF {parts.all (·.2)}, failing {(parts.filter (!·.2)).map (·.1)}; carOk {carOk b d}"
  return if parts.all (·.2) then 0 else 1

/-- The checker of seal_full. Its shapes have the ten numbers of a second table, which are 0 here, and the number of public words. -/
def fourLayer (shape : String) (circuit b : ByteArray) (hints : String) (digest : ByteArray) : IO UInt32 := do
  let t := numbers shape; let s := t.take 15 ++ List.replicate 10 0 ++ 4 :: t.drop 15
  let Cn := cnOf s; let B := parseB b; let h := advice Cn B b circuit (readForms hints)
  let cid : List K := (List.range 4).map fun i => .ofNat 64 (wd digest i)
  let ok := admitS cid s b circuit 65 3 h
  let parts := fun (_ : Unit) => [("digest", cidS (hdS s circuit) s[29]! circuit b == cid), ("extS", extS b Cn h.D circuit 3 h.f),
    ("leC", leC b Cn h.D h.H circuit 65 0 h.pi h.f h.vs h.Q), ("gateOk", gateOk b B.d B.sel), ("gwf", gwf b B.d B.sel), ("wfB", wfB B Cn 4 4)]
  IO.println (if ok then "admitS true" else s!"admitS false, failing {((parts ()).filter (!·.2)).map (·.1)}")
  return if ok then 0 else 1

/-- The cells are read as vOf reads them: the table, the constant one, and bits of cells. The public words are 169 to 172 of the witness,
which starts at word 166. An altered copy has one bit flipped in a cell that some call reads. -/
def relation (shape : String) (b cells witness : ByteArray) : IO UInt32 := do
  let Cn := cnOf (numbers shape); let B := parseF b; let lk := ByteVerifier.lkF (ByteVerifier.lkM B)
  let test := fun (flip : Option Nat) =>
    let cel := fun j => if j / 1024 < Cn ∧ j % 1024 < B.d.RD then
      BitVec.ofNat 64 (wd cells (j / 1024 * B.d.RD + j % 1024) ^^^ if flip = some j then 1 else 0) else 0
    let v := fun j => if j = 1024 * Cn then 1#64 else if Cn < j / 1024 then bitK ((cel (lk j).1).getLsbD ((lk j).2 % 60)) else cel j
    relT b B Cn v fun i => .ofNat 64 (wd witness (3 + i))
  let read := B.d.RF.toArray
  let altered := [1, 2].map fun i => let x := read[i * read.size / 3]!; test (some (1024 * (x >>> 24 % 65536) + x >>> 40))
  IO.println s!"relT {test none}, altered {altered}"
  return if test none && !altered.any id then 0 else 1

/-- The words of HINTS that hold a value with neither a cell nor the name of an output. -/
def unplaced (text : String) (D : Std.HashMap Nat (List (Nat × K))) : Std.HashSet Nat :=
  ((text.splitOn "\n").drop 1).foldl (fun m line => match fields line with
    | u :: rest => let x := 256 * (u.toNat! / 128) + u.toNat! % 128 + 122; if 2 * (D.getD x []).length < rest.length then m.insert x else m
    | [] => m) {}

/-- Takes the items one at a time, each as soon as all but one of the unknowns that it names are settled. The function step gets an
item and its last unknown, and says whether the item settles it. -/
def propagate {σ} (items : Array (List Nat)) (settled : Std.HashSet Nat) (s : σ) (step : σ → Nat → Nat → Option σ) : σ := Id.run do
  let mut users : Std.HashMap Nat (List Nat) := {}; let mut left := #[]; let mut queue := #[]
  for l in items, i in [0:items.size] do
    let u := l.eraseDups.filter (!settled.contains ·)
    for x in u do users := users.insert x (i :: users.getD x [])
    left := left.push u.length
    if u.length = 1 then queue := queue.push i
  let mut settled := settled; let mut s := s; let mut next := 0
  while next < queue.size do
    let i := queue[next]!; next := next + 1
    let some x := items[i]!.find? (!settled.contains ·) | continue
    let some t := step s i x | continue
    s := t; settled := settled.insert x
    for j in (users.getD x []).reverse do
      left := left.modify j (· - 1)
      if left[j]! = 1 then queue := queue.push j
  return s

/-- Advice for backOk. S solves the forms D for the cells and bits, and T lists, for each word that is not yet expressed by
them, linear rows of the file that express it. -/
def backAdvice (Cn id rk : Nat) (B : DB) (circuit : ByteArray) (hints : String) : Back.Ad :=
  let o := 1024 * Cn; let n := wd circuit 2; let D := readForms hints; let form := fun x => D.getD x []
  let inv := fun (a : K) => (invU ⟨a⟩).toBitVec; let coef := fun (l : List (Nat × K)) x => (l.lookup x).getD 0
  let place : Std.HashMap Nat Nat := B.BT.zipIdx.foldl (fun m (q, i) => m.insert q[3]! i) {}
  let bit : Std.HashMap (Nat × Nat) Nat := B.BT.foldl (fun m q => m.insert (q[4]!, q[5]!) q[3]!) {}
  let packed : Std.HashSet Nat := B.BT.foldl (fun m q => m.insert q[4]!) {}
  let carry : Std.HashSet Nat := B.d.RF.foldl (fun m x => let u := x / 65536 % 256
    if u < 44 ∨ 128 ≤ u then m.insert (1024 * (x >>> 24 % 65536) + x >>> 40) else m) {}
  let named : Std.HashSet Nat := (rowsG (glueC circuit)).foldl (fun m r => (cols r).foldl (·.insert ·) m) {}
  let control := fun I => form (256 * I + 167); let varying := fun I => (control I).find? (·.1 ≠ o)
  let h : Back.Ad := {
    S := fun _ => [], D := form, T := [], on := (control · ≠ []), ad := fun I => [190, 191, 192].any fun j => named.contains (256 * I + j)
    car := carry.contains, pk := packed.contains, l0 := fun I => coef (control I) o, dl := fun I => ((varying I).map (·.2)).getD 0
    be := fun I => ((varying I).map (·.1)).getD (B.BT.headD [])[3]!, f := (place.getD · 0), g := fun c z => bit.getD (c, z) 0 }
  -- S: a word whose form has one unsolved variable solves it, and counts as known
  let skip := unplaced hints D
  let words := ((D.toList.filter (!skip.contains ·.1)).mergeSort fun a b => 2 ^ 32 * a.2.length + a.1 ≤ 2 ^ 32 * b.2.length + b.1).toArray
  let start : Std.HashMap Nat CounterCensusModel.Fm × Std.HashSet Nat := (.ofList [(o, [(168, 1)])], .ofList [168])
  let (S, known) := propagate (words.map fun w => (w.2.map (·.1)).filter (· < 2 ^ 30)) (.ofList [o]) start fun (S, known) i c =>
    let (u, l) := words[i]!
    let rest := sub (Back.tau { h with S := (S.getD · []) }) (kl (l.filter (·.1 ≠ c)))
    let solved := (norm (scale (kT (inv (coef l c))) (var u ++ rest))).map fun e => (e.1, e.2.c0)
    some (S.insert c solved, known.insert u)
  let h := { h with S := (S.getD · []) }
  let known := words.foldl (fun m w => if norm (var w.1 ++ sub (Back.tau h) (kl w.2)) = [] then m.insert w.1 else m) known
  -- T: the forms that vanish, each with the words that have to be known before it may be used
  let row := CounterCensusModel.rowAt circuit (offs circuit) 1; let all := Array.replicate (256 * n) true
  let codes := (List.range (glueC circuit).lin.length).flatMap (fun i => [(2 * i + 1, 0, []), (2 * i + 1, 1, []), (2 * i + 1, 2, [])]) ++
    (List.range (16 * n)).filterMap fun x => let I := x / 16; let u := x % 16
      if u < 12 then some (2 ^ 40 + x, 0, [256 * I + 167]) else if u = 12 then some (2 ^ 40 + x, 0, [256 * I + 188, 256 * I + 189])
      else if I = 0 then some (2 ^ 40 + x, 0, []) else none
  let forms := (codes.filterMap fun (x, t, before) => let z := norm (Back.zf h o n id rk row all (x, t, 1))
    if z ≠ [] ∧ norm (sub form z) = [] then some ([(x, t, (1 : K))], before, z) else none).toArray
  let times := fun (a : K) (l : List (Nat × Nat × K)) => l.map fun (x, t, c) => (x, t, kmul a c)
  let settle := fun (forms : Array (List (Nat × Nat × K) × List Nat × Lc)) (r : Array (Nat × List (Nat × Nat × K)) × Std.HashSet Nat) =>
    propagate (forms.map fun f => f.2.1 ++ f.2.2.map (·.1)) r.2 r fun (T, known) i s =>
      let (l, before, z) := forms[i]!
      if before.contains s then none else (z.lookup s).map fun a => (T.push (s, times (inv a.c0) l), known.insert s)
  -- forms that are left with several unknown words are first brought to echelon form
  let echelon : Std.HashSet Nat → Array (Nat × List (Nat × Nat × K) × Lc) := fun known => forms.foldl (fun E (l, before, z) =>
    if !before.all known.contains then E else
    let (l, z) := E.foldl (fun ((l, z) : List (Nat × Nat × K) × Lc) (s, l', z') => match z.lookup s with
      | some a => (l ++ times a.c0 l', norm (z ++ scale a z'))
      | none => (l, z)) (l, z)
    match z.find? (!known.contains ·.1) with
    | some (s, a) => E.push (s, times (inv a.c0) l, scale (kT (inv a.c0)) z)
    | none => E) #[]
  let round := fun (r : Array (Nat × List (Nat × Nat × K)) × Std.HashSet Nat) =>
    let r := settle forms r; settle ((echelon r.2).map fun e => (e.2.1, [], e.2.2)) r
  let T := (round (round (#[], known))).1
  { h with T := T.toList }

/-- cgOk and backOk. A carry cell belongs to the first call that reads it, and a call's pattern lists its zero message words and, if it is constant, its key. -/
def backParts (s : List Nat) (circuit b : ByteArray) (hints : String) : Bool × Bool × List Bool :=
  let Cn := cnOf s; let o := 1024 * Cn; let B := parseF b; let h := backAdvice Cn s[7]! s[30]! B circuit hints; let m := 2 ^ B.d.NI
  let owner : Std.HashMap Nat (Nat × Nat) := B.d.RF.foldl (fun t x => let c := 1024 * (x >>> 24 % 65536) + x >>> 40
    if (t.getD c (m, 0)).1 ≤ x % 65536 then t else t.insert c (x % 65536, x / 65536 % 256)) {}
  let A1 := bkt m (· % 65536) B.d.RF; let A2 := bkt m (·.1 % 65536) B.d.CN; let A3 := bkt m (·[0]!) B.RB
  let pattern := fun I => let W := fun j => WB { B with d := dI B.d A1 A2 I, RB := A3.getD I [] } Cn I (vwd (j - 122))
    let key := (List.range' 176 4).map fun j => (j, W j)
    ((List.range' 168 8).filter (W · = [])).map (·, (0 : K)) ++
      if key.all (·.2.all (·.1 = o)) then key.map fun (j, l) => (j, (lcv (fun _ => 1) l).c0) else []
  let patterns := (Array.range m).map pattern; let P := patterns.toList.eraseDups.toArray
  let cg := Task.spawn fun _ => cgOk b h.car (owner.getD · (0, 0)) B Cn P fun I => P.idxOf patterns[I]!
  let ok := Back.backOk h s[7]! s[30]! b B Cn circuit
  (cg.get, ok, if ok then [] else Back.backL h s[7]! s[30]! b B Cn circuit)

/-- With alter, each copy of the layout has one word changed: a coefficient of a row, a constant that a call reads, a cell that a call reads,
a carry cell that two calls then share, a constant carry word, and a node of the graph. -/
def back (shape : String) (circuit b : ByteArray) (hints : String) (alter : Bool) : IO UInt32 := do
  let s := numbers shape; let d := (parseF b).d
  let say := fun (r : Bool × Bool × List Bool) => s!"cgOk {r.1}, backOk {r.2.1}" ++ if r.2.1 then "" else
    s!", failing {((["one", "bits", "public", "calls", "rows"].zip r.2.2).filter (!·.2)).map (·.1)}"
  let put := fun i (x : Nat) => (List.range 8).foldl (fun (c : ByteArray) k => c.set! (8 * i + k) (x >>> (8 * k)).toUInt8) b
  let late := fun {α} (l : List α) (p : α → Bool) => let z := l.zipIdx.filter (p ·.1); (z[z.length / 2]?.map (·.2)).getD 0
  let carries := fun u => u < 44 ∨ 128 ≤ u; let cn := d.o + 10432; let rows := cn + 2 * d.CN.length
  let middle := (d.rows.take (d.rows.length / 2)).foldl (fun o q => o + 1 + 4 * q.e.length) rows
  let coefficient := ((List.range' (middle + 2) 3).find? (wd b · ≠ 0)).getD 0
  let read := 12 + late d.RF fun x => x / 65536 % 256 = 45; let shared := 12 + late d.RF fun x => x / 65536 % 256 = 7
  let other := 12 + d.RF.findIdx fun x => x / 65536 % 256 = 7
  let constant := cn + 1 + 2 * late d.CN fun x => x.1 / 65536 = 52; let fixed := cn + 1 + 2 * late d.CN fun x => carries (x.1 / 65536)
  let node := d.DG[0]! + 1 + wd b d.DG[0]! + 2 * (64 * 172 + 5)
  let copies := if !alter then [] else [("coefficient", put coefficient (wd b coefficient ^^^ 2)), ("constant", put constant (wd b constant ^^^ 1)),
    ("cell", put read (wd b read ^^^ 2 ^ 40)), ("shared carry", put shared (wd b shared % 2 ^ 24 + wd b other >>> 24 <<< 24)),
    ("constant carry", put fixed (wd b fixed ^^^ 2)), ("node", put node (wd b node ^^^ 1))]
  let tasks := copies.map fun (name, c) => (name, Task.spawn (prio := .dedicated) fun _ => backParts s circuit c hints)
  let r := backParts s circuit b hints
  IO.println s!"{say r}; blocks {wd circuit 2}"
  for (name, t) in tasks do IO.println s!"  altered layout, {name}: {say t.get}"
  return if r.1 && r.2.1 && tasks.all (fun t => !(t.2.get.1 && t.2.get.2.1)) then 0 else 1

/-- CERTIFICATE: a line "blocks adders", then lines "idle j", "call j fact" and
"step kind ; form ; arguments ; rows", where forms and arguments are pairs and rows are triples. -/
def census (circuit : ByteArray) (text : String) : IO UInt32 := do
  let lines := (text.splitOn "\n").map fields
  let [cap, al] := lines.head!.map String.toNat! | return 2
  let rec pairs : List Nat → List (Nat × K)
    | a :: b :: l => (a, .ofNat 64 b) :: pairs l
    | _ => []
  let rec triples : List Nat → List (Nat × Nat × K)
    | a :: b :: c :: l => (a, b, .ofNat 64 c) :: triples l
    | _ => []
  let mut idle : Std.HashSet Nat := {}; let mut ix : Std.HashMap Nat Nat := {}; let mut steps : Array CounterCensusModel.St := #[]
  for l in lines.tail do
    match l with
    | ["idle", j] => idle := idle.insert j.toNat!
    | ["call", j, i] => ix := ix.insert j.toNat! i.toNat!
    | "step" :: r =>
      let [[k], f, a, rs] := (r.splitOn ";").map (·.map String.toNat!) | return 2
      steps := steps.push ⟨k, pairs f, pairs a, triples rs⟩
    | _ => pure ()
  let ok := CounterCensusModel.cenOk circuit al cap steps.toList (ix.getD · steps.size) idle.contains
  IO.println s!"cenOk {ok}"
  return if ok then 0 else 1

def main : List String → IO UInt32
  | ["verify", s, c, l] => do verify s (← IO.FS.readBinFile c) (← IO.FS.readBinFile l)
  | ["layout", s, c, l, h] => do layoutCheck s (← IO.FS.readBinFile c) (← IO.FS.readBinFile l) (← IO.FS.readFile h)
  | ["four-layer", s, c, l, h] => do
    fourLayer s (← IO.FS.readBinFile c) (← IO.FS.readBinFile l) (← IO.FS.readFile h) (← IO.FS.readBinFile (l ++ ".digest"))
  | ["relation", s, l, c, w] => do relation s (← IO.FS.readBinFile l) (← IO.FS.readBinFile c) (← IO.FS.readBinFile w)
  | "back" :: s :: c :: l :: h :: alter => do back s (← IO.FS.readBinFile c) (← IO.FS.readBinFile l) (← IO.FS.readFile h) (alter = ["alter"])
  | ["census", c, t] => do census (← IO.FS.readBinFile c) (← IO.FS.readFile t)
  | _ => do IO.println "usage: see the head of Agreement.lean"; return 2
