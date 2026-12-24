import TCB.Standins
import TCB.Link
import NistP.Edge.ReadC
import NistP.Edge.System
import NistP.Edge.Switches
/-!
seam TARGET SIGNATURES ROUNDS [SEED]: interprets the functions of the target as parsed from Gen/Text/TARGET.c, executes each call of an
assembly routine on the processor, and compares the results with those of the compiled functions.
A routine gets its inputs and random bytes everywhere else. The call must fit its signature and change only results and clobbered spans.
It is made a second time with other random bytes, also in the bytes that it may read past the end of a string and in the unused registers (`Local` in
TCB/Left.lean): the results must be equal, and every other byte equal in both calls or unchanged in both.
With SHORT set, the samplers of ML-DSA often report too few coefficients, in both runs, so that the rare paths are executed.
The portable target is linked with the files of its routines, which are interpreted too; only memcmp is external.
seam TARGET --probe FILE prints the values of the functions fastpq_probe0, fastpq_probe1, .. of FILE, appended to the text.
For cerberus.py: with DUMP set, the calls and their results in the model are written to that file; ONLY names one of sha3, 512, .., 87.
seam FILE --run interprets the calls on the standard input in FILE alone and writes them out likewise.
-/
open NistP.Edge PQ.Top

@[extern "seam_base"] opaque base : Unit → UInt64
@[extern "seam_noise"] opaque noise (n : USize) (seed : UInt64) : ByteArray
@[extern "seam_call"] opaque machine (name : @& String) (memory words : @& ByteArray) : ByteArray

abbrev Span := Nat × Nat

inductive Param where
  | word | const (v : Nat)
  | buffer (size align : Nat) (ins outs junk : List Span)
  | pointers (size align : Nat) (ins : List Span) (first n : Nat) (s : Span)

structure Sig where
  status : Bool
  params : List Param

def spans (s : String) : List Span := if s == "" then [] else (s.splitOn ",").map fun x => let l := x.splitOn "-"; (l[0]!.toNat!, l[1]!.toNat!)

def parse (l : String) : String × Sig :=
  let w := l.splitOn " "
  (w[0]!, ⟨w[1]! == "1", (w.drop 2).map fun p => match p.splitOn ":" with
    | ["c", v] => .const v.toNat!
    | ["b", n, a, i, o, j] => .buffer n.toNat! a.toNat! (spans i) (spans o) (spans j)
    | ["p", n, a, i, f, k, s] => .pointers n.toNat! a.toNat! (spans i) f.toNat! k.toNat! (spans s)[0]!
    | _ => .word⟩)

/-- Bytes of a block that a call accesses; spans are relative to the pointer. -/
structure Area where
  p : Ptr
  size : Nat
  align : Nat := 1
  ins : List Span := []
  written : List Span := []
  junk : List Span := []

/-- The inputs without the bytes past the end of a string, as `Param.core` defines them. -/
def Area.core (a : Area) : List Span :=
  match a.ins, a.written with
  | [(0, k), _], [] => if a.size ≤ k + 64 then [(0, k)] else a.ins
  | _, _ => a.ins

def stored (m : Mem) (p : Ptr) (o : Nat) : Option Ptr := (decode (m.read { p with off := p.off + o } 8)).bind Val.place

def areas (m : Mem) : Param → Val → Option (List Area)
  | .word, .int _ => some []
  | .word, .ptr p => some [⟨p, 0, 1, [], [], []⟩]
  | .const v, .int n => if n = v then some [] else none
  | .buffer 0 .., .int _ => some []
  | .buffer n a i o j, .ptr p => some [⟨p, n, a, i, o ++ j, j⟩]
  | .pointers n a i first k s, .ptr p => do
    let l ← (List.range k).mapM fun j => (stored m p (first + 8 * j)).map fun q => (⟨{ q with off := q.off + s.1 }, s.2 - s.1, 1, [(0, s.2 - s.1)], [], []⟩ : Area)
    pure (⟨p, n, a, (first, first + 8 * k) :: i, [], []⟩ :: l)
  | _, _ => none

def whole (m : Mem) (p : Ptr) : Ptr := { p with lo := 0, hi := m[p.blk]!.cells.size }

def fits (m : Mem) (l : List Area) : Bool :=
  l.all (fun a => a.size == 0 || m.ok (whole m a.p) a.size a.align && (a.written.isEmpty || m.room (whole m a.p) a.size a.align)) &&
  l.zipIdx.all fun (a, i) => (l.drop (i + 1)).all fun b => a.written.isEmpty && b.written.isEmpty || a.p.apart a.size b.p b.size

/-- The position of byte 0 of each block: aligned no more than the block is known to be, with random bytes around the accessed areas. -/
def lay (m : Mem) (l : List Area) : List (Nat × Int) × Nat :=
  (l.map (·.p.blk)).eraseDups.foldl (init := ([], 256)) fun (at', next) b =>
    let mine := l.filter (·.p.blk == b)
    let (lo, hi) := ((mine.map (·.p.off)).min?.getD 0 / 128 * 128, (mine.map fun a => a.p.off + a.size).max?.getD 0)
    let start := next / 128 * 128 + 128 + m[b]!.align % 128
    ((b, (start : Int) - lo) :: at', start + (hi - lo) + 256)

def address (at' : List (Nat × Int)) (p : Ptr) : Option Nat := (at'.lookup p.blk).map fun (x : Int) => (x + (p.off : Int)).toNat

def bytes8 (n : Nat) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (n >>> (8 * i))
def wordOf (at' : List (Nat × Int)) : Val → Nat
  | .int n => n
  | .ptr p => ((address at' p).map (· + (base ()).toNat)).getD 0
  | _ => 0

initialize findings : IO.Ref (Std.HashMap String Nat) ← IO.mkRef {}
initialize ticks : IO.Ref UInt64 ← IO.mkRef 0
def note (s : String) : BaseIO Unit := findings.modify (·.alter s fun n => some (n.getD 0 + 1))

/-- The number of blocks of the caller, and their bytes (block, offset) that a routine was the last to clobber. -/
initialize callers : IO.Ref Nat ← IO.mkRef 0
initialize clobbered : IO.Ref (Std.HashSet (Nat × Nat)) ← IO.mkRef {}
/-- Bytes of results: all, and those left out as clobbered. -/
initialize results : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)

def letters (l : List Cell) : String := String.join <| l.map fun
  | .byte b => String.ofList [(b.toNat / 16).digitChar, (b.toNat % 16).digitChar]
  | .part (.ptr p) 0 => s!"<{p.blk}+{p.off}>"
  | .part .. => ".."
  | .unset => "??"
def json : Val → String
  | .int n => toString n
  | .ptr p => s!"[{p.blk},{p.off}]"
  | _ => "null"

/-- The file for the records, and the external calls of the call that is running. -/
initialize dump : IO.Ref (Option IO.FS.Handle) ← IO.mkRef none
initialize outer : IO.Ref (Array String) ← IO.mkRef #[]

/-- Runs a call and writes a line of JSON: the arguments, the bytes that they reach before and after the call, the value, the external calls. -/
def recording (keep : Bool) (f : String) (args : List Val) (m : Mem) (go : Mem → Option (Except Jump Val × State)) : BaseIO (Option (Val × Mem)) := do
  let result (m : Mem) : Option (Val × Mem) := match go m with | some (.ok v, s) => some (v, s.mem) | _ => none
  let some h := (← dump.get).filter fun _ => keep | return result m
  let l := args.filterMap Val.place
  let l := l ++ l.flatMap fun p => (m.read { p with off := p.lo } (p.hi - p.lo)).filterMap fun | .part (.ptr q) 0 => some q | _ => none
  let parts := (l.map (·.blk)).eraseDups.map fun b =>
    let mine := l.filter (·.blk == b)
    (⟨b, 0, (mine.map (·.hi)).max?.getD 0, (mine.map (·.lo)).min?.getD 0⟩ : Ptr)
  let text (m : Mem) := parts.map fun p => s!"[{p.blk},{p.off},{m[p.blk]!.align},\"{letters (m.read p (p.hi - p.off))}\"]"
  let line ← IO.mkRef s!"\{\"f\":\"{f}\",\"args\":{args.map json},\"before\":{text m}"
  outer.set #[]
  let r := result m
  if let some (v, m') := r then line.modify (· ++ s!",\"value\":{json v},\"after\":{text m'}")
  discard (h.putStrLn s!"{← line.get},\"outer\":{(← outer.get).toList}}" *> h.flush).toBaseIO
  pure r

structure Done where
  at' : List (Nat × Int)
  before : ByteArray
  after : ByteArray
  value : Nat

/-- The call on the processor. -/
def onMachine (f : String) (args : List Val) (m : Mem) (l : List Area) : IO Done := do
  let (at', size) := lay m l
  let mut before := noise size.toUSize (← ticks.modifyGet fun t => (t, t + 1))
  for a in l do
    let x := (address at' a.p).get!
    for s in a.ins do
      for o in [s.1:s.2] do
        match m.cell a.p.blk (a.p.off + o) with
        | .byte b => before := before.set! (x + o) b
        | .part v i => before := before.set! (x + o) (bytes8 (wordOf at' v))[i]!
        | .unset => pure ()
  let after := machine f before ⟨(args.flatMap (bytes8 <| wordOf at' ·)).toArray⟩
  if after.size == 0 then throw (IO.userError s!"no function {f}")
  let mut rest := after.extract 0 size
  for a in l do
    for s in a.written do rest := before.copySlice ((address at' a.p).get! + s.1) rest ((address at' a.p).get! + s.1) (s.2 - s.1)
  if rest != before then note s!"FAULT {f} writes outside its signature"
  pure ⟨at', before, after, (List.range 8).foldr (fun i v => 256 * v + (after.get! (size + i)).toNat) 0⟩

/-- The call of a routine, and the same call with other bytes around its inputs. -/
def twice (f : String) (status : Bool) (args : List Val) (m : Mem) (l : List Area) : IO Done := do
  let d ← onMachine f args m l
  let size := d.before.size
  let mut other := noise size.toUSize (← ticks.modifyGet fun t => (t, t + 1))
  let place (a : Area) (s : Span) := (address d.at' a.p).get! + s.1
  for a in l do
    for s in a.core do other := d.before.copySlice (place a s) other (place a s) (s.2 - s.1)
  let after := machine f other ⟨(args.flatMap (bytes8 <| wordOf d.at' ·)).toArray⟩
  if status && after.extract size (size + 8) != d.after.extract size (size + 8) then note s!"FAULT {f} is not local: the value differs"
  for a in l do
    for s in a.written do
      for x in [place a s:place a s + (s.2 - s.1)] do
        if after.get! x != d.after.get! x then
          if !a.junk.contains s then note s!"FAULT {f} is not local: a result differs"
          else if after.get! x != other.get! x || d.after.get! x != d.before.get! x then note s!"FAULT {f} is not local: a clobbered byte differs"
  pure d

def back (d : Done) (l : List Area) (m : Mem) : Mem :=
  l.foldl (init := m) fun m a => a.written.foldl (init := m) fun m s =>
    m.write { a.p with off := a.p.off + s.1 } ((List.range' s.1 (s.2 - s.1)).map fun o => .byte (d.after.get! ((address d.at' a.p).get! + o)))

abbrev Sigs := Std.HashMap String (List Sig)

def sigsFor (S : Sigs) (f : String) (args : List Val) : List Sig :=
  let n := (args.getLast?.bind Val.nat).getD 0
  let one := fun r => [⟨false, [.buffer 200 8 [(0, 200)] [(0, 200)] [], .buffer (r * n) 1 [(0, r * n)] [] [], .const n]⟩]
  if f.startsWith "fastpq_edge_wipe" then [⟨false, [.buffer n 64 [] [(0, n)] [], .const n]⟩]
  else S.getD f [] ++ if n ≤ 12 then [] else if f.startsWith "fastpq_keccak_one136" then one 136 else if f.startsWith "fastpq_keccak_one168" then one 168 else []

initialize written : IO.Ref (List Area) ← IO.mkRef []

def reached (S : Sigs) (f : String) (args : List Val) (m : Mem) : IO (Sig × List Area) := do
  let some (g, l) := (sigsFor S f args).findSome? fun g =>
      if g.params.length == args.length then ((g.params.zip args).mapM fun x => areas m x.1 x.2).map (g, ·.flatten) else none
    | note s!"NO SIGNATURE {f} {args.filterMap Val.nat}"; throw (IO.userError f)
  if (← dump.get).isSome then
    let paths := (g.params.zip args).zipIdx.flatMap fun
      | ((.pointers _ _ _ first k s, _), i) => [i] :: (List.range k).map fun j => [i, first + 8 * j, s.1]
      | ((_, .ptr _), i) => [[i]]
      | _ => []
    let ins (a : Area) := a.ins.map fun s => s!"[{s.1},\"{letters (m.read { a.p with off := a.p.off + s.1 } (s.2 - s.1))}\"]"
    outer.modify (·.modify ((← outer.get).size - 1) (· ++ s!",\"areas\":{(paths.zip l).map fun (w, a) => s!"[{w},{a.size},{a.align},{ins a}]"}"))
  if !fits m l then
    note s!"FAULT {f} does not fit its signature"
    if (← dump.get).isSome then throw (IO.userError f)
  written.set l
  note s!"calls {f}"
  pure (g, l)

/-- Runs a stand-in and the routine itself. What the stand-in clobbers stays unset until both have run. -/
def beside (S : Sigs) (f : String) (k : Kind) (args : List Val) (m : Mem) : IO (Val × Mem) := do
  let l ← match k, args with
    | .copy _, [.ptr d, .ptr s, .int n] => note s!"calls {f}"; pure [⟨d, n, 1, [], [(0, n)], []⟩, ⟨s, n, 1, [(0, n)], [], []⟩]
    | _, _ => (·.2) <$> reached S f args m
  let d ← twice f false args m l
  let X : Outside := fun g a m => match g, a with
    | "spoil", [.ptr p, _, .int n] => if m.room (whole m p) n 64 then some (.unset, m.write p (.replicate n .unset)) else none
    | "spoil", [.ptr p, _, .int n, .ptr t] => if m.room (whole m p) n 64 && m.room (whole m t) 4096 64 then
        some (.unset, (m.write p (.replicate n .unset)).write t (.replicate 4096 .unset)) else none
    | "verify_c", [.ptr p, .ptr t, _] => some (.unset, back d [⟨p, 1600, 1, [], [(0, 1600)], []⟩, ⟨t, 4096, 1, [], [(0, 4096)], []⟩] m)
    | _, _ => none
  let some (.ok v, s) := run ⟨[(f, k.func 0)], []⟩ X 4 f args ⟨#[], m, []⟩ | note s!"FAULT the stand-in for {f} is stuck"; throw (IO.userError f)
  let mut m' := s.mem
  for a in l do
    for w in a.written do
      for o in [w.1:w.2] do
        let real := d.after.get! ((address d.at' a.p).get! + o)
        match m'.cell a.p.blk (a.p.off + o) with
        | .byte b => if b != real then note s!"FAULT {f} differs from its stand-in"
        | .part v i => if (bytes8 (wordOf d.at' v))[i]! != real then note s!"FAULT {f} writes another address than its stand-in"
        | .unset => if !(k matches .copy _) then m' := m'.write { a.p with off := a.p.off + o } [.byte real]
  pure (v, m')

/-- Records the external call that `go` makes. -/
def logged (f : String) (args : List Val) (go : BaseIO (Option (Val × Mem))) : BaseIO (Option (Val × Mem)) := do
  if f == "memcmp" || (← dump.get).isNone then return ← go
  outer.modify (·.push s!"\{\"f\":\"{f}\",\"args\":{args.map json}"); written.set []
  let r ← go
  let outs (m : Mem) (a : Area) := a.written.map fun s => s!"[{s.1},\"{letters (m.read { a.p with off := a.p.off + s.1 } (s.2 - s.1))}\"]"
  let l ← written.get
  outer.modify (·.modify ((← outer.get).size - 1) (· ++ (r.elim "" fun (v, m) => s!",\"value\":{json v},\"written\":{l.map (outs m)}") ++ "}"))
  pure r

def outside (S : Sigs) : Outside := fun f args m => unsafe unsafeBaseIO <| logged f args do
  let r ← EIO.toBaseIO (ε := IO.Error) do
    match f, args, kinds.lookup f with
    | "memcmp", [.ptr a, .ptr b, .int n], _ =>
      if m.ok a n 1 && m.ok b n 1 && (number (m.read a n)).isSome && (number (m.read b n)).isSome then
        pure (.int (m.read a n != m.read b n).toNat, m) else note "FAULT memcmp"; throw (IO.userError f)
    | _, _, some k => beside S f k args m
    | _, _, none =>
      let (g, l) ← reached S f args m
      let d ← twice f g.status args m l
      for a in l do
        if a.p.blk < (← callers.get) then for s in a.written do
          for o in [s.1:s.2] do clobbered.modify fun c => if a.junk.contains s then c.insert (a.p.blk, a.p.off + o) else c.erase (a.p.blk, a.p.off + o)
      pure (if g.status then Val.int d.value else .unset, back d l m)
  pure r.toOption

/-- A call from the top-level file into another file of `L`. It starts a new run, so that its trace is dropped. With `short`, a sampler
that `seam.c` would overrule accepts no candidate. -/
def inside (L : Program) (short : Bool) : Outside := fun f args m => unsafe unsafeBaseIO do
  if f == "memcmp" then return outside {} f args m
  note s!"calls {f}"
  let refused := short && match args with
    | _ :: .ptr b :: _ => match m.cell b.blk b.off with | .byte x => x % 8 == 0 | _ => false
    | _ => false
  let has (s : String) := (f.splitOn s).length > 1
  if refused && (has "_sample" || has "dsa_eta") then return args.getLast?.map (·, m)
  let n := (← findings.get).getD s!"calls {f}" 0
  let some (v, m) ← recording (n ≤ 3 || n % 64 == 0) f args m (run L (outside {}) 100000 f args ⟨#[], ·, []⟩) | note s!"FAULT {f} is stuck"; return none
  return some (if refused && has "dsa_challenge" then .int 0 else v, m)

/-- An argument of a function of the library. -/
inductive Arg where
  | inp (b : ByteArray) (align := 1) | out (n : Nat) (align := 1) | both (b : ByteArray) | num (n : Nat)

/-- Runs the function interpreted and compiled, and returns the value and the bytes of the results. These must agree, except where a routine
clobbered them or a call fails under SHORT, when results may depend on clobbered bytes. A byte that the interpreter leaves unset has to be unchanged; with `same`, a call that succeeds leaves none. -/
def both (P : Program) (S : Outside) (f : String) (args : List Arg) (status := true) (same := true) : IO (Nat × List ByteArray) := do
  let mut m : Mem := P.data.toArray.map fun d => ⟨(d.2.flatMap Init.cells).toArray, false, d.1, none, 0⟩
  let mut vals := #[]
  let mut l : Array Area := #[]
  for a in args do
    let (cells, w, al) : Array Cell × Bool × Nat := match a with
      | .inp b al => (b.data.map .byte, false, al)
      | .out n al => (.replicate n .unset, true, al)
      | .both b => (b.data.map .byte, true, 64)
      | .num _ => (#[], false, 1)
    if let .num n := a then vals := vals.push (Val.int n) else
      let p : Ptr := ⟨m.size, 0, cells.size, 0⟩
      m := m.push ⟨cells, w, al, none, 0⟩
      vals := vals.push (.ptr p)
      l := l.push ⟨p, cells.size, al, if a matches .out .. then [] else [(0, cells.size)], if w then [(0, cells.size)] else [], []⟩
  let d ← onMachine f vals.toList m l.toList
  note s!"runs {f}"
  callers.set m.size; clobbered.set {}
  let some (v, m') ← recording true f vals.toList m (run P S 100000 f vals.toList ⟨#[], ·, []⟩) | note s!"FAULT {f} is stuck"; pure (0, [])
  let value := if status then d.value % 2 ^ 32 else 1
  if status && v != .int value then note s!"FAULT {f} returns another value"
  let mut outs := #[]
  let junk ← clobbered.get
  let loose := value != 1 && (← IO.getEnv "SHORT").isSome
  for a in l do
    if a.written.isEmpty then continue
    let x := (address d.at' a.p).get!
    let mut b := d.after.extract x (x + a.size)
    for o in [0:a.size] do
      match m'.cell a.p.blk o with
      | .byte c => if c == b.get! o then pure () else if loose || junk.contains (a.p.blk, o) then b := b.set! o c else note s!"FAULT {f} gives other bytes"
      | _ => if same && value == 1 || b.get! o != d.before.get! (x + o) then note s!"FAULT {f} leaves a result unset"
    outs := outs.push b
    results.modify fun r => (r.1 + a.size, r.2 + junk.fold (fun n x => n + (x.1 == a.p.blk).toNat) 0)
  pure (value, outs.toList)

def fresh (n : Nat) : IO ByteArray := do pure (noise n.toUSize (← ticks.modifyGet fun t => (t, t + 1)))
def spoilt (b : ByteArray) : IO ByteArray := do
  let r ← fresh 3
  let i := (r[0]!.toNat + 256 * r[1]!.toNat) % b.size
  pure (b.set! i (b.get! i ^^^ ((1 : UInt8) <<< (r[2]! % 8))))
def expect (s : String) (b : Bool) : IO Unit := do unless b || (← IO.getEnv "SHORT").isSome do note s!"FAULT {s}"

def kem (P : Program) (S : Outside) (t : String) (N k : Nat) : IO Unit := do
  let f (x : String) (a : List Arg) (status := true) (same := true) := both P S s!"fastpq_mlkem{N}_{x}_{t}" a status same
  let (ek, ct) := (384 * k + 32, if k == 4 then 1568 else 320 * k + 128)
  let (pe, pd) := (576 * k * (k + 1) + 64, 576 * k * (k + 1) + 1024 * k + 128)
  let (seed, m) := (← fresh 64, ← fresh 32)
  let (_, [e, d]) ← f "keygen" [.out ek, .out (768 * k + 96), .inp seed] false | return
  let (_, [e', kept]) ← f "keygen_prepared" [.out ek, .out pd 64, .inp seed] false false | return
  let (_, [c, key]) ← f "encaps" [.out ct, .out 32, .inp e, .inp m] | return
  let (_, [qe]) ← f "prepare_ek" [.out pe 64, .inp e] true false | return
  let (_, [qd]) ← f "prepare_dk" [.out pd 64, .inp d] true false | return
  let (_, [c', key']) ← f "encaps_prepared" [.out ct, .out 32, .inp qe 64, .inp m] false | return
  expect "prepared ML-KEM keys" (e == e' && c == c' && key == key')
  for (x, good) in [(c, true), (← spoilt c, false)] do
    let (_, [a]) ← f "decaps" [.out 32, .inp x, .inp d] | return
    for q in [qd, kept] do
      let (_, [b]) ← f "decaps_prepared" [.out 32, .inp x, .inp q 64] false | return
      expect "decapsulation" (a == b && (a == key) == good)
  discard <| f "encaps" [.out ct, .out 32, .inp ((e.set! 0 255).set! 1 255), .inp m]
  discard <| f "prepare_ek" [.out pe 64, .inp ((e.set! 0 255).set! 1 255)] true false
  let bad := d.set! (768 * k + 40) (d.get! (768 * k + 40) ^^^ 1)
  discard <| f "decaps" [.out 32, .inp c, .inp bad]
  discard <| f "prepare_dk" [.out pd 64, .inp bad] true false

def dsa (P : Program) (S : Outside) (t : String) (N k l pk sk sg : Nat) : IO Unit := do
  let f (x : String) (a : List Arg) (status := true) (same := true) := both P S s!"fastpq_mldsa{N}_{x}_{t}" a status same
  let (ps, pv) := (128 + 1024 * k * l + 832 * (k + l) + 1664 * k, 128 + 1024 * k * l + 1664 * k)
  let r ← fresh 3
  let (seed, rnd, text, ctx) := (← fresh 32, ← fresh 32, ← fresh (r[0]!.toNat + 256 * (r[1]!.toNat % 3)), ← fresh (r[2]!.toNat % 2 * r[2]!.toNat))
  let msg := [Arg.inp text, .num text.size, .inp ctx, .num ctx.size]
  let (_, [p, s]) ← f "keygen" [.out pk, .out sk, .inp seed] | return
  let (_, [p', kept]) ← f "keygen_prepared" [.out pk, .out ps 64, .inp seed] true false | return
  let (_, [qs]) ← f "prepare_sk" [.out ps 64, .inp s] true false | return
  let (_, [qp]) ← f "prepare_pk" [.out pv 64, .inp p] true false | return
  let (_, [μ]) ← both P S s!"fastpq_mldsa_mu_{t}" [.out 64, .inp (s.extract 64 128), .num 0, .inp ctx, .num ctx.size, .inp text, .num text.size] | return
  let (_, [σ]) ← f "sign" ([Arg.out sg, .inp s] ++ msg ++ [Arg.inp rnd]) | return
  let (_, [a]) ← f "sign_mu" [.out sg, .inp s, .inp μ, .inp rnd] | return
  let (_, [b]) ← f "sign_prepared" ([Arg.out sg, .inp qs 64] ++ msg ++ [Arg.inp rnd]) | return
  let (_, [c]) ← f "sign_prepared_mu" [.out sg, .inp kept 64, .inp μ, .inp rnd] | return
  expect "signing" (p == p' && σ == a && σ == b && σ == c)
  for (x, good) in [(σ, 1), (← spoilt σ, 0), (σ.set! (sg - 1) 255, 0), (σ.set! (sg - k - 1) (σ.get! (sg - k - 1) ^^^ 1), 0)] do
    for (name, args) in [("verify", [Arg.inp p, .inp x] ++ msg), ("verify_mu", [.inp p, .inp x, .inp μ]),
        ("verify_prepared", [Arg.inp qp 64, .inp x] ++ msg), ("verify_prepared_mu", [.inp qp 64, .inp x, .inp μ])] do
      expect "verification" ((← f name args).1 == good)
  discard <| both P S s!"fastpq_mldsa_mu_{t}" [.out 64, .inp μ, .num 0, .inp (← fresh 256), .num 256, .inp text, .num text.size]
  discard <| f "sign_mu" [.out sg, .inp (s.set! 128 255), .inp μ, .inp rnd]
  discard <| f "sign" [.out sg, .inp s, .inp text, .num text.size, .inp (← fresh 256), .num 256, .inp rnd]

def sha3 (P : Program) (S : Outside) (t : String) : IO Unit := do
  for (rate, domain) in [(144, 6), (136, 6), (104, 6), (72, 6), (168, 31), (136, 31)] do
    let mut h : ByteArray := ⟨.replicate 200 0 ++ ([0, rate, 0, domain, 0].flatMap fun n => (bytes8 n).take 4).toArray ++ .replicate 36 0⟩
    for squeeze in [false, false, true, true] do
      let r ← fresh 2
      let n := r[0]!.toNat + 256 * (r[1]!.toNat % 9)
      let (_, h' :: _) ← if squeeze then both P S s!"fastpq_sha3_squeeze_{t}" [.both h, .out n, .num n] false
        else both P S s!"fastpq_sha3_absorb_{t}" [.both h, .inp (← fresh n), .num n] false | return
      h := h'

/-- Arguments: a number, or b:HEX for a buffer (?? for a byte without a value). External functions change nothing; those that leave a
call return their second argument, the others a number from the first word of the line. -/
def alone (file : String) : IO UInt32 := do
  let P := (← IO.ofExcept (C.reading (C.switches "narrow:domain narrow:cpu narrow:calls") (("t.c", ← IO.FS.readFile file) :: C.system))).prog
  for line in ← (← IO.getStdin).lines do
    let value :: f :: words := line.splitOn " " | return 2
    let mut m : Mem := P.data.toArray.map fun d => ⟨(d.2.flatMap Init.cells).toArray, false, d.1, none, 0⟩
    let mut args := #[]
    for w in words do
      if let some n := w.toNat? then args := args.push (Val.int n) else
        let c := w.toUTF8
        let cells := Array.ofFn (n := c.size / 2 - 1) fun i => match C.number s!"0x{String.fromUTF8! (c.extract (2 * i + 2) (2 * i + 4))}" with
          | some n => Cell.byte n.1.toUInt8
          | none => .unset
        args := args.push (.ptr ⟨m.size, 0, cells.size, 0⟩)
        m := m.push ⟨cells, true, 64, none, 0⟩
    let X : Outside := fun g a m => if g == "memcmp" then outside {} g a m else unsafe unsafeBaseIO <|
      logged g a (pure (some (if g.startsWith "fastpq_edge_leave" then a[1]! else .int value.toNat!, m)))
    discard (recording true f args.toList m (run P X 100000 f args.toList ⟨#[], ·, []⟩))
  pure 0

def main (a : List String) : IO UInt32 := do
  let t := a[0]!
  if let some d ← IO.getEnv "DUMP" then dump.set (← IO.FS.Handle.mk d .write)
  if a[1]! == "--run" then return ← alone t
  let more ← if a[1]! == "--probe" then IO.FS.readFile a[2]! else pure ""
  let read (text : String) := IO.ofExcept (C.reading (C.switches "narrow:domain") (("t.c", text) :: C.system))
  let r ← read ((← IO.FS.readFile ((← IO.getEnv "TEXT").getD s!"Gen/Text/{t}.c")) ++ more)
  if more != "" then
    for (f, _) in r.prog.funcs do
      if f.startsWith "fastpq_probe" then
        if let some (.ok (.int n), _) := run r.prog (fun _ _ _ => none) 9 f [] ⟨#[], #[], []⟩ then IO.println s!"{f} {n}"
    return 0
  let files ← (if t == "portable" then ["keccak", "kem", "dsa", "dsa_sample", "wipe"] else []).mapM fun n => do
    pure (n, (← read (← IO.FS.readFile s!"{(← IO.getEnv "FILES").getD "Gen/Text"}/{n}_portable.c")).prog)
  let L := PQ.Port.link r.prog files
  let P := { r.prog with funcs := r.prog.funcs.filter (fun e => (kinds.lookup e.1).isNone), data := L.data }
  let sigs : Sigs := (← IO.FS.lines a[1]!).foldl (fun S l => let e := parse l; S.insert e.1 (S.getD e.1 [] ++ [e.2])) {}
  let short := (← IO.getEnv "SHORT").isSome
  let S := if files.isEmpty then outside sigs else inside L short
  ticks.set (((a[3]?.map String.toNat!).getD 0).toUInt64 <<< 40)
  let only ← IO.getEnv "ONLY"
  let wanted (s : String) := only.all (· == s)
  for _ in [0:a[2]!.toNat!] do
    if wanted "sha3" then sha3 P S t
    for (N, k) in [(512, 2), (768, 3), (1024, 4)] do if wanted (toString N) then kem P S t N k
    for (N, k, l, pk, sk, sg) in [(44, 4, 4, 1312, 2560, 2420), (65, 6, 5, 1952, 4032, 3309), (87, 8, 7, 2592, 4896, 4627)] do
      if wanted (toString N) then dsa P S t N k l pk sk sg
  let l := (← findings.get).toList
  let count (s : String) := let x := l.filter (·.1.startsWith s); s!"{(x.map (·.2)).sum} of {x.length}"
  let bad := l.filter fun e => !e.1.startsWith "calls" && !e.1.startsWith "runs"
  for e in bad do IO.println s!"{e.1} ({e.2})"
  IO.println s!"{t}: runs {count "runs"} functions, calls {count "calls"} routines, {(← results.get).1} bytes of results ({(← results.get).2} clobbered), {bad.length} findings"
  pure (if bad.isEmpty then 0 else 1)
