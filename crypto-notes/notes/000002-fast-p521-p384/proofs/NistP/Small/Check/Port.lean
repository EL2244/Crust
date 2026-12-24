import NistP.Small.Check.Crate
/-! # The portable machine of the crate: how its units are called and its assembly is read (part of the statements), and the check -/
namespace NistP.Small.Port
open NistP.Edge NistP.Edge.Sym NistP.Small.Llvm NistP.Small.Text NistP.Small.Rust

/-- As Rust.Kind: n words out, in or both; words, bytes in or bytes out with their number behind; a word. -/
inductive Kind | out (n : Nat) | words (n : Nat) | both (n : Nat) | slice | bytes | made | word
open Kind in
def units (f : String) (L : Nat) : List (String × String × List Kind) :=
  let e (t g : String) := s!"@\"<fastp::p{f}::P{f} as fastp::words::{t}<{L}>>::{g}\""
  [("mul", e "Element" "mul", [out L, words L, words L]), ("sqr", e "Element" "sqr", [out L, words L]), ("add", e "Element" "add", [out L, words L, words L]),
   ("sub", e "Element" "sub", [out L, words L, words L]), ("set", e "Element" "set", [out L, words 9]), ("get", e "Element" "get", [out 9, words L]),
   ("canonical", e "Entry" "canonical", [out L, words L]), ("flip", q s!"words::flip::<fastp::p{f}::P{f}, {L}>", [out L, words L, word]),
   ("scan", q s!"words::scan::<{L}>", [out L, slice, word, word]), ("check", q "words::check", [word, words 9, words 9]), ("store", q "words::store", [made, word, words 9, word]),
   ("four", q "machine::four", [words 9, word, word, word, word]), ("wadd", q "modulus::add", [out 9, words 9, words 9]), ("below", q "modulus::sub", [out 10, words 9, words 9]),
   ("range", q "modulus::in_range", [words 9, words 9]), ("reduce", q "modulus::reduce", [out 9, words 9, words 9]), ("load", q "modulus::from_bytes", [out 9, bytes, word]),
   ("wmul", q "modulus::mul", [out 9, words 9, words 9, words 10, word, word]), ("divsteps", q "modulus::divsteps", [out 4, word, word, both 1]),
   ("update0", q "modulus::update::<false>", [both 9, both 9, words 4, words 20, word, word, word]), ("update1", q "modulus::update::<true>", [both 9, both 9, words 4, words 20, word, word, word]),
   ("inverse", q "modulus::inverse", [out 9, words 9, words 40, word, word, word, word]), ("shift", q "curve::shift_right", [out 9, words 9, word]), ("zero", q "curve::is_zero", [words 9])]

/-- As Rust.uses -/
def uses : List Kind → List Code → Code
  | .word :: l, _ :: r => uses l r
  | x :: l, a :: o :: r => let n := r.headD .stop
    .seq (flat ".use" ([a, o] ++ match x with | .out m | .both m => [k (8 * m), k 1] | .words m => [k (8 * m), k 0] | .slice => [b64 .mul n (k 8), k 0] | .made => [n, k 1] | _ => [n, k 0])) (uses l r)
  | _, _ => .unset
def places : List Kind → List Code → List Code
  | .word :: l, a :: r => a :: places l r
  | .bytes :: l, a :: o :: n :: r => .ite n (at' a o) B :: places l (n :: r)
  | _ :: l, a :: o :: r => at' a o :: places l r
  | _, _ => []

/-- Bytes that hold nothing yet, in a fresh memory: to read them is to be stuck. -/
def bare : String × Func := (".bare", ⟨3, 5, seqs [.set 3 (b64 .shl (.load 8 W) (k 32)), .store 8 W (b64 .add (.load 8 W) (k 1)), .set 4 (.load 8 (cell (k 2))), .store 8 (cell (k 2)) (b64 .add (.get 4) (.get 2)),
  .store 8 (flat ".entry" [.get 3]) (b64 .or (b64 .shl (.get 4) (k 32)) (b64 .or (b64 .shl (.get 2) (k 2)) (k 1))), .store 8 (second (flat ".entry" [.get 3])) (k 8), .ret (.get 3)]⟩)

/-- The function has these parameters, writes only what is copied back, and gives one number at most, or nothing if something is copied back. -/
def fits (lowered : String) (g : String × List Kind) : Bool :=
  ((lowered.splitOn "\n").find? fun l => l.startsWith "define" && (tokens l).contains g.1).any fun l =>
    let t := type {} 9 (toType 99 (tokens l).tail)
    let ps := (group t.2.tail.tail).1
    (if g.2.any (· matches .out _ | .both _ | .made) then t.1 == .void else (t.1 == .void || t.1 matches .int _) && t.1.bits ≤ 64) && ps.length == g.2.length && (ps.zip g.2).all fun
      | (p, .out n) => p.head? == some "ptr" && ["sret", "(", "[", toString (8 * n), "x", "i8", "]"].isPrefixOf (p.dropWhile (· != "sret"))
      | (p, .word) => [some "i64", some "i1"].contains p.head?
      | (p, .both n) => p.head? == some "ptr" && p.contains "noalias" && ["dereferenceable", "(", toString (8 * n), ")"].isPrefixOf (p.dropWhile (· != "dereferenceable"))
      | (p, .made) => p.head? == some "ptr" && p.contains "noalias"
      | (p, _) => p.head? == some "ptr" && p.contains "noalias" && p.contains "readonly"
/-- Also clear_registers, which is read as empty: it takes a word, has no store, load, branch or division, and calls only its assembly and clear_x18, which is of the same kind. -/
def fit (lowered f : String) (L : Nat) : Bool :=
  ([q "arch::clear_registers", q "arch::clear_x18"].flatMap fun g => (((lowered.splitOn "\n").map tokens).dropWhile fun t => !(t.head? == some "define" && t.contains g)).takeWhile (· != ["}"])).all (fun t => !["store", "load", "br", "switch", "select", "udiv", "urem", "sdiv", "srem"].any t.contains && (!t.contains "call" || t.contains "asm" || t.contains (q "arch::clear_x18"))) &&
  ((q "arch::clear_registers", [.word]) :: (units f L).map (·.2)).all (fits lowered)

/-- The function f on copies of its arguments, in a memory of its own. -/
def apart (n : Nat) (name f : String) (l : List Kind) (aliases := false) : List (String × Func) :=
  let p := l.length
  let size (x : Kind × Nat) : Code := match x.1 with | .out n | .words n | .both n => k (8 * n) | .slice => b64 .mul (.get (3 + x.2)) (k 8) | _ => .get (3 + x.2)
  let there (x : Kind × Nat) := flat "fastp_at" [.get (2 + p + x.2)]
  let born (x : Kind × Nat) := Code.set (2 + p + x.2) (flat "fastp_born" [size x, k (if x.1 matches .bytes | .made then 1 else 0)])
  let before (x : Kind × Nat) : List Code := match x.1 with
    | .word => [] | .out _ => [born x] | .made => [.set (2 + p + x.2) (flat ".bare" [size x])] | _ => [born x, .copy false (there x) (.get (2 + x.2)) (size x)]
  let after (x : Kind × Nat) : List Code := match x.1 with
    | .out _ | .made | .both _ => [.copy false (.get (2 + x.2)) (there x) (size x)] | _ => []
  let run := flat f (l.zipIdx.flatMap fun x => if x.1 matches .word then [.get (2 + x.2)] else [.get (2 + p + x.2), k 0])
  let back := l.zipIdx.flatMap after
  let alone := if !aliases then [] else (l.zipIdx.filter (·.1 matches .out _ | .made | .both _)).flatMap fun x => (l.zipIdx.filter fun y => y.2 != x.2 && !y.1 matches .word).map fun y => .apart (.get (2 + x.2)) (size x) (.get (2 + y.2)) (size y)
  let go := calls (name ++ "'") (.get p :: .get (p + 1) :: (List.range p).map .get)
  [(name ++ "'", ⟨2 + p, 2 + 2 * p, seqs (alone ++ fresh n ++ l.zipIdx.flatMap before ++ if back.isEmpty then [.ret run] else run :: back)⟩),
   (name, ⟨p, p + 2, .scope p (k (8 * (32 + room + 2048))) 8 (.scope (p + 1) (k 1024) 1 (if back.isEmpty then .ret go else go))⟩)]

/-- Barriers and the clearing of registers are read as empty, and without units show their arguments; the register of DIT holds was. -/
def views (us : List (String × String × List Kind)) (was : Nat) (caller f : String) : Option (List Code → Code) :=
  let asm (text how : String) := s!"\"{text}\"\"{how}~\{cc},~\{memory}\""
  if [q "arch::clear_registers", asm "dsb nsh\\0Aisb" "", asm ".inst 0xd50330ff" "", asm "msr s3_3_c4_c2_5, ${0}" "r,"].contains f then some fun l => seqs ((if us.isEmpty then l.map (b64 .div · (k 3)) else []) ++ [.unset])
  else if f == asm "mrs ${0}, s3_3_c4_c2_5\\0A.inst 0xd503415f" "=&r," then some fun _ => .store 8 (cell (k 3)) (k was)
  else if f == "@llvm.expect.i1" then some (·.headD .stop)
  else if let some g := us.find? (·.2.1 == f) then some fun l => .seq (uses g.2.2 l) <| calls (if ["flip", "load"].contains g.1 then g.1 ++ " a copy" else g.1) (places g.2.2 l)
  else if ["arch::adc", "other::adc", "arch::sbb", "other::sbb"].any (q · == f) || f == "@.together" || empty.contains f then Rust.views "" "" "" true caller f
  else none

/-- The turn that the dispatch of a function takes for pc = i. -/
def turnOf (pc i : Nat) : Code → Code
  | c@(.ite (.bin .lt _ (.get x) (.num m)) a b) => if x == pc then (if i < m then turnOf pc i a else turnOf pc i b) else c
  | c => c
/-- A turn ends by setting pc. -/
def jumps (pc : Nat) (to : Nat → Code) : Code → Code
  | .seq a b => .seq a (jumps pc to b)
  | .ite c a b => .ite c (jumps pc to a) (jumps pc to b)
  | c@(.set x (.num i)) => if x == pc then to i else c
  | c => c
/-- The same function, with the turns from h up to a jump to x as a loop of their own, which turn d may end.  Turn t is put where it is jumped to. -/
def renest (F : Func) (h x t d : Nat) : Func :=
  let (pc, flag) := (F.params, F.vars)
  match F.body with
  | .seq keep (.seq copies (.seq start (.loop C .unset))) =>
    let through (to : Nat → Code) := jumps pc fun i => if i == t then jumps pc to (turnOf pc t C) else to i
    let inner := through (fun i => if [h, x, d].contains i then .seq (.set flag (k ([h, x, d].idxOf i))) .brk else .set pc (k i)) C
    let last := through (fun i => if i == h then .unset else if i == x then .brk else .stop) (turnOf pc d C)
    ⟨F.params, F.vars + 1, seqs [keep, copies, start, .loop (.seq (.loop inner .unset) (.ite (b64 .shr (.get flag) (k 1)) last (.ite (.get flag) .brk .unset))) (.set pc (k h)), .set pc (k x), .loop C .unset]⟩
  | _ => F

/-- As Rust.program, without a machine outside; nest: the turns for renest in inverse. -/
def program (lowered _arch f : String) (L : Nat) (nest : Nat × Nat × Nat × Nat) (was : Nat) (heads : List (String × String)) (driver : Nat → String) (us := units f L) (junk := 0) (aliases := false) : Program :=
  let seen := blind lowered (us.map (·.2.1))
  let (P, n, _) := Llvm.read seen 0 (views us was) false junk aliases
  let D := inC heads (driver n)
  let args := .get 3 :: k 0 :: [4, 5, 6, 7, 8].map Code.get
  if !(placed D && fit lowered f L) then ⟨[], []⟩ else
  ⟨P.funcs.take helpers ++ carries ++ bare :: us.flatMap (fun g => apart n g.1 g.2.1 g.2.2 aliases) ++
    [("flip a copy", ⟨3, 4, andThen (if aliases then .apart (.get 0) (k (8 * L)) (.get 1) (k (8 * L)) else .unset) <| .scope 3 (k (8 * L)) 8 (.seq (.copy false (.get 3) (.get 1) (k (8 * L))) (calls "flip" [.get 0, .get 3, .get 2]))⟩),
     ("load a copy", ⟨3, 5, andThen (if aliases then .apart (.get 0) (k 72) (.get 1) (.get 2) else .unset) <| .scope 3 (.get 2) 1 (.seq (upto 4 (.get 2) (.store 1 (.step 1 (u 64) (.get 3) (.get 4)) (.load 1 (.step 1 (u 64) (.get 1) (.get 4))))) (calls "load" [.get 0, .get 3, .get 2]))⟩), ("fastp_bytes", ⟨3, 3, .ret (flat "fastp_at" [.get 2])⟩), ("fastp_rust", ⟨9, 9, .ret (.ite (.get 2) (flat "@call66" args) (flat "@call48" args))⟩)] ++ D.funcs ++
    (P.funcs.drop helpers).map fun g => if g.1 == q "modulus::inverse" then (g.1, renest g.2 nest.1 nest.2.1 nest.2.2.1 nest.2.2.2) else g, P.data ++ D.data.drop 2⟩

/-- The variables that simple code reads -/
def reads : Code → Option (List Nat)
  | .num _ | .unset => some []
  | .get x => some [x]
  | .set _ a | .call (.fn ".end") a | .call (.fn ".leave") a => reads a
  | .nil => some []
  | .arg a b => do pure ((← reads a) ++ (← reads b))
  | .bin _ _ a b | .step _ _ a b | .store _ a b => do pure ((← reads a) ++ (← reads b))
  | _ => none
/-- The value in the variables l is only moved, and then returned. -/
def returned : Nat → List Nat → List Code → Bool
  | n + 1, l, .seq a b :: r => returned n l (a :: b :: r)
  | n + 1, l, .set x (.get y) :: r => returned n (if l.contains y then x :: l else l.filter (· != x)) r
  | _, l, .ret (.get y) :: _ => l.contains y
  | n + 1, l, a :: r => (reads a).any (·.all (!l.contains ·)) && returned n (match a with | .set x _ => l.filter (· != x) | _ => l) r
  | _, _, _ => false
/-- What is told is kept in W[25], as 2 or 1.  To be told again shows W[26], a secret word. -/
def tell : Code := .seq (.ite (.load 8 (cell (k 25))) (b64 .div (.load 8 (cell (k 26))) (k 3)) .unset)
  (.ite (b64 .and (calls "fastp_told" []) (k 1)) (.seq (.store 8 (cell (k 25)) (k 2)) (k 1)) (.seq (.store 8 (cell (k 25)) (k 1)) (k 0)))
/-- For the statements on time: whether the checks of a run passed, which steps returns, is told from outside if the run ends in END 1 and is not END 1 alone; other runs show their
comparison.  A carry is taken without a comparison. -/
def telling (rest : List Code) : Code → Code
  | .seq a@(.set x (.bin .xor _ _ (.num 0xffffffffffffffff))) (.seq b@(.set y (.bin .and _ (.get x') (.num 1))) (.seq c@(.set z e@(.bin .eq _ (.get y') (.num 0))) r@(.seq (.set _ n@(.bin .eq _ (.bin .xor _ (.get _) (.num 1)) (.num 0))) _))) =>
    .seq a (.seq b (.seq (if x == x' && y == y' && returned 99 [z] (r :: rest) then .set z (.ite (.ite n (b64 .xor (.load 8 (at' (.get 2) (.get 3))) (k 256)) (k 0)) tell e) else c) r))
  | .seq a b => .seq (telling (b :: rest) a) (telling rest b)
  | .ite c a b => .ite c (telling rest a) (telling rest b)
  | .loop a b => .loop (telling [] a) b
  | c => c
def carrying : Code → Code
  | .set x (.bin o t@⟨128, _, _⟩ a (.bin .ne _ c (.num 0))) => .set x (.bin o t a (b64 .shr (b64 .add c (k 255)) (k 8)))      -- only the intrinsics, whose carry is a byte
  | .seq a b => .seq (carrying a) (carrying b)
  | .loop a b => .loop (carrying a) b
  | c => c
def tellings : Code → Nat
  | .set _ (.ite _ c _) => (c == tell).toNat
  | .seq a b | .ite _ a b | .loop a b => tellings a + tellings b
  | _ => 0
/-- steps is told at one place, or is stuck. -/
def timed (P : Program) : Program := ⟨P.funcs.map fun g =>
  if [q "words::steps::<fastp::p384::P384, 6>", q "words::steps::<fastp::p521::P521, 9>"].contains g.1 then
    let c := telling [] g.2.body; (g.1, { g.2 with body := if tellings c == 1 then c else .stop }) else if [q "arch::adc", q "arch::sbb"].contains g.1 then (g.1, { g.2 with body := carrying g.2.body }) else g, P.data⟩

/-- The caller shows the secret word, the first of d, unless what was told is the status that the call returns. -/
def counting (driver : String) : String :=
  (driver.replace "  int status = " "  W[25] = 0, W[26] = in[0];\n  int status = ").replace "  return status;" "  if (W[25]) if (W[25] + (uint64_t)status != 2) W[27] = W[26] / 3;\n  return status;"

/-- The same program with a machine that only clears T3. -/
def idle (P : Program) : Program := { P with funcs := P.funcs.map fun g => if g.1.startsWith "@\"fastp::words::run::" then
  (g.1, ⟨15, 15, .seq (.fill (at' (.get 5) (b64 .add (.get 6) (k (8 * slot 20)))) (k 0) (k 72)) (.ret (k 1))⟩) else g }

/-- The table lookups of pick become calls of fetch (a search).  first: where the public tables begin. -/
def tidy (L first : Nat) (fetch : Nat → Nat) (g : Isa.Fn) : Isa.Fn := Id.run do
  let mut place : Array Nat := Array.range g.nIn
  let mut (next, out) := (g.nIn, #[])
  let mut index : Std.HashMap Nat (Nat × Nat) := {}
  let mut seen : Std.HashMap (Nat × Nat) Nat := {}
  for s in g.body do
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    let t : Isa.Stmt := match s with
      | .op o a b c => .op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f (l.map move) k
      | .assert a => .assert (move a)
    if let .cat [⟨.n w, lo, _⟩] := t then index := index.insert next (w, lo)
    if let .sel (.n x) l@(.n i :: _) := t then if let some (w, lo) := index[x]? then
      let j := (i - first) % (2 * L)
      if !seen.contains (x, i - j) then
        out := out ++ #[.cat [⟨.n w, lo - 1, 15⟩], .app (fetch l.length) ((List.range' (i - j) (2 * L * l.length)).map .n ++ [.n next]) (2 * L)]
        seen := seen.insert (x, i - j) (next + 1); next := next + 1 + 2 * L
      place := place.push (seen[(x, i - j)]! + j); continue
    out := out.push t
    place := place ++ Array.range' next s.width
    next := next + s.width
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩

/-- Words that are made of the bytes of the seed, at the inputs from s on, become results of load (a search). -/
def seeds (z : Aids) (s : Nat) (g : Isa.Fn) : Isa.Fn := Id.run do
  let mut place : Array Nat := Array.range g.nIn
  let mut out := ((Array.range 32).map fun j => Isa.Stmt.cat [⟨.n (s + j / 8), 8 * (j % 8), 8⟩]).push (.app (z.load + 32) ((List.range' g.nIn 32).map .n) 9)
  let mut next := g.nIn + 41
  for t in g.body do
    let move : Isa.Atom → Isa.Atom := fun | .n i => .n place[i]! | a => a
    if let .cat (⟨.n i, 56, 8⟩ :: _) := t then if s ≤ i && i < s + 4 then place := place.push (g.nIn + 35 - (i - s)); continue
    out := out.push <| match t with
      | .op o a b c => .op o (move a) (move b) (move c)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f (l.map move) k
      | .assert a => .assert (move a)
    place := place ++ Array.range' next t.width
    next := next + t.width
  return ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | a => a⟩

def along (P : Program) (D : Dump) (T : Word.Table) (jobs : List Job) (z : Aids) (tidy : Isa.Fn → Isa.Fn) (more : Nat → Bool) (a length : Nat) (π : List Bool) : Option Isa.Fn := do
  let g ← eitherWay P (jobs.map (·.sum)) (entry D a length) (cellsOf (outBytes D.form.size a)) (settledAt D a (min length D.form.size) π) π
  let h := polish z (tidy (bif a == 1 || a == 5 then seeds z 45 g else g))
  guard (Word.sameFn (Word.pickTable (fun i => [z.failed, z.status, z.byte, z.table, z.mark, z.load].contains i || (a == 1 || a == 5) && i == z.load + 32 || more i) T 0) 1 g h && Text.calls T h)
  pure h

def callOk (P : Program) (D : Dump) (T : Word.Table) (jobs : List Job) (le : Nat → Nat → Bool) (ms : Array (List Lane)) (z : Aids) (tidy : Isa.Fn → Isa.Fn) (more : Nat → Bool) (a length : Nat) : Bool :=
  let n := min length D.form.size
  let fs := (Expect.paths (Expect.api unit D.consts a n)).map fun π => (π, along P D T jobs z tidy more a length π)
  a < 6 && unitsOk P T jobs && fs.all (·.2.isSome) && D.apiOk a n (Text.given D a n) le (fun π => (((fs.lookup π).join).getD default, (ms.getD · []))) true

/-! ## prepare_key and prepare_peer -/

section
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {α δ : Type} (K : Consts) (S : Sig α δ)
def onPoint (i : Nat) : Sig α δ := with' S [(10, load S K 3), (11, load S K 4), (13, S.num K.b), (12, seeded S (i != 0))]
def testsTree (t : Nat) : RTree δ :=
  .ret (if t = 3 then offNeeds (onPoint K S 0) else []) (([3, 4].map (fun h => f S "below" [load S K h, S.num K.p]) ++ [isZero S (S.get (off (onPoint K S 0)))]).take t)
def madeTree (i : Nat) : RTree δ :=
  let w := writer (onPoint K S i) K i
  .ret (needs w) (vals w ++ if i = 0 then [3, 4].flatMap fun h => (List.range K.size).map (S.call "items" · [S.inp h]) else (List.range 32).map (S.call "items" · [S.inp 5]))
end

/-- T3, the entries, and the bytes of the point that a key keeps or of the seed that a peer keeps. -/
def madeWant (D : Dump) (i : Nat) : List Arg :=
  entriesWant D i ++ (List.range (if i = 0 then 2 * D.form.size else 32)).map fun j => .bits (9 + Seam.words D i + j / 8) (8 * (j % 8)) 8
def given (D : Dump) (i : Nat) : List Given := Prep.pointGiven D ++ Dump.bytesGiven (Prep.seedAt D i) 5 32

def prepOk (P : Program) (D : Dump) (T : Word.Table) (jobs : List Job) (le : Nat → Nat → Bool) (ms : Array (List Lane)) (z : Aids) (zero i : Nat) : Bool :=
  let n := Seam.words D i
  (i == 0 || i == 3) && unitsOk P T jobs && Prep.paths.all fun π => (pathFn (pathEnv P rules (jobs.map (·.sum)) (Prep.entry D i) π) (Prep.entry D i) 1000000).any fun g' =>
    let g := bif i == 0 then g' else marks z (seeds z (Prep.seedAt D i) g')
    let first := firstOf g π.length
    let t3 := (g.body.findSome? fun | .app f l _ => if f == zero then some l else none | _ => none).getD []
    Word.sameFn (Word.pickTable [z.mark, z.load + 32].contains T 0) 1 g' g && Text.calls T g && g.outs.length == π.length + n + 19 && g.outs.drop (π.length + n + 17) == (if π.all id then [.c 1, .c 0] else [.c 0, .c 1]) &&
    first.outs.all (·.lt (first.nIn + (first.body.map (·.width)).sum)) && netCheck le (ms.getD · []) rawBase (given D i) first (testsWant π.length) noNeed (testsTree D.consts · π.length) &&
    (!π.all id || t3.length == 9 && netCheck le (ms.getD · []) rawBase (given D i) { g with outs := t3 ++ g.outs.drop 3 } (madeWant D i) noNeed (madeTree D.consts · i))

end NistP.Small.Port
