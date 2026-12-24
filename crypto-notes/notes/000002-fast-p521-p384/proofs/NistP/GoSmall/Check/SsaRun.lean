import NistP.GoSmall.Check.SsaMemory
/-!
# Go that is run on public numbers (part of the statements)

A step runs one instruction.  The calls of primitives are the result; a condition on an opaque value makes a fork.
-/
namespace NistP.GoSmall.Trace.Ssa
open Isa.Sym

/-- Functions without text: of the language, of the standard library, and for the drivers. -/
inductive Known where
  | len | copy | clear | append | min | max | error | clone | repeat | bitLen | lazy | hook | pin | unpin | dit | waits
  | input | inputTable | cast | foreign | unknown | eleven | whole | turn | more | frozen | watched | secretFrom | pinnedFrom | secretAs | mode | blank | given | calm | original | lent | back | same | many | held
  deriving DecidableEq, Repr, Inhabited

def known : List (String × Known) :=
  [("go:len", .len), ("go:copy", .copy), ("go:clear", .clear), ("go:append", .append), ("go:min", .min), ("go:max", .max),
   ("go:errors.New", .error), ("go:bytes.Clone", .clone), ("go:bytes.Repeat", .repeat), ("go:math/bits.Len", .bitLen),
   ("procPin", .pin), ("procUnpin", .unpin), ("dit", .dit), ("waits", .waits), ("input", .input), ("inputTable", .inputTable), ("cast", .cast),
   ("foreign", .foreign), ("unknown", .unknown), ("eleven", .eleven), ("whole", .whole), ("turn", .turn), ("more", .more), ("frozen", .frozen),
   ("watched", .watched), ("secretFrom", .secretFrom), ("pinnedFrom", .pinnedFrom), ("secretAs", .secretAs), ("mode", .mode), ("blank", .blank), ("given", .given), ("calm", .calm), ("original", .original), ("lent", .lent), ("back", .back), ("same", .same), ("many", .many), ("held", .held), ("lazy", .lazy), ("hook", .hook)]

/-- A function of the drivers whose name begins so is run once: it makes a constant, the object of a pool, or a constant by the package's code. -/
inductive Once where
  | no | constant | pooled | made
  deriving DecidableEq, Repr, Inhabited

structure Fn where
  name : String
  arity : Nat
  blocks : Trie (List I)
  prim : Option Prim
  known : Option Known
  once : Once
  table : Option String      -- the cells that it fills and returns are a table from then on
  kept : Bool                -- the key keeps what it returns
  opens : Bool               -- what it returns is public, and has to be returned or encoded
  deriving Inhabited

structure Linked where
  funcs : Trie Fn
  views : Trie View
  methods : Trie Nat
  late : List Nat      -- the fields of a private key that are set at their first use
  whole : Bool

/-- The fields by which a call names a structure. -/
def shown : List (String × List String) :=
  [("modulus", ["m"]), ("curve", []), ("PublicKey", ["c", "q"]), ("generator", []), ("shape", ["columns", "teeth", "count"]),
   ("format", ["at"]), ("pairing", ["planes"]), ("pairs", ["w"]), ("trioFormat", ["limbs"]), ("trioSpace", ["aside", "planes"])]

def begins (a b : String) : Bool := a.toList.isPrefixOf b.toList
def link (prims : List (String × Prim)) (whole : Bool) (P : Package) : Linked where
  funcs := .ofList (P.funcs.map fun f =>
    { name := f.name, arity := f.arity, blocks := .ofList f.blocks
      prim := if f.blocks.isEmpty then prims.lookup f.name else none, known := if f.blocks.isEmpty then known.lookup f.name else none
      once := if f.arity != 0 then .no else if begins "the_" f.name then .constant else if begins "pooled_" f.name then .pooled else if begins "made_" f.name then .made else .no
      table := if ".table".toList.isSuffixOf f.name.toList && f.name != "curve.table" then some (f.name ++ " done") else none
      kept := f.name == "PrivateKey.makePoint", opens := f.name == "PrivateKey.sign" })
  views := .ofList (P.structs.map fun t =>
    { shown := (shown.lookup t.1).map (·.map t.2.idxOf), made := ["modulus", "curve", "shape", "format", "pairing", "trioFormat"].contains t.1
      kept := if t.1 == "generator" then ["h"].map t.2.idxOf else [] })
  methods := P.methods.foldl (fun m x => m.set (64 * x.1 + x.2.1) x.2.2) .nil
  late := ["q", "key", "made"].map ((P.structs.lookup "PrivateKey").getD []).idxOf
  whole := whole

def int (i : Int) : M V := if -2 ^ 63 ≤ i ∧ i < 2 ^ 63 then pure (.int i) else fail "range"
def Op.name : Op → String
  | .eq => "==" | .ne => "!=" | .and => "&" | .or => "|" | .xor => "^" | .shr => ">>" | .shl => "<<" | .add => "+" | _ => ""
def isNil : V → Option Bool
  | .nil => true
  | .ref .. | .slice .. | .func .. | .iface .. | .cells .. => false
  | _ => none
def equal (o : Op) (b : Bool) : M V := match o with | .eq => pure (.bool b) | .ne => pure (.bool !b) | _ => fail "operator"
def Op.onInt (o : Op) (a b : Int) : M V :=
  let bits (f : Nat → Nat → Nat) := if 0 ≤ a ∧ 0 ≤ b then int (f a.toNat b.toNat) else fail "sign"
  match o with
  | .add => int (a + b) | .sub => int (a - b) | .mul => int (a * b)
  | .div => if b = 0 then fail "zero" else int (a.tdiv b) | .mod => if b = 0 then fail "zero" else int (a.tmod b)
  | .and => if a < 0 ∧ 0 ≤ b then int ((a % 2 ^ 64).toNat &&& b.toNat : Nat) else bits (· &&& ·) | .or => bits (· ||| ·) | .xor => bits (· ^^^ ·) | .andNot => bits fun x y => x ^^^ (x &&& y)
  | .shl => if b < 64 then bits (· <<< ·) else fail "shift" | .shr => bits (· >>> ·)
  | .eq => pure (.bool (a == b)) | .ne => pure (.bool (a != b)) | .lt => pure (.bool (a < b))
  | .le => pure (.bool (a ≤ b)) | .gt => pure (.bool (a > b)) | .ge => pure (.bool (a ≥ b))
def number : V → Option Arg
  | .dat h => some (.dat h) | .const n => some (.const n) | .int (.ofNat n) => some (.int n) | _ => none
/-- `shown` is how a call shows the second operand. -/
def operate (o : Op) (w : Nat) (shown : V) : V → V → M V
  | .int a, .int b => o.onInt a b
  | .int a, .const b => if o == .shl || o == .shr then o.onInt a b else fail "operator"
  | .const a, .const b | .const a, .int (.ofNat b) => if o == .xor then pure (.const (a ^^^ b)) else if o == .shr then pure (.const (a >>> b))
      else if o == .add && w > 0 then pure (.const ((a + b) % 2 ^ w)) else if o == .lt then pure (.bool (a < b)) else equal o (a == b)
  | .bool a, .bool b => equal o (a == b)
  | .ref l p, .ref k q => do need (l == k || l % far != k % far) "pool"; equal o (l == k && p == q)
  | .int (.ofNat a), .dat h => do need (o == .eq || o == .ne) "operator"; .dat <$> datum o.name [.dat h, .int a]
  | .iface 0 (.int a), .iface 0 (.int b) => equal o (a == b)      -- curves of the standard library
  | .iface 0 (.bool _), .iface 0 (.int _) => equal o false         -- errors, of which the second has a number
  | a, .nil => do equal o (← some' (isNil a) "nil")
  | a, _ => do
    need (o.name != "" && (o != .add && o != .shl || w == 64)) "operator"
    .dat <$> datum o.name [← some' (number a) "operand", ← some' (number shown) "operand"]

def load (views : Trie View) (regs : Trie V) : V → M V
  | .cell u a _ => do pure (.held u a (← get).time)
  | .word (.dat h) i => .dat <$> datum "byte" [.dat h, .int i]
  | .word (.ref l q) i => do let .dat h ← fetch l q | fail "word"
                             .dat <$> datum "word" [.dat h, .int i]
  | p => do
    let v ← match p with
      | .ref l q => fetch l q
      | .own r q => some' ((regs.get r).bind (·.at q)) "load"
      | .slice l q o k _ => do pure (.array (.list (← elements l q o k)))      -- a slice that was converted to an array
      | _ => fail "load"
    need (v.movable views (← get)) "copy"; pure v
def limb (c i x : Nat) : Nat := c - c / 2 ^ (64 * i) % 2 ^ 64 * 2 ^ (64 * i) + x * 2 ^ (64 * i)
def store (regs : Trie V) : V → V → M (Trie V)
  | .cell u a _, .held u' b t => do      -- what was loaded is still there
    let s ← get
    need (u == u' && (t == s.time || t + 1 == s.time && s.last.any fun x => x.2 ≤ b % far || b % far + u ≤ x.1)) "move"
    effect "copy" [.cells a u, .cells b u]; modify ({ · with last := some (a % far, a % far + u) }); pure regs
  | .word (.ref l q) i, .const x => do let .const c ← fetch l q | fail "word"
                                       write l q (.const (limb c i x)); pure regs
  | .word (.own r q) i, .const x => do
    let old ← some' (regs.get r) "store"
    let some (.const c) := old.at q | fail "word"
    pure (regs.set r (← some' ((V.const (limb c i x)).put q old) "store"))
  | .ref l q, v => do need v.free "store"; write l q v; pure regs
  | .own r q, v => do need v.free "store"; pure (regs.set r (← some' ((regs.get r).bind (v.put q)) "store"))
  | _, _ => fail "store"

def within (c : Bool) (v : V) : M V := if c then pure v else fail "bounds"
def index (regs : Trie V) (i : Nat) (e : Elems) (n : Nat) : V → M V
  | .slice l q o k _ => within (i < k) (.ref l (q ++ [o + i]))
  | .cells u a k _ => within (i < k) (.cell u (a + i * u) (a + k * u))
  | .cell u a stop => within (i < u && 1 < u) (.cell 1 (a + i) stop)
  | .table h o k => within (i < k) (.table h (o + i) (k - i))
  | .dat h => pure (.word (.dat h) i)
  | p => match e, p with
    | .plain, .ref l q => within (i < n) (.ref l (q ++ [i]))
    | .plain, .own r q => within (i < n) (.own r (q ++ [i]))
    | .words, p => within (i < 9) (.word p i)
    | .cells, p => do
      let .block u a k ← (match p with | .ref l q => fetch l q | .own r q => some' ((regs.get r).bind (·.at q)) "load" | _ => fail "index") | fail "index"
      within (i < k) (.cell u (a + i * u) (a + k * u))
    | _, _ => fail "index"
def cut (e : Elems) (n : Nat) (lo hi max : Option V) (x : V) : M V := do
  if let .dat h := x then
    need max.isNone "slice"
    let j ← match hi with | some j => pure j | none => .dat <$> datum "len" [.dat h]
    return .dat (← datum "cut" [.dat h, ← some' (number (lo.getD (.int 0))) "slice", ← some' (number j) "slice"])
  if let (.slice l [] 0 k c, some (.dat j)) := (x, hi) then      -- a slice of unknown length: opaque, and the object is not used again
    let (0, old) ← place l | fail "slice"
    need (lo.isNone && max.isNone && k == c) "slice"
    let h ← datum "bytes" (.items k :: (← (← elements l [] 0 k).mapM fun v => some' (number v) "slice"))
    modify fun s => { s with heap := s.heap.set l (2, old) }
    return .dat (← datum "cut" [.dat h, .int 0, .dat j])
  let ends (len cap : Nat) : M (Nat × Nat × Nat) := do
    let (i, j, k) := (← nat (lo.getD (.int 0)), ← nat (hi.getD (.int len)), ← nat (max.getD (.int cap)))
    need (i ≤ j && j ≤ k && k ≤ cap) "bounds"; pure (i, j - i, k - i)
  let cells (u a len cap : Nat) : M V := do room a (a + cap * u); let (i, j, k) ← ends len cap; pure (.cells u (a + i * u) j k)
  match x, e with
  | .slice l q o len cap, _ => do let (i, j, k) ← ends len cap; pure (.slice l q (o + i) j k)
  | .cells u a len cap, _ => cells u a len cap
  | .table h o len, _ => do let (i, j, _) ← ends len len; pure (.table h (o + i) j)
  | .ref l q, .plain => do object l; let (i, j, k) ← ends n n; pure (.slice l q i j k)
  | .ref l q, .cells => do let .block u a k ← fetch l q | fail "slice"
                           cells u a k k
  | _, _ => fail "slice"
def convert (src dst : Nat) : V → M V
  | .int (.ofNat a) => if dst == 0 then pure (.int a) else pure (.const (a % 2 ^ dst))
  | .const a => if dst == 0 then int a else pure (.const (a % 2 ^ dst))
  | .dat h => if 0 < src && dst == 64 then .dat <$> datum "uint64" [.dat h] else if src == 64 && dst == 8 then .dat <$> datum "uint8" [.dat h] else fail "conversion"
  | _ => fail "conversion"
/-- A new slice that is the whole of its object. -/
def listed (l : List V) : M V := do let a ← alloc (.array (.list l)); object a; pure (.slice a [] 0 l.length l.length)
def roomy (l : List V) : M V := do let v ← listed l; note fun n => { n with roomy := v.refs ++ n.roomy }; pure v
def items : V → M (List V)
  | .nil => pure []
  | .slice l q o k _ => do
    let (e, s) := (← elements l q o k, ← get)
    need (s.notes.hooked && s.notes.dit || !(V.list e).secret s s.notes.guarded) "not pinned"; pure e
  | _ => fail "slice"
def bare : V → V
  | .iface _ v => v
  | v => v

/-- A slice that is returned or frozen is the whole of its object. -/
def results : List V → M Unit
  | [] => pure ()
  | .slice l q o k c :: r => do
    let (0, .array e) ← place l | fail "result in a pool"
    need (q.isEmpty && o == 0 && k == c && e.length == k && (!(← get).notes.roomy.contains l || e.toList.all (· matches .table ..))) "part of an object"
    results r
  | _ :: r => results r

def builtIn (P : Linked) : Known → List V → M V
  | .min, [.int a, .int b] => pure (.int (min a b)) | .max, [.int a, .int b] => pure (.int (max a b))
  | .len, [.nil] => pure (.int 0)
  | .len, [.slice _ _ _ k _] | .len, [.cells _ _ k _] | .len, [.table _ _ k] => pure (.int k)
  | .len, [.dat h] => .dat <$> datum "len" [.dat h]
  | .bitLen, [.const a] => pure (.int (if a = 0 then 0 else a.log2 + 1))
  | .repeat, [x, .int (.ofNat n)] => do roomy (List.replicate n (← items x)).flatten
  | .append, [x, y] => do      -- whether Go uses the room behind x is open, so x is not used again
    let e := (← items x) ++ (← items y)
    need (!e.isEmpty) "append"
    let v ← roomy e
    if let .slice l q o k c := x then
      let (kind, old) ← place l
      need (kind == 0 && q.isEmpty && o == 0 && k == c && (← get).notes.objects.contains l) "append"
      modify fun s => { s with heap := s.heap.set l (2, old) }
    pure v
  | .clear, [.cells u a k _] => do effect "clear" [.cells a (k * u)]; pure .done
  | .clear, [t@(.table ..)] => do
    let x@(_, .cells _ a k _, _) ← some' ((← get).notes.lent.find? (·.2.2 == t)) "clear" | fail "clear"
    modify (·.reopen x); effect "clear" [.cells a k]; pure .done
  | .clear, [.slice l q o k _] => do
    need ((← elements l q o k).all (· matches .const _ | .dat _)) "clear"; fill l q o (.replicate k (.const 0)); pure .done
  | .copy, [.cells u a k _, .cells u' b j _] => do need (u == u') "copy"; effect "copy" [.cells a (min k j * u), .cells b (min k j * u)]; pure (.int (min k j))
  | .copy, [.slice l q o k _, y] => do let e := (← items y).take k; fill l q o e; pure (.int e.length)
  | .clone, [.dat h] => pure (.dat h)
  | .clone, [x@(.slice l q o k _)] => do      -- a public key that is kept is public
    if (← get).notes.mode == 2 && (← place l).1 == 1 then listed (← elements l q o k) else listed (← items x)
  | .lazy, [.ref l _, .bool begin] => do      -- what has been set is constant
    let (_, key) ← place l
    note fun n => { n with lazy := if begin then (l, if n.mode == 2 then P.late else []) :: n.lazy else n.lazy.tail, todo := if begin then [] else key.refs }; pure .done
  | .hook, [.bool begin] => do let n := (← get).notes; need (n.pinned && n.hooked != begin) "hook"; note ({ · with hooked := begin }); pure .done
  | .error, _ => pure (.iface 0 (.bool true))
  -- the two alternate, under DIT, with no pool and no stand-in that calls waits between them
  | .pin, [] => do need (!(← get).notes.pinned && (← get).notes.dit) "pinned"; note ({ · with pinned := true }); pure .unknown
  | .unpin, [] => do need ((← get).notes.pinned && !(← get).notes.hooked) "pinned"; note ({ · with pinned := false }); pure .done
  | .dit, [.bool b] => do need (!(← get).notes.pinned) "pinned"; note ({ · with dit := b }); pure .done
  | .waits, [] => do need (!(← get).notes.pinned) "pinned"; pure .done
  -- for the text that gives the constants and the inputs
  | .input, [.int (.ofNat h)] => pure (.dat h) | .inputTable, [.int (.ofNat h), .int (.ofNat k)] => table h k
  | .cast, [v] => pure v | .foreign, [v] => pure (.iface 0 v) | .unknown, [] => pure .unknown | .eleven, l => pure (.array (.list l))
  | .whole, [] => pure (.bool P.whole)
  | .turn, [] => do let n := (← get).notes.turns; note ({ · with turns := n + 1 }); pure (.int n)
  | .frozen, [v] => do results [bare v]; need v.noCells "state"; note ({ · with todo := v.refs }); pure .done
  | .watched, [v] => do note fun n => { n with watched := v :: n.watched }; pure .done
  | .secretFrom, [.int (.ofNat h)] => do let g := (← get).source h; note fun n => { n with secrets := n.secrets ||| g }; pure .done
  | .pinnedFrom, [.int (.ofNat h)] => do let g := (← get).source h; note fun n => { n with guarded := n.guarded ||| g }; pure .done
  | .secretAs, [.dat h] => do let g := (← get).source h; note fun n => { n with secrets := n.secrets ||| g }; pure .done
  | .mode, [.int k] => do let old := (← get).notes.mode; note ({ · with mode := k }); pure (.int old)
  | .blank, [b, .bool mark] => do
    let e := V.list (← items b)
    if mark then note fun n => { n with blank := e :: n.blank }
    pure (.bool ((← get).notes.blank.contains e))
  | .given, [.slice l ..] => do note fun n => { n with objects := n.objects.erase l }; pure .done      -- the caller's or the library's
  | .many, [.int (.ofNat n)] => do note ({ · with most := n }); pure .done
  | .held, [v] => do let s ← get; need (s.notes.hooked && s.notes.dit || !v.secret s s.notes.guarded) "not pinned"; pure .done
  | .calm, [] => do note ({ · with calm := true }); pure .done
  | .original, [.iface _ (.ref l [])] => do need ((← get).notes.making == 1) "original"; note fun n => { n with originals := l :: n.originals }; pure .done
  | .same, [a, b] => do
    let (a, b) := (bare a, bare b)
    need (← if a matches .ref .. | .func .. || b matches .ref .. | .func .. then pure (a == b) else do pure ((← flat P.views a) == (← flat P.views b))) "not the same"
    pure .done
  | k, [.func f _, .int (.ofNat kept)] => do      -- lent, back
    modify fun s => (s.notes.lent.filter (·.1 == f)).foldl Mem.reopen s
    let s ← get
    let x ← some' (s.notes.pools.find? (·.f == f)) "pool"
    need ((k == .lent || k == .back) && !s.notes.pinned && x.out == (k == .back) && x.clean s) "pool"
    need (k == .back || s.inCells &&& s.notes.guarded == 0) "pool"      -- Go may give another object than that which has to be cleared
    let y := if k == .back then { x with out := false } else { x with out := true, turn := x.turn + 1, own := x.own.map fun y => (y.1, y.2.renew x) }
    note fun n => { n with pools := n.pools.map fun z => if z.f == f then y else z }
    if k == .lent then      -- pointers from earlier turns are dead, and others may have used it
      modify fun s => { s with heap := y.own.foldl (fun h z => h.set z.1 (4 + f, if s.notes.calm then ((h.get z.1).elim z.2 (·.2.renew x)) else z.2)) s.heap
                               notes := { s.notes with memo := s.notes.memo.map fun z => if z.1 == f then (f, z.2.renew x) else z } }
      unless s.notes.calm do effect "lent" [.cells (x.first + y.turn * far) (x.stop - x.first), .int kept]
    pure .done
  | _, _ => fail "built in"

/-- What is left to do when a function returns. -/
inductive After where
  | none
  | once (f making used : Nat) (kind : Once)
  | table (name : String) (used : Nat) (args : List V)
  | kept | opens
  deriving Repr

structure Frame where
  code : List I
  blocks : Trie (List I)
  regs : Trie V
  defers : List (V × List V) := []
  after : After := .none

structure S where
  now : Frame
  stack : List (Nat × Frame)      -- with the register for the result
  mem : Mem

inductive Next where
  | go (s : S) | ask (calls : List Call) (h : Nat) (yes no : S) | ret (calls : List Call) (v : List Arg) | more | stuck (why : String)

def O.val (regs : Trie V) : O → V
  | .c v => v
  | .r n => (regs.get n).getD .unknown
/-- A primitive is shown a literal as a number of type int, if it fits. -/
def O.shown (regs : Trie V) : O → V
  | .c (.const n) => if n < 2 ^ 63 then .int n else .const n
  | o => o.val regs

def S.run {α : Type} (s : S) (m : M α) (k : α → Mem → Next) : Next := match m s.mem with
  | .ok (a, t) => k a t
  | .error e => .stuck e
def S.put (s : S) (c : List I) (r : Nat) (m : M V) : Next :=
  s.run m fun v t => .go ⟨{ s.now with code := c, regs := s.now.regs.set r v }, s.stack, t⟩
def S.jump (s : S) (b : Nat) (moves : List (Nat × O)) (t : Mem) : S :=
  ⟨{ s.now with code := (s.now.blocks.get b).getD [], regs := moves.foldl (fun g m => g.set m.1 (m.2.val s.now.regs)) s.now.regs }, s.stack, t⟩

def runs (l : List (V × Int)) : Bool := l.all fun | (.cell 6 a stop, n) => a + 6 * n.toNat ≤ stop | _ => false
/-- scanThree takes a pointer into the first of four elements, and writes three words of each.  The units on words take runs of elements. -/
def rows : String → List V → Bool
  | "scanThree", .cell _ a stop :: _ :: .int (.ofNat limbs) :: _ => a + 3 * limbs + 3 ≤ stop
  | "scanThree", _ => false
  | "scan384", [_, _, _, .slice _ _ _ k c, .table ..] | "scan521", [_, _, _, .slice _ _ _ k c, .table ..] => k + 8 ≤ c      -- IFMA: eight digits a load
  | "mulWords", [d, a, b, .int n, .int k] => runs [(d, n), (a, n), (b, k)] | "sqrWords", [d, a, .int n] => runs [(d, n), (a, n)]
  | "addWords", [d, a, b, .int n] | "subWords", [d, a, b, .int n] => runs [(d, n), (a, n), (b, n)]
  | "doubleWords", [s, _] => runs [(s, 8)] | "stepsWords", [s, x, y, .int n] => runs [(s, 13), (x, n), (y, n)]
  | _, _ => true

def Mem.together (s : Mem) (f : String) (l : List V) : Bool :=      -- the pointers lie in the workspace of one pool
  !["mulWords", "sqrWords", "addWords", "subWords", "doubleWords", "stepsWords"].contains f ||
    s.notes.pools.any fun p => l.all fun | .cell _ a _ => p.first ≤ a % far && a % far < p.stop | _ => true

def S.call (P : Linked) (s : S) (c : List I) (r : Nat) (g : V) (args shown : List V) : Next :=
  match g with
  | .func f bound => match P.funcs.get f with
    | none => .stuck "function"
    | some F =>
      if !args.all (·.free) then .stuck "argument"
      else if let some k := F.known then
        if k == .more then .more else s.put (if k == .frozen || k == .lazy then .freeze :: c else c) r (builtIn P k args)
      else if let some p := F.prim then
        s.put c r (do need (rows F.name shown && (← get).together F.name shown) "rows"; emit P.views F.name shown p)
      else if let some v := if F.once == .no then none else s.mem.notes.memo.lookup f then s.put c r (pure v)
      else match F.blocks.get 0 with
        | none => .stuck ("not read: " ++ F.name)
        | some code =>
          let all := args ++ bound.toList
          let n := s.mem.notes
          if all.length != F.arity || F.once == .pooled && 4 ≤ n.making then .stuck "arguments" else
          let after := if F.once != .no then .once f n.making s.mem.used F.once else match F.table with | some t => .table t s.mem.used args | none => if F.kept then .kept else if F.opens then .opens else .none
          let making := match F.once with | .no => n.making | .constant => 1 | .pooled => 4 + f | .made => 0
          .go ⟨⟨code, F.blocks, .ofList all, [], after⟩, (r, { s.now with code := c }) :: s.stack,
            if F.once == .no then s.mem else { s.mem with notes := { n with making } }⟩
  | _ => .stuck "call"

def leave (P : Linked) (v : V) : After → M V
  | .none => pure v
  | .once f making used kind => do
    let s ← get
    let n := { s.notes with making, memo := (f, v) :: s.notes.memo, todo := if kind == Once.made then v.refs else [] }
    let own := s.notes.mine.filterMap fun l => (s.heap.get l).map (l, ·.2)
    need (kind != Once.pooled || n.pools.length < n.most) "pool"
    set { s with notes := if kind == Once.pooled then { n with pools := { f, own, first := used, stop := s.used } :: n.pools, mine := [] } else n }
    pure v
  | .opens => do
    if let .cons (.slice l q o k _) _ := v then (← elements l q o k).forM fun | .dat h => modify fun s => { s with sources := s.sources.set h 0, notes := { s.notes with opened := h :: s.notes.opened } } | _ => pure ()
    pure v
  | .kept => do results [v]; note ({ · with todo := v.refs }); pure v
  | .table name used args => do
    let .cells u a k _ := v | fail "table"
    let [_, t, x, y, _, secret] := args | fail "table"
    let s ← get
    let h ← match s.notes.woven.filter fun w => (w.1, w.2.1, w.2.2.1, 1) == (a, k, s.time, u) with
      | some w => pure w.2.2.2
      | none => datum name (← flat P.views (.list [.cells u a k k, x, y, secret]))
    if let some p := (← get).notes.pools.find? fun p => p.out && p.turn == a / far && p.first ≤ a % far && a % far < p.stop then
      need (t == v && u == 1) "table"
      modify fun s => { s.swap p.f v (.table h 0 k) with closed := (a % far, a % far + k, 0) :: s.closed, notes := { s.notes with lent := (p.f, v, .table h 0 k) :: s.notes.lent } }
      return ← table h k
    need (used ≤ a) "table"
    let (x, others) := (← get).rooms.partition fun x => x.1 ≤ a && a + k * u ≤ x.2.1
    need (!x.isEmpty) "table"
    modify fun s => { s with rooms := others, closed := x ++ s.closed }
    table h k

def finish (P : Linked) (v : V) : M (List Arg) := do
  let t ← get
  need ((t.rooms ++ t.closed).all (·.2.2 &&& t.notes.secrets == 0)) "secret in garbage"
  need (t.notes.pools.all (·.clean t)) "left behind"
  let seen (l : Nat) (h : Trie (Nat × V)) := (t.heap.get (l % far)).elim h fun x => h.set (l % far) (0, x.2)
  set { t with heap := (t.notes.watched.flatMap V.refs).foldr seen t.heap }      -- drawn bytes may lie in a pool
  need ((← flat P.views (.list t.notes.watched)).all (· matches .items _ | .const 0)) "left behind"
  set t
  let l ← flat P.views v
  need (t.notes.opened.all fun h => l.contains (.dat h)) "opened"
  l.forM fun | .tab h o k => do need (o == 0) "part of a table"; discard (table h k) | _ => pure ()
  pure l

def step (P : Linked) (s : S) : Next :=
  let g := s.now.regs
  let go (c : List I) (m : M Unit) := s.run m fun _ t => .go ⟨{ s.now with code := c }, s.stack, t⟩
  match s.now.code with
  | [] => .stuck "end of a block"
  | i :: c => match i with
    | .load r p => s.put c r (load P.views g (p.val g))
    | .store p v => s.run (store g (p.val g) (v.val g)) fun g t => .go ⟨{ s.now with code := c, regs := g }, s.stack, t⟩
    | .field r p k => s.put c r (match p.val g with | .ref l q => pure (.ref l (q ++ [k])) | .own x q => pure (.own x (q ++ [k])) | _ => fail "field")
    | .part r x k => s.put c r (some' (match x.val g with | v@(.cons ..) => v.nth k | v => v.part k) "part")
    | .index r p i e n => s.put c r (do index g (← nat (i.val g)) e n (p.val g))
    | .elem r x i => s.put c r (do let .array p := x.val g | fail "index"
                                   some' (p.nth (← nat (i.val g))) "bounds")
    | .bin r o w x y => s.put c r (operate o w (y.shown g) (x.val g) (y.val g))
    | .jump b moves => .go (s.jump b moves s.mem)
    | .branch x b moves b' moves' => match x.val g with
      | .bool true => .go (s.jump b moves s.mem)
      | .bool false => .go (s.jump b' moves' s.mem)
      | .dat h => let t := { s.mem with calls := [] }; .ask s.mem.calls h (s.jump b moves t) (s.jump b' moves' t)
      | _ => .stuck "condition"
    | .call r f args => s.call P c r (f.val g) (args.map (·.val g)) (args.map (·.shown g))
    | .invoke r x m args => match x.val g with
      | .iface t v => match P.methods.get (64 * t + m) with
        | some f => s.call P c r (.func f .done) (v :: args.map (·.val g)) (v :: args.map (·.shown g))
        | none => .stuck "method"
      | _ => .stuck "interface"
    | .ret vs =>
      let v := match vs with | [x] => x.val g | _ => .list (vs.map (·.val g))
      if !vs.all (·.val g |>.free) || !s.now.defers.isEmpty then .stuck "return" else
      match s.stack with
      | (r, f) :: up => s.run (leave P v s.now.after) fun v t =>
          .go ⟨{ f with code := if s.now.after matches .once .. | .kept then .freeze :: f.code else f.code, regs := f.regs.set r v }, up, t⟩
      | [] =>
        let l := vs.map (·.val g)
        s.run (do need (!(← get).notes.pinned) "pinned"; results l
                  note fun n => { n with todo := n.objects, seen := (l.flatMap fun | .slice a .. => [a] | _ => []).foldl (·.set · ()) .nil }) fun _ t =>
          .go ⟨{ s.now with code := [.sweep, .scan 0, .finish], regs := Trie.nil.set 0 (.list l) }, [], t⟩
    | .var r zero rooms => s.put c r (if rooms then furnish zero else pure zero)
    | .new r zero rooms obj => s.put c r do
      let used := (← get).used
      let l ← alloc (← if rooms then furnish zero else pure zero)
      if obj then do object l; room used (← get).used
      pure (.ref l [])
    | .slice r x lo hi max e n => s.put c r (cut e n (lo.map (·.val g)) (hi.map (·.val g)) (max.map (·.val g)) (x.val g))
    | .toArray r x n => s.put c r (match x.val g with
      | .slice l q o k _ => within (n ≤ k) (.slice l q o n n) | .cells u a k _ => within (n ≤ k) (.cells u a n n) | _ => fail "conversion")
    | .make r zero n => s.put c r (do listed (.replicate (← nat (n.val g)) zero))
    | .makeCells r u n => s.put c r (do let n ← nat (n.val g); let a ← workspace u n; room a (a + n * u); pure (.cells u a n n))
    | .neg r x => s.put c r (match x.val g with | .int a => int (-a) | _ => fail "operand")
    | .negWide r x => s.put c r (match x.val g with | .dat h => .dat <$> datum "-uint64" [.dat h] | _ => fail "operand")
    | .not r x => s.put c r (match x.val g with | .bool b => pure (.bool !b) | _ => fail "operand")
    | .convert r a b x => s.put c r (convert a b (x.val g))
    | .move r x => s.put c r (pure (x.val g))
    | .iface r t x => s.put c r (do need ((x.val g).free && x.val g != .nil && !(x.val g).secret s.mem s.mem.notes.guarded) "interface"; pure (.iface t (x.val g)))
    | .assert r x tys unsure concrete otherwise => s.put c r (match x.val g, otherwise with
      | .iface (t + 1) v, none => within (tys.contains (t + 1) && !unsure.contains (t + 1)) (if concrete then v else .iface (t + 1) v)
      | .iface (t + 1) v, some z => within (!unsure.contains (t + 1)) (.list (if tys.contains (t + 1) then [if concrete then v else .iface (t + 1) v, .bool true] else [z, .bool false]))
      | _, _ => fail "assertion")
    | .closure r f bound => s.put c r (do need (bound.all fun o => (o.val g).free && !(o.val g).secret s.mem s.mem.notes.guarded) "closure"; pure (.func f (.list (bound.map (·.val g)))))
    | .defer f args => if args.any fun o => (o.val g).secret s.mem s.mem.notes.guarded then .stuck "defer" else .go { s with now := { s.now with code := c, defers := (f.val g, args.map (·.val g)) :: s.now.defers } }
    | .runDefers => match s.now.defers with
      | [] => go c (pure ())
      | (f, args) :: r => S.call P { s with now := { s.now with defers := r } } (i :: c) 100000 f args args
    | .refuse what => .stuck what
    | .freeze => match s.mem.notes.todo with      -- all that can be reached is constant from here on
      | [] => go c (pure ())
      | l :: r => go (i :: c) do
        let (kind, v) ← some' (s.mem.heap.get (l % far)) "place"
        if kind == 0 then do need v.noCells "state"; modify fun t => { t with heap := t.heap.set (l % far) (1, v), notes := { t.notes with todo := v.refs ++ r } }
        else note ({ · with todo := r })
    | .sweep => match s.mem.notes.todo with       -- nothing made from a secret is in an object, but for what is constant, pooled or returned
      | [] => go c (pure ())
      | l :: r => go (i :: c) do
        let (kind, v) ← some' (s.mem.heap.get (l % far)) "place"
        if kind == 1 || 4 ≤ kind || (s.mem.notes.seen.get l).isSome then note ({ · with todo := r })
        else do need (!v.secret s.mem s.mem.notes.secrets) "secret in garbage"; note fun n => { n with todo := v.refs ++ r, seen := n.seen.set l () }
    | .scan l => if l < s.mem.size then go (.scan (l + 1) :: c) (need ((s.mem.heap.get l).all (·.2.wiped P.views)) "left behind") else go c (pure ())
    | .finish => s.run (finish P ((g.get 0).getD .done)) fun v t => .ret t.calls v

/-- The tree has the calls of the run from s on: all of them, or those up to fork number d on each path. -/
inductive Follows (P : Linked) : Option Nat → S → Tree → Prop
  | go {d s s' t} : step P s = .go s' → Follows P d s' t → Follows P d s t
  | ask {d s c h y n a b} : step P s = .ask c h y n → Follows P d y a → Follows P d n b → Follows P (d.map (· + 1)) s (.fork c.reverse h a b)
  | ret {d s c v} : step P s = .ret c v → Follows P d s (.ret c.reverse v)
  | more {d s} : step P s = .more → Follows P d s .more
  | cut {s} : Follows P (some 0) s .more

/-- A package with its drivers; whether these make the tables of G; what is asked of every call. -/
structure Source where
  package : Package
  whole : Bool
  good : Call → Bool

def start (P : Package) (main : String) : S :=
  let blocks := ((P.funcs.find? fun f => f.name == main && f.arity == 0).map (·.blocks)).getD []
  ⟨⟨blocks.headD [], .ofList blocks, .nil, [], .none⟩, [], {}⟩

end NistP.GoSmall.Trace.Ssa
