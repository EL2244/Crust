import NistP.GoSmall.Check.Ssa
/-!
# The memory of a run, and calls of primitives (part of the statements)

What panics, leaves the range of `int` or is not listed ends the reading with an error.
-/
namespace NistP.GoSmall.Trace.Ssa
open Isa.Sym

/-- What a call shows of a structure: these fields (all if none are named); `made`: only the one that was made at the start;
`kept`: all other fields have to be zero wherever it is left or copied. -/
structure View where
  shown : Option (List Nat) := none
  made : Bool := false
  kept : List Nat := []
  deriving Repr, Inhabited

/-- The object of a pool, which function f makes: its places with their first values, and its cells. -/
structure Pool where
  f : Nat
  own : List (Nat × V)
  first : Nat
  stop : Nat
  out : Bool := false      -- it is lent
  turn : Nat := 0          -- how often it was; pointers into it are numbers from turn · far on
  deriving Repr

def far : Nat := 2 ^ 32

structure Notes where
  making : Nat := 0                      -- the kind of new places
  mine : List Nat := []                  -- the places of the pool's object that is being made
  memo : List (Nat × V) := []            -- the constants made so far
  originals : List Nat := []
  pools : List Pool := []
  most : Nat := 1                        -- how many pools the entry may use
  lent : List (Nat × V × V) := []        -- tables in the objects of pools: the pool, the cells, the table
  lazy : List (Nat × List Nat) := []     -- within sync.Once: the key, and its fields that may be set once
  opened : List Nat := []                -- a signature, which is public from now on
  roomy : List Nat := []                 -- slices to which Go may have added room
  dead : List Nat := []                  -- tables whose cells have been written again
  woven : Option (Nat × Nat × Nat × Nat) := none      -- cells that a primitive has filled with a table, the time, the table
  calm : Bool := false
  pinned : Bool := false
  hooked : Bool := false                 -- and the function given to AroundSecrets has been told
  dit : Bool := false
  turns : Nat := 0
  mode : Int := 0
  blank : List V := []                   -- saved states of the hash function that have no input
  watched : List V := []
  secrets : Nat := 0
  guarded : Nat := 0                     -- those that are used under DIT and the pin only
  objects : List Nat := []               -- the places that Go may keep on the heap
  todo : List Nat := []
  seen : Trie Unit := .nil

/-- Kinds of places: 0 free, 1 constant, 2 left by append, 4 + f in a pool. -/
structure Mem where
  heap : Trie (Nat × V) := .nil
  size : Nat := 0
  calls : List Call := []                -- since the last fork, the last one first
  time : Nat := 0
  last : Option (Nat × Nat) := none      -- the cells that the last call wrote, if it was a copy
  fresh : Nat := 1000                    -- below: the inputs
  used : Nat := 0                        -- cells so far
  sources : Trie Nat := .nil             -- of each value, the groups of inputs that went into it, as bits
  inCells : Nat := 0                     -- those that went into any cell
  rooms : List (Nat × Nat × Nat) := []   -- cells that Go may keep on the heap (from, to), and the groups that were about when they were touched
  closed : List (Nat × Nat × Nat) := []  -- those that have become tables
  notes : Notes := {}

abbrev M := StateT Mem (Except String)

def fail {α : Type} (m : String) : M α := fun _ => .error m
def need (c : Bool) (m : String) : M Unit := if c then pure () else fail m
def some' {α : Type} (x : Option α) (m : String) : M α := match x with | some a => pure a | none => fail m
def note (f : Notes → Notes) : M Unit := modify fun s => { s with notes := f s.notes }
def nat : V → M Nat
  | .int (.ofNat n) => pure n
  | _ => fail "index"

def V.nth : V → Nat → Option V
  | .cons a _, 0 => a
  | .cons _ r, k + 1 => r.nth k
  | _, _ => none
def V.setNth (x : V) : V → Nat → Option V
  | .cons _ r, 0 => V.cons x r
  | .cons a r, k + 1 => (x.setNth r k).map (.cons a)
  | _, _ => none
def V.part (k : Nat) : V → Option V
  | .struct _ p | .array p => p.nth k
  | _ => none
def V.at (v : V) : List Nat → Option V
  | [] => v
  | k :: q => (v.part k).bind (·.at q)
def V.put (x : V) : List Nat → V → Option V
  | [], _ => x
  | k :: q, .struct t p => do pure (.struct t (← (← x.put q (← p.nth k)).setNth p k))
  | k :: q, .array p => do pure (.array (← (← x.put q (← p.nth k)).setNth p k))
  | _, _ => none
def V.length : V → Nat
  | .cons _ r => r.length + 1
  | _ => 0

/-- The values differ in data only. -/
def V.alike : V → V → Bool
  | .dat _, .dat _ | .dat _, .const _ | .const _, .dat _ | .const _, .const _ => true
  | .cons a r, .cons b t => a.alike b && r.alike t
  | .array a, .array b => a.alike b
  | .struct t a, .struct u b => t == u && a.alike b
  | a, b => a == b
/-- The numbers of the first value are still there. -/
def V.still : V → V → Bool
  | .const a, v => v == .const a
  | .cons a r, .cons b t => a.still b && r.still t
  | .array a, .array b | .struct _ a, .struct _ b => a.still b
  | _, _ => true
def V.blank : V → Bool
  | .cons a r => a.blank && r.blank
  | .array p => p.blank
  | v => v == .done || v == .const 0
def V.blankBut (kept : List Nat) : V → Nat → Bool
  | .cons a r, k => (kept.contains k || a.blank) && r.blankBut kept (k + 1)
  | _, _ => true
/-- The arrays of all generators are zero. -/
def V.wiped (views : Trie View) : V → Bool
  | .struct t p => match (views.get t).map (·.kept) with
    | some (k :: l) => p.blankBut (k :: l) 0
    | _ => p.wiped views
  | .cons a r => a.wiped views && r.wiped views
  | .array p => p.wiped views
  | _ => true
/-- An array of cells stands for its cells, so it may not be copied. -/
def V.small : V → Bool
  | .block .. | .room .. => false
  | .cons a r => a.small && r.small
  | .struct _ p | .array p => p.small
  | _ => true
/-- What may leave a register. -/
def V.free : V → Bool
  | .own .. | .held .. | .word .. | .room .. => false
  | _ => true
/-- The places to which a value points. -/
def V.refs : V → List Nat
  | .ref l _ | .slice l .. => [l]
  | .cons a r => a.refs ++ r.refs
  | .struct _ p | .array p | .func _ p | .iface _ p => p.refs
  | _ => []
def V.noCells : V → Bool
  | .block .. | .cells .. | .cell .. | .room .. => false
  | .cons a r => a.noCells && r.noCells
  | .struct _ p | .array p | .func _ p | .iface _ p => p.noCells
  | _ => true

/-- Inputs 0 to 9 are groups of their own, the others go by hundreds. -/
def Mem.source (s : Mem) (h : Nat) : Nat := if h < 10 then 2 ^ (10 + h) else if h < 1000 then 2 ^ (h / 100) else (s.sources.get h).getD 0
def V.secret (s : Mem) (groups : Nat) : V → Bool
  | .dat h | .table h .. => s.source h &&& groups != 0
  | .cons a r => a.secret s groups || r.secret s groups
  | .struct _ p | .array p | .func _ p | .iface _ p => p.secret s groups
  | _ => false

/-- What may be loaded as a whole: arrays and structures with what is guarded under DIT and the pin only. -/
def V.movable (views : Trie View) (s : Mem) (v : V) : Bool :=
  v.small && v.wiped views && (s.notes.guarded == 0 || s.notes.hooked && s.notes.dit || v matches .dat _ || !v.secret s s.notes.guarded)

/-- The pointers into the object of the pool, for its next turn. -/
def V.renew (x : Pool) : V → V
  | .ref l q => .ref (if x.own.any (·.1 == l % far) then l + far else l) q
  | .slice l q o k c => .slice (if x.own.any (·.1 == l % far) then l + far else l) q o k c
  | .block u a n => .block u (a + far) n | .cells u a n c => .cells u (a + far) n c
  | .cons a r => .cons (a.renew x) (r.renew x)
  | .struct t p => .struct t (p.renew x) | .array p => .array (p.renew x) | .iface t p => .iface t (p.renew x)
  | v => v
def V.swap (a b : V) : V → V
  | .cons x r => .cons (swap a b x) (swap a b r)
  | .struct t p => .struct t (swap a b p) | .array p => .array (swap a b p)
  | v => if v == a then b else v
/-- In the object of pool f, b takes the place of a. -/
def Mem.swap (s : Mem) (f : Nat) (a b : V) : Mem :=
  { s with heap := ((s.notes.pools.filter (·.f == f)).flatMap (·.own)).foldl (fun h z => (h.get z.1).elim h fun y => h.set z.1 (y.1, V.swap a b y.2)) s.heap }
/-- A table in a pool's object is cells again, and is not read any more. -/
def Mem.reopen (s : Mem) : Nat × V × V → Mem
  | (f, c@(.cells _ a ..), t@(.table h ..)) =>
    { s.swap f t c with closed := s.closed.filter (·.1 != a % far), notes := { s.notes with lent := s.notes.lent.filter (·.2.2 != t), dead := h :: s.notes.dead } }
  | _ => s
/-- Zeros are still there, and nothing made from a secret. -/
def Pool.clean (x : Pool) (s : Mem) : Bool := x.own.all fun y => (s.heap.get y.1).any fun z => y.2.still z.2 && !z.2.secret s (s.notes.secrets ||| s.notes.guarded)

def alloc (v : V) : M Nat := do need ((← get).size < far) "far"; modifyGet fun s =>
  let s' := { s with heap := s.heap.set s.size (s.notes.making, v), size := s.size + 1 }
  (s.size, if 4 ≤ s.notes.making then { s' with notes := { s.notes with mine := s.size :: s.notes.mine } } else s')
def object (l : Nat) : M Unit := note fun n => if n.objects.contains l then n else { n with objects := l :: n.objects }
def room (a b : Nat) : M Unit := modify fun s =>
  if a == b || s.notes.making != 0 || far ≤ a || s.rooms.any (fun x => x.1 ≤ a && b ≤ x.2.1) then s
  else { s with rooms := (a, b, s.inCells) :: s.rooms }

/-- What lies in a pool is not touched, nor what append has left. -/
def place (l : Nat) : M (Nat × V) := do
  let s ← get
  let x ← some' (s.heap.get (l % far)) "place"
  need (x.1 < 2 || 4 ≤ x.1 && (s.notes.making != 0 || s.notes.pools.any fun y => 4 + y.f == x.1 && y.out && y.turn == l / far)) "in a pool"
  pure x
def fetch (l : Nat) (q : List Nat) : M V := do some' ((← place l).2.at q) "load"
def write (l : Nat) (q : List Nat) (v : V) : M Unit := do
  let (kind, old) ← place l
  need (kind == (← get).notes.making || 4 ≤ kind && (old.at q).any (·.alike v) ||      -- pools keep data only
    (← get).notes.lazy.head?.any (fun x => x.1 == l && x.2.contains (q.headD 99)) && (old.at q matches some .nil | some (.bool false))) "store"
  let w ← some' (v.put q old) "store"
  modify fun s => { s with heap := s.heap.set (l % far) (kind, w) }
def elements (l : Nat) (q : List Nat) (off len : Nat) : M (List V) := do
  let .array p ← fetch l q | fail "slice"
  let e := (p.toList.drop off).take len
  need (e.length == len && e.all (·.small)) "slice"; pure e
def fill (l : Nat) (q : List Nat) (off : Nat) (vs : List V) : M Unit := do
  let .array p ← fetch l q | fail "slice"
  need (off + vs.length ≤ p.length && p.small) "slice"
  write l q (.array (.list (p.toList.take off ++ vs ++ p.toList.drop (off + vs.length))))

def pick (p : V) (k : Option (List Nat)) : Option V := match k with
  | some k => (k.mapM p.nth).map .list
  | none => p
/-- A value as arguments; `far` does the same for what it points to. -/
def flatWith (views : Trie View) (far : V → M (List Arg)) : V → M (List Arg)
  | .int (.ofNat i) => pure [.int i]
  | .bool b => pure [.int b.toNat] | .nil => pure [.items 0]
  | .const c => pure [.const c] | .dat h => pure [.dat h] | .table h o k => pure [.tab h o k]
  | .cell _ a _ => pure [.cell a] | .cells u a k _ | .block u a k => pure [.cells a (k * u)]
  | .done => pure []
  | .cons a r => do pure ((← flatWith views far a) ++ (← flatWith views far r))
  | .iface 0 v => flatWith views far v
  | .array p => (.items p.length :: ·) <$> flatWith views far p
  | .struct t p => do
    let w := (views.get t).getD {}
    need (!w.made) "copy"
    if w.shown.isNone then flatWith views far p else far (← some' (pick p w.shown) "fields")
  | .slice l q o k _ => do (.items k :: ·) <$> far (.list (← elements l q o k))
  | .ref l q => do
    match ← fetch l q with
    | .struct t p => do
      let w := (views.get t).getD {}
      need (!w.made || q.isEmpty && (← get).notes.originals.contains l) "copy"
      far (← some' (pick p w.shown) "fields")
    | v => far v
  | _ => fail "argument"
/-- Pointers are followed three deep. -/
def flat (views : Trie View) : V → M (List Arg) := flatWith views (flatWith views (flatWith views (flatWith views fun _ => fail "deep")))

def places : V → List (Nat × List Nat)
  | .ref l q => [(l, q)]
  | .slice l q o k _ => (List.range k).map fun i => (l, q ++ [o + i])
  | _ => []
def overlap (a b : V) : Bool :=
  a.refs == b.refs && (places a).any fun x => (places b).any fun y => x.2.isPrefixOf y.2 || y.2.isPrefixOf x.2

def extent : Arg → Option (Nat × Nat)
  | .cell a => (a, a + 1) | .cells a n => (a, a + n) | _ => none
def Mem.group (s : Mem) : Arg → Nat
  | .dat h | .tab h .. => s.source h | _ => 0

/-- Notes the call; its results are the values from `first` on. -/
def record (name : String) (args : List Arg) (first : Nat) : M Unit := do
  let s ← get
  need ((args.filterMap extent).all fun y => y.1 < far || s.notes.pools.any fun x => x.out && x.first + x.turn * far ≤ y.1 && y.2 ≤ x.stop + x.turn * far) "in a pool"
  let args := args.map fun | .cell a => .cell (a % far) | .cells a n => .cells (a % far) n | x => x
  let ranges := args.filterMap extent
  need (s.notes.dead.all fun h => args.all fun | .tab k .. => k != h | _ => true) "table"
  need (ranges.all fun y => s.closed.all fun x => y.2 ≤ x.1 || x.2.1 ≤ y.1) "table"
  let g := args.foldl (· ||| s.group ·) (if ranges.isEmpty then 0 else s.inCells)
  need (g &&& s.notes.guarded == 0 || s.notes.hooked && s.notes.dit || name == "==" || name == "!=") "not pinned"
  set { s with calls := ⟨name, args, first, s.fresh - first⟩ :: s.calls, time := s.time + 1, last := none
               notes := if name == "writeDER" then { s.notes with opened := s.notes.opened.filter fun h => !args.contains (.dat h) } else s.notes
               sources := (List.range' first (s.fresh - first)).foldl (·.set · g) s.sources, inCells := if ranges.isEmpty then s.inCells else g
               rooms := s.rooms.map fun (x : Nat × Nat × Nat) => if ranges.any (fun y => x.1 < y.2 && y.1 < x.2.1) then (x.1, x.2.1, x.2.2 ||| g) else x }

def fresh (n : Nat) : M Nat := modifyGet fun s => (s.fresh, { s with fresh := s.fresh + n })
/-- A call with one result. -/
def datum (name : String) (args : List Arg) : M Nat := do let h ← fresh 1; record name args h; pure h
def effect (name : String) (args : List Arg) : M Unit := do record name args (← get).fresh

def emit (views : Trie View) (name : String) (args : List V) (p : Prim) : M V := do
  let flats ← args.zipIdx.mapM fun x =>
    if p.inPlace || !p.written.contains x.2 then flat views x.1 else pure (match x.1 with | .slice _ _ _ k _ => [.int k] | _ => [])
  need (p.written.all fun i => args.zipIdx.all fun x => let a := args.getD i .nil; i == x.2 || p.over == some x.2 && a == x.1 || !overlap a x.1) "overlap"
  let first := (← get).fresh
  p.written.forM fun i => do
    match args.getD i .nil with
    | .slice l q o k _ => do let h ← fresh k; fill l q o ((List.range' h k).map .dat)
    | .ref l q => do need ((← fetch l q) matches .dat _ | .const _) "written"; write l q (.dat (← fresh 1))
    | _ => fail "written"
  let r ← if p.result == "dat" then .dat <$> fresh 1 else if p.result == "self" then pure (args.getD 0 .nil)
    else if p.result == "second" then pure (args.getD 1 .nil) else pure .done
  if p.result == "table" then discard (fresh 1)
  record name flats.flatten first
  if p.result == "table" then
    let .cells 1 a k _ := args.getD 1 .nil | fail "table"
    modify fun s => { s with notes := { s.notes with woven := (a, k, s.time, first) } }
  pure r

/-- New cells follow the last ones; those of a pool's object may hold anything. -/
def workspace (unit n : Nat) : M Nat := do
  need ((← get).used + n * unit < far) "far"
  let a ← modifyGet fun s => (s.used, { s with used := s.used + n * unit })
  effect (if 4 ≤ (← get).notes.making then "pooled" else "make") [.cells a (n * unit)]
  pure a
def furnish : V → M V
  | .room u n => do if (← get).notes.making == 1 then pure .unknown else pure (.block u (← workspace u n) n)      -- constants have no cells
  | .cons a r => do let a ← furnish a; pure (.cons a (← furnish r))
  | .struct t p => .struct t <$> furnish p
  | .array p => .array <$> furnish p
  | v => pure v
/-- The length of a table is part of its description. -/
def table (h n : Nat) : M V := do discard (datum "length" [.tab h 0 0, .int n]); pure (.table h 0 n)

end NistP.GoSmall.Trace.Ssa
