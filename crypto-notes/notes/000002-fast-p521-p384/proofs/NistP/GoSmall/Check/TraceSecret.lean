import NistP.GoSmall.Check.TraceActs
/-! # Calls among which some see secrets (part of the statements) -/
namespace NistP.GoSmall.Trace

/-- The data and the cells that follow from secrets. -/
structure Secrets where
  data : Bits
  cells : Bits := 0

def Secrets.mark (T : Secrets) (l : List (Nat × Bool)) : Secrets :=
  { T with cells := l.foldl (fun s x => s.put x.1 x.2) T.cells }

/-- A call that reads a secret has to be quiet (the end of `table` only gives its cells a name), and what it makes of it is secret. -/
def Secrets.step (L : Layout) (T : Secrets) (c : Call) : Option Secrets :=
  match c.kind with
  | .copy d a n => T.mark ((List.range n).map fun i => (d + i, T.cells.testBit (a + i)))
  | .zero d n => T.mark ((List.range n).map fun i => (d + i, false))
  | .skip => T
  | .prim => do
    let a ← L.act (fun _ => 0) c      -- classes do not change which cells are read
    let given := c.takes T.data
    let among (l : List Src) := given || l.any (·.cells.any T.cells.testBit)
    let lanes := a.lanes.map fun x => (x.1.cells, among <| match x.2 with
      | .mul a b | .add a b | .sub a b => [a, b] | .lin a b => a ++ b | .cast .. => [] | .join l .. | .chain _ l _ => l | .scale a .. => [a])
    let reads := given || lanes.any (·.2) || a.outs.any fun | .get a => among [a] | .table _ _ l => among l | .fn .. => given
    guard (!reads || c.quiet || finishes.contains c.name)
    let T := T.mark (a.junk.map (·, true) ++ lanes.flatMap fun x => x.1.map (·, x.2))
    pure (if reads then { T with data := T.data.more c.first c.count } else T)

def Secrets.after (L : Layout) (T : Secrets) (l : List Call) : Option Secrets := l.foldlM (Secrets.step L) T

/-- A refusal returns nil and no data; or it is a panic, which the statements show not to be reached. -/
def Tree.refuses (L : Layout) (T : Secrets) : Tree → Bool
  | .ret b v => v.contains (.items 0) && v.all (· matches .items _ | .int _ | .const 0) && (T.after L b).isSome
  | .more => true
  | _ => false

/-- As `steady`, but calls that see no secret are free, and so are the conditions of forks named "" and "!"; at the latter a no refuses.  `last` takes what lies below the forks. -/
def Tree.guards (L : Layout) (last : Tree → Bool) : Secrets → List String → Tree → Bool
  | T, [], .ret a _ => (T.after L a).isSome
  | _, [], t => last t
  | T, f :: r, .fork a h y n =>
    let free := f == "" || f == "!"
    (T.after L (if free then a else a.dropLast)).any fun T => (if free then !T.data.testBit h else asked f a h) &&
      if f == "!" then n.refuses L T && y.guards L last T r else y.refuses L T && n.guards L last T r
  | _, _, _ => false

def Tree.discreet (L : Layout) (secrets : List Nat) (forks : List String) (last : Tree → Bool := fun _ => false) : Tree → Bool :=
  Tree.guards L last ⟨.of secrets, 0⟩ forks

/-- A table that is scanned follows from what T holds. -/
def Secrets.blind (L : Layout) (T : Secrets) (c : Call) : Option Secrets := do
  guard (!scans.contains c.name || c.args.any fun | .tab h .. => T.data.testBit h | _ => false)
  T.step L c

/-- Each table that is scanned follows from what T holds. -/
def Tree.blinded (L : Layout) (T : Secrets) (t : Tree) : Bool :=
  match t with
  | .ret a _ => (a.foldlM (Secrets.blind L) T).isSome
  | .fork a _ y n => (a.dropLast.foldlM (Secrets.blind L) T).any fun T => y.blinded L T && n.blinded L T
  | .more => true

/-- All calls are quiet, and each of n forks asks whether a number is in range: a yes leads to the next.  After a no, the first byte of the point is looked at. -/
def Tree.draws : Nat → Tree → Bool
  | 0, .more => true
  | n + 1, .fork a h t (.fork b k (.ret c v) (.ret d _)) =>
    asked "modulus.inRange" a h && asked "uint8" b k && (a.dropLast ++ b.dropLast ++ c ++ d).all (·.quiet) && v.all (· matches .items _ | .int _ | .const 0) && t.draws n
  | _, _ => false

/-- The `n` cells from `a` on, without those of the elements. -/
def outside (a n : Nat) (l : List Src) : Bits := (l.flatMap (·.cells)).foldl (·.put · false) (Bits.more 0 a n)

/-- The call puts no copy, no result and no junk into these cells.  The junk of `lent` does not count: it is what
other users of the pool have left, each of which is one of these entries. -/
def Call.keeps (L : Layout) (out : Bits) (c : Call) : Bool :=
  match c.kind with
  | .copy d _ n => (List.range n).all fun i => !out.testBit (d + i)
  | .prim => (L.act (fun _ => 0) c).any fun a => (a.lanes.flatMap (·.1.cells) ++ if c.name = "lent" then [] else a.junk).all (!out.testBit ·)
  | _ => true

def Tree.keeps (L : Layout) (out : Bits) : Tree → Bool
  | .ret a _ => a.all (Call.keeps L out)
  | .fork a _ y n => a.all (Call.keeps L out) && y.keeps L out && n.keeps L out
  | .more => true

end NistP.GoSmall.Trace
