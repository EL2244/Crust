import NistP.GoSmall.Check.TraceWays
import Std.Data.HashMap
import Std.Data.HashSet
/-! # The search for the tables of atoms and values (compiled code; no theorem rests on it) -/
namespace NistP.GoSmall.Trace

structure Found where
  atoms : Array Entry := #[]
  index : Std.HashMap Atom Nat := {}
  values : Array Poly := #[[]]
  factors : Std.HashMap Nat (List Nat) := {}
  recent : Array Nat := #[]
  written : Bool := false

partial def power (a e n : Nat) : Nat := if e = 0 then 1 else let h := power (a * a % n) (e / 2) n; if e % 2 = 1 then h * a % n else h
partial def nextPrime (q : Nat) : Nat :=
  let rec prime (d : Nat) : Bool := q < d * d || q % d != 0 && prime (d + 1)
  if prime 2 then q else nextPrime (q + 1)
def Found.primes (s : Found) (p : Poly) : List Nat := p.flatMap fun x => s.factors.getD x.2 []

def Found.learn (s : Found) (p : Poly) : Found := p.foldl (init := s) fun s x => if s.factors.contains x.2 then s else
  let l := (s.recent.foldr (init := (x.2, [])) fun q (m, l) => if m % q = 0 then (Nat.repeat (fun m => if m % q = 0 then m / q else m) 24 m, q :: l) else (m, l)).2
  { s with factors := s.factors.insert x.2 l }

@[noinline, never_extract] unsafe def Found.oracle (r : IO.Ref Found) (inverses : IO.Ref (Std.HashMap Nat Nat)) (n : Nat) : Oracle where
  look a := unsafeBaseIO do
    let a ← match a with
      | .poly p@((g, _) :: _) => do
        let i ← match (← inverses.get)[g]? with
          | some i => pure i
          | none => do let i := power g (n - 2) n; inverses.modify (·.insert g i); pure i
        pure (Atom.poly (p.map fun x => (x.1 * i % n, x.2)))
      | a => pure a
    r.modifyGet fun s =>
      match s.index[a]? with
      | some i => let q := s.atoms[i]!.name; (some (i, q), { s with recent := s.recent.push q })
      | none =>
        let s := match a with | .poly p => s.learn p | _ => s
        let last := (s.atoms.back?.map (·.name)).getD 4096
        let name := if a matches .call .. then last + 1 else nextPrime (last + 1)
        let of : DT → List Nat := fun | .get p => s.primes p | _ => []
        let l := match a with | .poly p => s.primes p | .cast d => of d | .call _ l => l.flatMap of
        let i := s.atoms.size
        (some (i, name), { s with atoms := s.atoms.push ⟨name, a, (Std.HashSet.ofList l).toList⟩, index := s.index.insert a i, recent := s.recent.push name })
  value v := unsafeBaseIO <| r.modifyGet fun s =>
    let p := s.values[v]!
    let s := if s.written then { s with recent := #[], written := false } else s
    let l := s.primes p
    (p, { s with recent := s.recent ++ l })
  put v p := unsafeBaseIO <| r.modifyGet fun s =>
    let s := s.learn p
    (v == s.values.size, { s with values := s.values.push p, written := true })

def RTree.shape {δ : Type} : RTree δ → XTree
  | .ret .. => .ret 0 [] | .more => .more | .fork _ _ a b => .fork 0 .bad a.shape b.shape

def Sym.along (L : Ways) (O : Oracle) : Tree → XTree → Sym → Except String Nat
  | _, .more, s => pure s.next
  | .ret calls _, .ret .., s => (·.next) <$> steps calls s
  | .fork calls _ a b, .fork _ _ x y, s => do
    let t ← steps calls s
    Sym.along L O b y (t.knowing 0 (← Sym.along L O a x t))
  | _, _, _ => throw "the trees have other shapes"
where steps (l : List Call) (s : Sym) : Except String Sym := l.foldlM (init := s) fun s c => (s.step L O c).elim (throw s!"refused: {(toString (repr c)).replace "\n" " " |>.take 900}") pure

unsafe def findBook (L : Ways) (keep : List Src) (inputs : List Nat) (t : Tree) (expected : Sig (Option Poly) DT → RTree DT) : IO Book := do
  let r ← IO.mkRef {}
  let O := Found.oracle r (← IO.mkRef {}) L.p
  let some s := Sym.start L O keep inputs | throw (.userError "start")
  let x := (expected (Oracle.sig ⟨fun _ => none, fun _ => [], fun _ _ => false⟩ L.p)).shape
  discard <| IO.ofExcept (Sym.along L O t x { s with known := 2 ^ 524288 - 1 })
  let s ← r.get
  let mut slots : Array Nat := .replicate 1048576 0
  for e in s.atoms, i in [0:s.atoms.size] do slots := slots.modify (slot e.atom) (· * 1048576 + i + 1)
  let part (k : Nat) := (slots.extract (2048 * k) (2048 * k + 2048)).foldr (fun x n => n <<< 160 + x) 0
  let blocks {α : Type} (l : Array α) (x : α) (n : Nat) : Tab (Tab α 5) n := .of (fun j => .of (l.getD · x) l.size x 5 (32 * j)) (l.size / 32 + 1) (.const x 5) n 0
  pure ⟨blocks s.atoms ⟨0, .cast .bad, []⟩ 14, s.atoms.size, .of part 512 0 9 0, blocks s.values [] 15⟩

end NistP.GoSmall.Trace
