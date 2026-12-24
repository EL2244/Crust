import NistP.Cores.P521Avx2.Narrow
import NistP.Word.Embed
import NistP.Word.Table
import Std.Data.HashMap
/-!
# Table lookups in constant tables, by evaluation

Each digit of the scalar owns a few bits of the input.  If a value depends on the bits of one digit only, it is
enough to evaluate the function at one input for each pattern of bits, the same pattern for all digits at once.
-/
namespace NistP.Look
open Isa Isa.Sym

/-! ## Dependence.  Tags: 0 on nothing, 1 on anything, `j + 2` on the bits of digit `j`. -/

def join (a b : Nat) : Nat := if a = 0 then b else if b = 0 ∨ a = b then a else 1

def tagBits (own : Nat → Nat) (p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => join (own (p + k)) (tagBits own p k)

def tagAtom (own : Nat → Nat) (n : Nat) (t : Trie Nat) : Atom → Nat
  | .c _ => 0
  | .n k => if k < n then tagBits own (64 * k) 64 else (t.get k).getD 1

def tagSlice (own : Nat → Nat) (n : Nat) (t : Trie Nat) (s : Slice) : Nat :=
  match s.src with
  | .c _ => 0
  | .n k => if k < n then (if s.lo + s.len ≤ 64 then tagBits own (64 * k + s.lo) s.len else 1) else (t.get k).getD 1

def tagCat (own : Nat → Nat) (n : Nat) (t : Trie Nat) : List Slice → Nat
  | [] => 0
  | s :: r => join (tagSlice own n t s) (tagCat own n t r)

def tagAtoms (own : Nat → Nat) (n : Nat) (t : Trie Nat) : List Atom → Nat
  | [] => 0
  | a :: r => join (tagAtom own n t a) (tagAtoms own n t r)

/-- Tags of the arguments and results of called functions. -/
abbrev Sums := Nat → Option (List Nat × List Nat)

/-- What a result with the tag `c` depends on; arguments without a tag have tag 0. -/
def tagArgs (c : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | a :: r, ci => let d := ci.headD 0; if d = 0 ∨ d = c then join a (tagArgs c r ci.tail) else tagArgs c r ci.tail

def setOuts (f : Nat → Nat) : List Nat → Nat → Nat → Trie Nat → Trie Nat
  | c :: r, k + 1, i, t => setOuts f r k (i + 1) (t.set i (f c))
  | _, _, _, t => t

def tags (own : Nat → Nat) (sm : Sums) (n : Nat) : List Stmt → Nat → Trie Nat → Trie Nat
  | [], _, t => t
  | .cat l :: r, i, t => tags own sm n r (i + 1) (t.set i (tagCat own n t l))
  | .op _ a b c :: r, i, t => tags own sm n r (i + 1) (t.set i (tagAtoms own n t [a, b, c]))
  | .sel x l :: r, i, t => tags own sm n r (i + 1) (t.set i (tagAtoms own n t (x :: l)))
  | .app g args k :: r, i, t =>
    match sm g with
    | some (ci, co) => let a := args.map (tagAtom own n t); tags own sm n r (i + k) (setOuts (tagArgs · a ci) co k i t)
    | none => tags own sm n r (i + k) t
  | .assert _ :: r, i, t => tags own sm n r i t

/-! ## Patterns -/

def ownRow (j : Nat) : List Nat → Nat → Trie (Nat × Nat) → Trie (Nat × Nat)
  | [], _, t => t
  | p :: r, i, t => ownRow j r (i + 1) (t.set p (j, i))

def owners : List (List Nat) → Nat → Trie (Nat × Nat) → Trie (Nat × Nat)
  | [], _, t => t
  | l :: r, j, t => owners r (j + 1) (ownRow j l 0 t)

def ownOf (o : Trie (Nat × Nat)) (p : Nat) : Nat :=
  match o.get p with
  | some e => e.1 + 2
  | none => 1

def patWord (o : Trie (Nat × Nat)) (v k : Nat) : W :=
  BitVec.ofNat 64 ((List.range 64).foldl (fun s q => match o.get (64 * k + q) with
    | some e => if v.testBit e.2 then s + 2 ^ q else s
    | none => s) 0)

def pattern (o : Trie (Nat × Nat)) (n v : Nat) : List W := (List.range n).map (patWord o v)

def bitAt (x : List W) (p : Nat) : Bool := (x.getD (p / 64) 0).getLsbD (p % 64)

def bitsOf (v n : Nat) : List Bool := (List.range n).map v.testBit

def patternsOk (o : Trie (Nat × Nat)) (places : List (List Nat)) (n w : Nat) : Bool :=
  (List.range (64 * n)).all (fun p => match o.get p with
    | some e => (places.getD e.1 [])[e.2]? == some p
    | none => true) &&
  (List.range (2 ^ w)).all fun v => let x := pattern o n v
    (List.range (64 * n)).all fun p => match o.get p with
      | some e => bitAt x p == v.testBit e.2
      | none => true

def signed (σ : Nat → W) (l : List Slice) : W := Op.eval (.sext 32) (catEval σ l) 0 0

def noCall : Nat → List W → List W := fun _ _ => []

/-- The chosen values of all digits. -/
def chosen (fn : Nat → List W → List W) (f : Fn) (sel : List (List (List Slice))) (x : List W) : List W :=
  sel.flatten.map (signed (f.nodes fn x))

def nodeArray (fn : Nat → List W → List W) (f : Fn) (x : List W) : Array W :=
  f.body.foldl (Stmt.exec fn) ((List.range f.nIn).map (x.getD · 0)).toArray

def allRows (P : Nat → List W → Bool) (v : Array W) : Nat → List (List (List Slice)) → Bool
  | _, [] => true
  | j, s :: r => P j (s.map (signed (v.getD · 0))) && allRows P v (j + 1) r

def tagged (own : Nat → Nat) (n : Nat) (t : Trie Nat) : Nat → List (List (List Slice)) → Bool
  | _, [] => true
  | j, s :: r => s.all (fun l => let g := tagCat own n t l; g == 0 || g == j + 2) && tagged own n t (j + 1) r

/-- The values `sel[j]` pass the test `P j` with the bits of digit `j`; digits have at most `w` bits. -/
def cases (fn : Nat → List W → List W) (sm : Sums) (f : Fn) (places : List (List Nat)) (w : Nat) (sel : List (List (List Slice)))
    (P : Nat → List Bool → List W → Bool) : Bool :=
  let o := owners places 0 .nil
  wfBody f.nIn f.body && places.all (·.length ≤ w) && patternsOk o places f.nIn w &&
    tagged (ownOf o) f.nIn (tags (ownOf o) sm f.nIn f.body f.nIn .nil) 0 sel &&
    (List.range (2 ^ w)).all fun v =>
      allRows (fun j => P j (bitsOf v (places.getD j []).length)) (nodeArray fn f (pattern o f.nIn v)) 0 sel

/-! ## The results as sums and differences of chosen values -/

/-- Half a word: an operation on two chosen values (numbers from `n` on) or 0. -/
structure Half where
  sub : Bool
  a : Atom
  b : Atom
  deriving Inhabited, DecidableEq

def Half.stmt (h : Half) : Stmt := .op (bif h.sub then .sub else .add) h.a h.b (.c 0)

def tailBody : List (Half × Half) → Nat → List Stmt
  | [], _ => []
  | (x, y) :: r, j => x.stmt :: y.stmt :: .cat [⟨.n j, 0, 32⟩, ⟨.n (j + 1), 0, 32⟩] :: tailBody r (j + 3)

def tailOuts : List (Half × Half) → Nat → List Atom
  | [], _ => []
  | _ :: r, j => .n (j + 2) :: tailOuts r (j + 3)

/-- Calls function `g`, which has `k` results, and combines them. -/
def combine (g n k : Nat) (d : List (Half × Half)) : Fn :=
  ⟨n, .app g (Halves.nodes 0 n) k :: tailBody d (n + k), tailOuts d (n + k)⟩

def slicesOf (n : Nat) (S : Trie (List Slice)) : Atom → Option (List Slice)
  | .c v => if v = 0 then some [] else none
  | .n i => if n ≤ i then S.get (i - n) else none

def low (a : Atom) : List Slice := [⟨a, 0, 32⟩]

def halfOk (n : Nat) (S : Trie (List Slice)) (T : Trie Stmt) (l : List Slice) (h : Half) : Bool :=
  (!h.sub && h.b == .c 0 && slicesOf n S h.a == some l) ||
  match l with
  | [⟨.n u, 0, 32⟩] =>
    match T.get u with
    | some (.op o a b _) =>
      o == (bif h.sub then .sub else .add) && slicesOf n S h.a == some (low a) && slicesOf n S h.b == some (low b)
    | _ => false
  | _ => false

def wordsOk (n : Nat) (S : Trie (List Slice)) (T : Trie Stmt) : List Atom → List (Half × Half) → Bool
  | [], [] => true
  | .n k :: r, (x, y) :: d =>
    (match T.get k with
     | some (.cat l) => halfOk n S T (fit l 32) x && halfOk n S T (fit (Sym.skip l 32) 32) y
     | _ => false) && wordsOk n S T r d
  | _, _ => false

def callsIn (ok : Nat → Bool) (l : List Stmt) : Bool :=
  l.all fun s => match s with
    | .app g _ _ => ok g
    | _ => true

def combines (ok : Nat → Bool) (f : Fn) (g : Nat) (sel : List (List (List Slice))) (d : List (Half × Half)) : Bool :=
  let c := combine g f.nIn sel.flatten.length d
  wfBody f.nIn f.body && wfBody c.nIn c.body && callsIn ok f.body &&
    wordsOk f.nIn (Trie.ofList sel.flatten) (index f.body f.nIn .nil) f.outs d

/-! ## A called function on quarters of words -/

def quarters (i : Nat) : List Stmt := [0, 16, 32, 48].map fun p => .cat [⟨.n i, p, 16⟩]
def joined (i : Nat) : Stmt := .cat ((List.range 4).map fun p => ⟨.n (i + p), 0, 16⟩)

/-- Function `g` is `f` with the first `q` of `n` arguments and the `k` results in quarters. -/
structure Quartered where
  f : Nat
  g : Nat
  q : Nat
  n : Nat
  k : Nat

def Quartered.on (c : Quartered) : Fn :=
  let m := 3 * c.q + c.n
  ⟨m, (List.range c.q).map (fun i => joined (4 * i)) ++
      .app c.f (Halves.nodes m c.q ++ Halves.nodes (4 * c.q) (c.n - c.q)) c.k ::
      (List.range c.k).flatMap (fun i => quarters (m + c.q + i)), Halves.nodes (m + c.q + c.k) (4 * c.k)⟩

def Quartered.off (c : Quartered) : Fn :=
  let m := c.n + 4 * c.q
  ⟨c.n, (List.range c.q).flatMap quarters ++ .app c.g (Halves.nodes c.n (4 * c.q) ++ Halves.nodes c.q (c.n - c.q)) (4 * c.k) ::
      (List.range c.k).map (fun i => joined (m + 4 * i)), Halves.nodes (m + 4 * c.k) c.k⟩

/-- Quarter `i` belongs to one of eight digits. -/
def digitOf (i : Nat) : Nat := 2 + i % 8

def Quartered.tags (c : Quartered) : List Nat × List Nat :=
  ((List.range (4 * c.q)).map digitOf, (List.range (4 * c.k)).map digitOf)

def Quartered.body (c : Quartered) (k : Fn) : Option Fn :=
  (Word.flatten (Trie.nil.set c.f k) 2 c.on).bind Word.flattenBytes

def run (f : Fn) (x : List W) : List W :=
  let v := nodeArray noCall f x
  f.outs.map (·.eval (v.getD · 0))

def outsTagged (own : Nat → Nat) (n : Nat) (t : Trie Nat) : List Atom → List Nat → Bool
  | [], [] => true
  | a :: r, c :: d => (let g := tagAtom own n t a; Nat.ble 2 c && (g == 0 || g == c)) && outsTagged own n t r d
  | _, _ => false

/-- The results depend on the arguments as the tags say. -/
def summed (f : Fn) (s : List Nat × List Nat) : Bool :=
  let own := fun p => s.1.getD (p / 64) 0
  wfBody f.nIn f.body && outsTagged own f.nIn (tags own (fun _ => none) f.nIn f.body f.nIn .nil) f.outs s.2

def Quartered.ok (c : Quartered) (k b : Fn) : Bool :=
  c.body k == some b && k.nIn == c.n && k.outs.length == c.k && callsIn (fun _ => false) b.body && summed b c.tags &&
    Word.sameFn (Trie.nil.set c.g c.on) 1 c.off (Halves.justCall c.f c.n c.k)

/-! ## Finding the chosen values (not trusted) -/

/-- `slot w h`: the place, among the `k` values of a digit, of half `h` of result `w`. -/
def find (sm : Sums) (f : Fn) (places : List (List Nat)) (k : Nat) (slot : Nat → Nat → Nat) :
    List (List (List Slice)) × List (Half × Half) := Id.run do
  let own := ownOf (owners places 0 .nil)
  let t := tags own sm f.nIn f.body f.nIn .nil
  let T := index f.body f.nIn .nil
  let mut sel : Array (List Slice) := Array.replicate (k * places.length) []
  let mut d : Array Half := #[]
  let mut w := 0
  for o in f.outs do
    let l := match o with
      | .n i => (match T.get i with | some (.cat l) => l | _ => [])
      | _ => []
    for (h, p) in [(0, fit l 32), (1, fit (Sym.skip l 32) 32)] do
      let at' := fun (q : List Slice) => k * (tagCat own f.nIn t q - 2) + slot w h
      let two := match p with
        | [⟨.n u, 0, 32⟩] => (match T.get u with
          | some (.op o a b _) => if tagCat own f.nIn t p = 1 then some (o, a, b) else none
          | _ => none)
        | _ => none
      match two with
      | some (o, a, b) =>
        sel := (sel.setIfInBounds (at' (low a)) (low a)).setIfInBounds (at' (low b)) (low b)
        d := d.push ⟨o == .sub, .n (f.nIn + at' (low a)), .n (f.nIn + at' (low b))⟩
      | none =>
        sel := sel.setIfInBounds (at' p) p
        d := d.push ⟨false, .n (f.nIn + at' p), .c 0⟩
    w := w + 1
  return ((List.range places.length).map fun j => (sel.extract (k * j) (k * j + k)).toList,
    (List.range w).map fun i => (d[2 * i]!, d[2 * i + 1]!))

end NistP.Look
