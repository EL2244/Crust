import NistP.Edge.Sym.Check
import NistP.Edge.Sym.Forms
import NistP.Word.Outline
import Isa.Sym.OpLemmas
/-! # Word functions that are found while they are checked, and checks on them.  Not trusted. -/
namespace NistP.GoSmall.Words
open Isa Isa.Sym NistP.Word NistP.Edge NistP.Edge.Sym

def extractFault (B : Base) (u : Sum) : Option Fn := do
  let (ins, _, s) ← whole (B.env [] u []) u B.fuel
  let (outs, b) ← toAtoms [s.fault] s.b
  let place := ins.zipIdx.foldr (fun x (t : Trie Slice) => match x.1 with | .n i => t.set i ⟨.n x.2, 0, 64⟩ | _ => t) .nil
  normAt false .nil 0 ⟨b.base, b.body, outs⟩ ins.length ((List.range b.base).map fun i => (place.get i).toList)

def base (P : Program) : Base := ⟨P.funcs, globsOf P.data 0, goRules, 100000⟩

def bound (t : Trie Nat) : Atom → Nat
  | .c v => v.toNat
  | .n i => (t.get i).getD (2 ^ 64)

def bounds : List Stmt → Nat → Trie Nat → Trie Nat
  | [], _, t => t
  | s :: r, i, t => bounds r (i + s.width) (match s with
    | .cat [⟨a, 1, _⟩] => t.set i (bound t a / 2)
    | .op .ltu (.c v) a _ => if bound t a ≤ v.toNat then t.set i 0 else t
    | .op .or a b _ => if bound t a = 0 ∧ bound t b = 0 then t.set i 0 else t
    | _ => t)

/-- The result is 0 if the `k` inputs from number `first` on are at most `most`. -/
def noFault (f : Fn) (first k most : Nat) : Bool :=
  wfBody f.nIn f.body && first + k ≤ f.nIn &&
    match f.outs with
    | [a] => bound (bounds f.body f.nIn ((List.range k).foldr (fun j t => t.set (first + j) most) .nil)) a == 0
    | _ => false

def move (ρ : Nat → Nat) : Atom → Atom
  | .c v => .c v
  | .n i => .n (ρ i)

def moveStmt (ρ : Nat → Nat) : Stmt → Stmt
  | .op o a b c => .op o (move ρ a) (move ρ b) (move ρ c)
  | .cat l => .cat (l.map fun s => ⟨move ρ s.src, s.lo, s.len⟩)
  | .sel x l => .sel (move ρ x) (l.map (move ρ))
  | .app f l k => .app f (l.map (move ρ)) k
  | .assert a => .assert (move ρ a)

/-- f, with o further inputs in front. -/
def later (f : Fn) (o : Nat) : Fn := ⟨o + f.nIn, f.body.map (moveStmt (o + ·)), f.outs.map (move (o + ·))⟩

/-- For a table of n entries and a digit: the first half of the entry, and function id of the second half and the mask. -/
def pickFn (id l n : Nat) : Fn :=
  let k := 2 * l * n
  ⟨k + 1, [.cat [⟨.n k, 1, 15⟩], .cat [⟨.n k, 0, 1⟩], .op .sub (.c 0) (.n (k + 2)) (.c 0)] ++
      ((List.range (2 * l)).map fun j => .sel (.n (k + 1)) ((List.range n).map fun i => .n (2 * l * i + j))) ++
      [.app id ((List.range l).map (fun j => .n (k + 4 + l + j)) ++ [.n (k + 3)]) l],
    (List.range l).map (fun j => .n (k + 4 + j)) ++ (List.range l).map fun j => .n (k + 4 + 2 * l + j)⟩

def picks (g : Fn) (id l n : Nat) (t : Trie Fn := .nil) : Bool := n ≤ 2 ^ 15 && sameFn t 1 g (pickFn id l n)

/-- g takes two arrays of k words, a table and a digit, and sets the first l words of each. -/
def entersOk (g f : Fn) (id : Nat) (neg : Fn) (l k n : Nat) : Bool :=
  let h := later (pickFn id l n) (2 * k)
  n ≤ 2 ^ 15 && l ≤ k && g.outs.length == 2 * k && neg.outs.length == l && noFault f (2 * k + 2 * l * n) 1 (2 * n - 1) && (wfBody (2 * l * n + 1) (pickFn id l n).body && (pickFn id l n).outs.all (·.lt (2 * l * n + 1 + widths (pickFn id l n).body))) && wfBody h.nIn h.body &&
    sameFn (Trie.nil.set id neg) 1 { g with outs := g.outs.take l ++ (g.outs.drop k).take l } h

/-- Result a joins two halves of words, and half number b is that of input s from bit o on. -/
def halfOf (t : Trie Stmt) (a : Atom) (b s o : Nat) : Bool :=
  match a with
  | .n m => match t.get m with
    | some (.cat [u, v]) => u.len == 32 && v.len == 32 && (if b = 0 then u else v) == ⟨.n s, o, 32⟩
    | _ => false
  | _ => false
/-- For k entries of l words: the places of the low and the high halves among the results, and the inputs. -/
def weaves (g : Fn) (l k : Nat) (place source : Nat → Nat → List Nat) : Bool :=
  let (t, outs) := (stmtTrie g.body g.nIn .nil, Trie.ofList g.outs)
  wfBody g.nIn g.body && g.outs.length == 2 * l * k && (List.range k).all fun i => [0, 1].all fun z =>
    let (p, s) := (place i z, source i z)
    p.length == 2 * l && s.length == l && s.all (· < g.nIn) && ((p.take l).zip ((p.drop l).zip s)).all fun e =>
      (outs.get e.1).any (halfOf t · (i % 2) e.2.2 0) && (outs.get e.2.1).any (halfOf t · (i % 2) e.2.2 32)

/-- Calls one after the other, each on the results of the one before: numbers of functions and of their results. -/
def calls : Nat → List Atom → List (Nat × Nat) → List Stmt × List Atom
  | _, a, [] => ([], a)
  | s, a, (f, k) :: r => let x := calls (s + k) ((List.range' s k).map .n) r; (.app f a k :: x.1, x.2)
def pipe (n o k : Nat) (l : List (Nat × Nat)) : Fn := let x := calls n ((List.range' o k).map .n) l; ⟨n, x.1, x.2⟩

/-- What is known of a node of a scan, as a function of the index i. -/
inductive Seen where
  | less (c : W)                 -- i − c
  | zero (v : W)                 -- 0 just if i = v
  | bit (v : W) | mask (v : W)   -- 1, or all ones, if i = v, else 0
  | part (j s : Nat)             -- word j of entry i if bit i of s is set, else 0

def seenAt (k : Nat) (t : Trie Seen) : Atom → Option Seen
  | .c _ => none
  | .n i => if i = k then some (.less 0) else t.get i

def seenOf (k : Nat) (place : Nat → Nat → Nat) (column : Nat → Nat) (t : Trie Seen) : Stmt → Option Seen
  | .op .sub (.c 0) a _ => match seenAt k t a with | some (.bit v) => some (.mask v) | _ => none
  | .op .sub a (.c d) _ => match seenAt k t a with | some (.less c) => some (.less (c + d)) | _ => none
  | .op .xor a (.c d) _ => match seenAt k t a with | some (.less c) => some (.zero (c + d)) | _ => none
  | .op (.borrow 64) a (.c 1) (.c 0) => match seenAt k t a with | some (.less v) | some (.zero v) => some (.bit v) | _ => none
  | .op .and (.n a) b _ => match seenAt k t b with
    | some (.mask v) => if a < k ∧ place v.toNat (column a) = a then some (.part (column a) (2 ^ v.toNat)) else none
    | _ => none
  | .op .or a b _ => match seenAt k t a, seenAt k t b with
    | some (.part j s), some (.part j' s') => if j = j' then some (.part j (s ||| s')) else none
    | _, _ => none
  | _ => none

def seens (k : Nat) (place : Nat → Nat → Nat) (column : Nat → Nat) : List Stmt → Nat → Trie Seen → Trie Seen
  | [], _, t => t
  | s :: r, i, t => seens k place column r (i + s.width) (match seenOf k place column t s with | some x => t.set i x | none => t)

/-- For each index v < n as its last argument, g gives the l words at the places place v j. -/
def scans (g : Fn) (k n l : Nat) (place : Nat → Nat → Nat) (column : Nat → Nat) : Bool :=
  let t := seens k place column g.body g.nIn .nil
  g.nIn == k + 1 && wfBody g.nIn g.body && g.outs.length == l &&
    g.outs.zipIdx.all fun x => match seenAt k t x.1 with | some (.part j s) => j == x.2 && s % 2 ^ n == 2 ^ n - 1 | _ => false

end NistP.GoSmall.Words
