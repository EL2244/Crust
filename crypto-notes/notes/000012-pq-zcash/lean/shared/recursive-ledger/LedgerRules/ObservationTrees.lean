/-
  Observation trees, compared up to renaming of words and order inside sets.
  Obs.canon is meant as a complete invariant for Obs.Iso, and canonSlow is its brute-force form. Completeness is not proved, so MachinePrivacy, which compares these codes, is a test and not a proof.
-/
import Std.Data.HashMap

namespace LedgerRules

/-- What a party sees: public numbers, opaque words, ordered tuples, unordered multisets. -/
inductive Obs (α : Type) where
  | num (n : Nat)
  | word (a : α)
  | tup (tag : Nat) (xs : List (Obs α))
  | set (xs : List (Obs α))
  deriving Inhabited, Repr

namespace Obs
variable {α β : Type}

mutual
def bind (f : α → Obs β) : Obs α → Obs β
  | num n => num n
  | word a => f a
  | tup t xs => tup t (bindL f xs)
  | set xs => set (bindL f xs)
def bindL (f : α → Obs β) : List (Obs α) → List (Obs β)
  | [] => []
  | x :: xs => bind f x :: bindL f xs
end

def map (f : α → β) (x : Obs α) : Obs β := x.bind (fun a => word (f a))

mutual
def wordsAcc : Obs α → List α → List α
  | num _, acc => acc
  | word a, acc => a :: acc
  | tup _ xs, acc => wordsAccL xs acc
  | set xs, acc => wordsAccL xs acc
def wordsAccL : List (Obs α) → List α → List α
  | [], acc => acc
  | x :: xs, acc => wordsAcc x (wordsAccL xs acc)
end

/-- The word leaves, left to right, with repeats. -/
def words (x : Obs α) : List α := wordsAcc x []

mutual
def size : Obs α → Nat
  | num _ => 1
  | word _ => 1
  | tup _ xs => 1 + sizeL xs
  | set xs => 1 + sizeL xs
def sizeL : List (Obs α) → Nat
  | [] => 0
  | x :: xs => size x + sizeL xs
end

mutual
/-- Equal up to the order of the children of set nodes. -/
inductive Shuf : Obs α → Obs α → Prop
  | num (n : Nat) : Shuf (num n) (num n)
  | word (a : α) : Shuf (word a) (word a)
  | tup (t : Nat) {xs ys : List (Obs α)} : ShufL xs ys → Shuf (tup t xs) (tup t ys)
  | set {xs zs ys : List (Obs α)} : List.Perm xs zs → ShufL zs ys → Shuf (set xs) (set ys)
inductive ShufL : List (Obs α) → List (Obs α) → Prop
  | nil : ShufL [] []
  | cons {x y : Obs α} {xs ys : List (Obs α)} : Shuf x y → ShufL xs ys → ShufL (x :: xs) (y :: ys)
end

/-- Specification: equal up to an injective renaming of words and the order inside sets. -/
def Iso (x : Obs α) (y : Obs β) : Prop :=
  ∃ f : α → β, (∀ a ∈ x.words, ∀ b ∈ x.words, f a = f b → a = b) ∧ Shuf (x.map f) y

/-- Lexicographic comparison of arrays of numbers. -/
def cmpArr (a b : Array Nat) : Ordering := Id.run do
  let n := min a.size b.size
  for i in [0:n] do
    let x := a[i]!
    let y := b[i]!
    if x < y then return .lt
    if y < x then return .gt
  return compare a.size b.size

/-! ### Reference: brute force over all orders -/

def insertAll {γ : Type} (x : γ) : List γ → List (List γ)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms {γ : Type} : List γ → List (List γ)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

mutual
/-- Every way of ordering the children of every set node. -/
def orders : Obs α → List (Obs α)
  | num n => [num n]
  | word a => [word a]
  | tup t xs => (ordersL xs).map (tup t)
  | set xs => ((ordersL xs).flatMap perms).map set
def ordersL : List (Obs α) → List (List (Obs α))
  | [] => [[]]
  | x :: xs =>
    let r := ordersL xs
    (orders x).flatMap (fun y => r.map (y :: ·))
end

mutual
/-- Self-delimiting code of an ordered tree, words numbered by first occurrence. -/
def code [BEq α] : Obs α → Array Nat × Array α → Array Nat × Array α
  | num n, (o, s) => ((o.push 0).push n, s)
  | word a, (o, s) =>
    match s.idxOf? a with
    | some k => ((o.push 2).push k, s)
    | none => ((o.push 2).push s.size, s.push a)
  | tup t xs, (o, s) => codeL xs (((o.push 3).push t).push xs.length, s)
  | set xs, (o, s) => codeL xs ((o.push 4).push xs.length, s)
def codeL [BEq α] : List (Obs α) → Array Nat × Array α → Array Nat × Array α
  | [], st => st
  | x :: xs, st => codeL xs (code x st)
end

/-- The least code over all orders. Exponential. -/
def canonSlow [BEq α] (x : Obs α) : Array Nat :=
  (orders x).foldl (fun best y =>
    let c := (code y (#[], #[])).1
    if best.isEmpty || cmpArr c best == .lt then c else best) #[]

/-! ### Fast canonical form -/

namespace Canon

/-- Preorder arrays. kind: 0 num, 1 word that occurs once, 2 repeated word, 3 tup, 4 set.
    first, last: positions of a word; nxt: next position of the same word (0 = none). -/
structure Flat where
  kind : Array Nat
  val : Array Nat
  par : Array Nat
  idx : Array Nat
  size : Array Nat
  nxt : Array Nat
  first : Array Nat
  last : Array Nat
  deriving Inhabited

structure Build (α : Type) [BEq α] [Hashable α] where
  pos : Nat
  kind : Array Nat
  val : Array Nat
  par : Array Nat
  idx : Array Nat
  size : Array Nat
  nxt : Array Nat
  first : Array Nat
  last : Array Nat
  m : Std.HashMap α Nat

mutual
@[specialize] def flat [BEq α] [Hashable α] : Obs α → Nat → Nat → Build α → Build α
  | .num n, p, i, ⟨pos, kind, val, par, idx, size, nxt, first, last, m⟩ =>
    ⟨pos + 1, kind, val.set! pos n, par.set! pos p, idx.set! pos i, size, nxt, first, last, m⟩
  | .word a, p, i, ⟨pos, kind, val, par, idx, size, nxt, first, last, m⟩ =>
    let nw := first.size
    match m.getThenInsertIfNew? a nw with
    | (none, m) =>
      ⟨pos + 1, kind.set! pos 1, val.set! pos nw, par.set! pos p, idx.set! pos i, size, nxt,
        first.push pos, last.push pos, m⟩
    | (some w, m) =>
      let l := last[w]!
      ⟨pos + 1, (kind.set! l 2).set! pos 2, val.set! pos w, par.set! pos p, idx.set! pos i, size,
        nxt.set! l pos, first, last.set! w pos, m⟩
  | .tup t xs, p, i, ⟨pos, kind, val, par, idx, size, nxt, first, last, m⟩ =>
    let b := flatL xs pos 1 1
      ⟨pos + 1, kind.set! pos 3, val.set! pos t, par.set! pos p, idx.set! pos i, size, nxt, first, last, m⟩
    { b with size := b.size.set! pos (b.pos - pos) }
  | .set xs, p, i, ⟨pos, kind, val, par, idx, size, nxt, first, last, m⟩ =>
    let b := flatL xs pos 0 0
      ⟨pos + 1, kind.set! pos 4, val, par.set! pos p, idx.set! pos i, size, nxt, first, last, m⟩
    { b with size := b.size.set! pos (b.pos - pos) }
@[specialize] def flatL [BEq α] [Hashable α] : List (Obs α) → Nat → Nat → Nat → Build α → Build α
  | [], _, _, _, b => b
  | x :: xs, p, i, step, b => flatL xs p (i + step) step (flat x p i b)
end

@[specialize] def flatten [BEq α] [Hashable α] (x : Obs α) : Flat :=
  let n := x.size
  let z := Array.replicate n 0
  let b := flat x 0 0 ⟨0, z, z, z, z, .replicate n 1, z, .mkEmpty (n / 2), .mkEmpty (n / 2),
    .emptyWithCapacity (n / 4)⟩
  ⟨b.kind, b.val, b.par, b.idx, b.size, b.nxt, b.first, b.last⟩

@[inline] def mix (a b : UInt32) : UInt32 :=
  let x : UInt64 := (a.toUInt64 <<< 32) ||| b.toUInt64
  let x := (x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9 + 0x9E3779B97F4A7C15
  let x := (x ^^^ (x >>> 32)) * 0x94D049BB133111EB
  (x >>> 32).toUInt32

/-- Bottom-up hash of every node under a colouring of the words. Invariant under Iso. -/
def up (f : Flat) (col : Array UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, h => h
  | i + 1, h =>
    let k := f.kind[i]!
    let v : UInt32 := if k == 2 then col[f.val[i]!]! else if k == 1 then 0 else f.val[i]!.toUInt32
    let x := mix (v * 8 + k.toUInt32) h[i]!
    let h := h.set! i x
    if i == 0 then h else
      let p := f.par[i]!
      up f col i (h.set! p (h[p]! + mix x f.idx[i]!.toUInt32))

/-- New colour of a word: old colour and the multiset of contexts in which it occurs.
    On entry h holds node hashes; it is overwritten, top down, by context hashes. -/
def down (f : Flat) (i : Nat) (h col : Array UInt32) : Nat → Array UInt32
  | 0 => col
  | fuel + 1 =>
    let k := f.kind[i]!
    if k < 2 then down f (i + 1) h col fuel else
      let c := mix h[f.par[i]!]! f.idx[i]!.toUInt32
      if k == 2 then
        let w := f.val[i]!
        down f (i + 1) h (col.set! w (col[w]! + c)) fuel
      else down f (i + 1) (h.set! i (mix c h[i]!)) col fuel

structure Ctx where
  f : Flat
  h : Array UInt32
  /-- children of each set node, sorted by hash -/
  kids : Array (Array Nat)

/-- Search state: the least code so far, and every numbering (0 = not yet numbered) that gives it. -/
structure S where
  out : Array Nat
  next : Nat
  ren : Array Nat
  more : List (Array Nat)
  deriving Inhabited

/-- What is still to be coded after the current node. -/
inductive Todo where
  | done
  | greedy
  | tup (j hi : Nat) (rest : Todo)
  | set (i a : Nat) (rest : Todo)
  | grp (g : List Nat) (rest : Todo)

@[inline] def Todo.isGreedy : Todo → Bool
  | .greedy => true
  | _ => false

/-- 0: every word below i is numbered; 1: the others occur only below i; 2: neither. -/
def openness (f : Flat) (i : Nat) (ren : Array Nat) : Nat := Id.run do
  let hi := i + f.size[i]!
  let mut r := 0
  for j in [i:hi] do
    if f.kind[j]! == 2 then
      let w := f.val[j]!
      if ren[w]! == 0 then
        if f.first[w]! ≥ i && f.last[w]! < hi then r := 1 else return 2
  return r

/-- Forget the numbers of words that occur only below i (they are never read again). -/
def forget (f : Flat) (i : Nat) (ren : Array Nat) : Array Nat := Id.run do
  let hi := i + f.size[i]!
  let mut ren := ren
  for j in [i:hi] do
    if f.kind[j]! == 2 then
      let w := f.val[j]!
      if f.first[w]! ≥ i && f.last[w]! < hi && ren[w]! != 1 then ren := ren.set! w 1
  return ren

/-- The two chains of occurrences sit side by side in the same set nodes. -/
partial def twinAt (f : Flat) (p q : Nat) : Bool :=
  if p == 0 || q == 0 then p == q
  else f.par[p]! == f.par[q]! && f.kind[f.par[p]!]! == 4 && twinAt f f.nxt[p]! f.nxt[q]!

/-- Swapping the two words is an automorphism that fixes every other word. -/
def twin (f : Flat) (a b : Nat) : Bool := a == b || twinAt f f.first[a]! f.first[b]!

def dedupe {γ : Type} [BEq γ] (l : List γ) : List γ :=
  match l with
  | [] => []
  | [x] => [x]
  | _ => l.eraseDups

mutual
partial def enc (c : Ctx) (i : Nat) (todo : Todo) (s : S) : S :=
  let k := c.f.kind[i]!
  if k == 0 then { s with out := s.out.push (8 * c.f.val[i]!) }
  else if k == 1 then { s with out := s.out.push 1 }
  else if k == 2 then
    let w := c.f.val[i]!
    match s with
    | ⟨out, next, ren, []⟩ =>
      let r := ren[w]!
      if r == 0 then ⟨out.push (8 * next + 2), next + 1, ren.set! w next, []⟩
      else ⟨out.push (8 * r + 2), next, ren, []⟩
    | ⟨out, next, ren, more⟩ =>
      let all := ren :: more
      let m := all.foldl (fun m r => let x := r[w]!; if x != 0 && x < m then x else m) next
      let keep := if m == next then all.map (·.set! w next) else all.filter (·[w]! == m)
      ⟨out.push (8 * m + 2), if m == next then next + 1 else next, keep.head!, keep.tail⟩
  else if k == 3 then
    encTup c (i + 1) (i + c.f.size[i]!) todo
      { s with out := (s.out.push (8 * c.f.val[i]! + 3)).push c.f.size[i]! }
  else
    match encSet c i 0 todo { s with out := s.out.push (8 * c.f.size[i]! + 4) } with
    | ⟨out, next, ren, []⟩ => ⟨out, next, ren, []⟩
    | ⟨out, next, ren, more⟩ =>
      let all := dedupe ((ren :: more).map (forget c.f i))
      ⟨out, next, all.head!, all.tail⟩

partial def encTup (c : Ctx) (j hi : Nat) (todo : Todo) (s : S) : S :=
  if j < hi then
    let sz := c.f.size[j]!
    let j' := j + sz
    encTup c j' hi todo (enc c j (if sz == 1 || todo.isGreedy then todo else .tup j' hi todo) s)
  else s

partial def encSet (c : Ctx) (i a : Nat) (todo : Todo) (s : S) : S :=
  let ks := c.kids[i]!
  let n := ks.size
  if a < n then
    let ja := ks[a]!
    let ha := c.h[ja]!
    let b := Id.run do
      let mut b := a + 1
      while b < n && c.h[ks[b]!]! == ha do b := b + 1
      return b
    let rest := if todo.isGreedy then todo else .set i b todo
    if b == a + 1 then encSet c i b todo (enc c ja rest s)
    else if b == a + 2 && c.f.size[ja]! == 1 then encSet c i b todo (two c ja ks[a + 1]! rest s)
    else encSet c i b todo (group c (ks.extract a b).toList rest s)
  else s

/-- Short cut for a tie between two leaves. -/
partial def two (c : Ctx) (p q : Nat) (todo : Todo) (s : S) : S :=
  let kp := c.f.kind[p]!
  let kq := c.f.kind[q]!
  if kp == 1 && kq == 1 then { s with out := (s.out.push 1).push 1 }
  else if kp == 2 && kq == 2 && s.more.isEmpty then
    let rp := s.ren[c.f.val[p]!]!
    let rq := s.ren[c.f.val[q]!]!
    if rp == 0 && rq == 0 then
      if todo.isGreedy || twin c.f c.f.val[p]! c.f.val[q]! then enc c q todo (enc c p todo s)
      else group c [p, q] todo s
    else if rq == 0 || (rp != 0 && rp ≤ rq) then enc c q todo (enc c p todo s)
    else enc c p todo (enc c q todo s)
  else group c [p, q] todo s

/-- One admissible way to code the rest. Two states with equal prefix and equal rest differ by an automorphism. -/
partial def finish (c : Ctx) (todo : Todo) (s : S) : S :=
  match todo with
  | .done | .greedy => s
  | .tup j hi rest => finish c rest (encTup c j hi .greedy s)
  | .set i a rest => finish c rest (encSet c i a .greedy s)
  | .grp g rest => finish c rest (group c g .greedy s)

/-- Children of a set node with equal hash: take the least code over their orders. -/
partial def group (c : Ctx) (g : List Nat) (todo : Todo) (s : S) : S := Id.run do
  let ⟨out, next, ren, more⟩ := s
  let all := ren :: more
  if all.all (fun r => g.all (fun j => openness c.f j r == 0)) then
    -- no new word: the codes do not depend on the order
    let mut best : Array Nat := #[]
    let mut keep : List (Array Nat) := []
    for r in all do
      let es := g.toArray.map (fun j => (enc c j .greedy ⟨.mkEmpty (2 * c.f.size[j]! + 2), next, r, []⟩).out)
      let e := (es.insertionSort (fun x y => cmpArr x y == .lt)).foldl (· ++ ·) #[]
      match (if keep.isEmpty then Ordering.lt else cmpArr e best) with
      | .lt => best := e; keep := [r]
      | .eq => keep := r :: keep
      | .gt => pure ()
    return ⟨out ++ best, next, keep.head!, keep.tail⟩
  let greedy := todo.isGreedy
  let mut out := out
  let mut next := next
  let mut cur : List (Array Nat × List Nat) := all.map (fun r => (r, g))
  for _ in g do
    let mut best : Array Nat := #[]
    let mut bestNext := next
    let mut nxt : List (Array Nat × List Nat) := []
    for (r, rem) in cur do
      let mut selfSeen := false
      let mut seen : List Nat := []
      for j in rem do
        if c.f.kind[j]! == 2 && r[c.f.val[j]!]! == 0 then
          let w := c.f.val[j]!
          if seen.any (twin c.f w) then continue
          seen := w :: seen
        let rem' := rem.erase j
        let t := enc c j (if greedy then todo else .grp rem' todo) ⟨.mkEmpty (2 * c.f.size[j]! + 2), next, r, []⟩
        let o := if nxt.isEmpty then Ordering.lt else cmpArr t.out best
        if o == .gt then continue
        if greedy then
          if o == .lt then
            best := t.out; bestNext := t.next; nxt := [(t.ren, rem')]
          continue
        if o == .lt then
          best := t.out; bestNext := t.next; nxt := []; selfSeen := false
        if openness c.f j r ≤ 1 then
          if selfSeen then continue
          selfSeen := true
          nxt := (r, rem') :: nxt
        else
          for r' in t.ren :: t.more do
            nxt := (forget c.f j r', rem') :: nxt
    out := out ++ best
    next := bestNext
    cur := dedupe nxt
    if cur.length > 3 then
      let mut seenRest : List (Array Nat) := []
      let mut keep : List (Array Nat × List Nat) := []
      for (r, rem) in cur do
        let e := (finish c (.grp rem todo) ⟨.mkEmpty (2 * c.h.size), next, r, []⟩).out
        if !seenRest.contains e then
          seenRest := e :: seenRest
          keep := (r, rem) :: keep
      cur := keep
  let keep := cur.map (·.1)
  return ⟨out, next, keep.head!, keep.tail⟩
end

def run (f : Flat) (rounds : Nat) : Array Nat := Id.run do
  let n := f.kind.size
  let nw := f.first.size
  let mut col : Array UInt32 := Array.replicate nw 0
  let mut h := up f col n (Array.replicate n 0)
  if f.first != f.last then
    for _ in [0:rounds] do
      col := down f 1 h col (n - 1)
      h := up f col n (Array.replicate n 0)
  let mut kids : Array (Array Nat) := Array.replicate n #[]
  for i in [0:n] do
    if f.kind[i]! == 4 then
      let hi := i + f.size[i]!
      let mut ks : Array Nat := .mkEmpty 4
      let mut j := i + 1
      while j < hi do
        ks := ks.push j
        j := j + f.size[j]!
      kids := kids.set! i (ks.insertionSort (fun a b => h[a]! < h[b]!))
  return (enc ⟨f, h, kids⟩ 0 .done ⟨Array.mkEmpty (2 * n + 8), 2, Array.replicate nw 0, []⟩).out

end Canon

/-- Invariant for Iso, complete by assumption (not proved), with a chosen number of refinement rounds (compare only equal rounds). -/
@[specialize] def canonN [BEq α] [Hashable α] (rounds : Nat) (x : Obs α) : Array Nat :=
  Canon.run (Canon.flatten x) rounds

/-- Invariant for Iso, complete by assumption (not proved): the least self-delimiting code over the orders that sort set children by an invariant hash. -/
@[specialize] def canon [BEq α] [Hashable α] (x : Obs α) : Array Nat := canonN 2 x

end Obs
end LedgerRules
