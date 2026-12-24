import Proof.Top.Exec
import Std.Data.HashMap
/-! # The search for hints (not trusted) -/
namespace PQ.Top
open NistP.Edge
open Isa.Sym (Trie)

def Site.key (site : Site) (s : S) : Nat := 4 * s.clock + match site with | .branch .. => 0 | .call _ => 1 | .loop _ => 2 | .again => 3

def given (t : Trie Hint) (site : Site) (s : S) (_ : S → K → Tree) : Option Hint := t.get (site.key s)

partial def jumps : Code → Bool
  | .brk | .cont | .ret _ => true
  | .seq a b | .set _ (.seq a b) => jumps a || jumps b
  | .ite a b c => jumps a || jumps b || jumps c
  | .scope _ _ _ b => jumps b
  | .loop a b => rets a || rets b
  | _ => false
where rets : Code → Bool
  | .ret _ => true
  | .seq a b | .loop a b => rets a || rets b
  | .ite a b c => rets a || rets b || rets c
  | .scope _ _ _ b => rets b
  | _ => false

partial def mentions (f : String) : Code → Bool
  | .fn g => f.isPrefixOf g
  | .set _ a | .cast _ _ a | .ret a => mentions f a
  | .seq a b | .loop a b | .call a b | .arg a b | .bin _ _ a b | .scope _ a _ b => mentions f a || mentions f b
  | .ite a b c => mentions f a || mentions f b || mentions f c
  | _ => false

partial def nested (f : String) : Code → Bool
  | .loop a b => mentions f a || mentions f b
  | .seq a b | .scope _ a _ b => nested f a || nested f b
  | .ite a b c => nested f a || nested f b || nested f c
  | _ => false

def cuts (l : Str) : List Nat := (l.foldl (fun (x : List Nat × Nat) p => ((x.2 + p.len) :: x.1, x.2 + p.len)) ([], 0)).1

def mergeStr (base : Nat) (ls : List Str) (next : Nat) : Str × Nat := Id.run do
  let l0 := ls.head!
  if ls.all (· == l0) && l0.all (·.below base) then return (l0, next)
  let cs := ls.map cuts
  let all := (cs.flatten.mergeSort).eraseReps
  let mut parts : Array (Nat × Nat × Bool) := #[]     -- start, length, whether it may grow to the left
  let mut o := 0
  let mut rest := ls
  let sets := cs.map fun l => Std.HashSet.ofList l
  for c in all do
    let xs := rest.map (·.front (c - o))
    rest := rest.map (·.back (c - o))
    if xs.all (· matches [.const ..]) && !xs.all (· == xs.head!) then
      let mut a := o
      while a < c do
        let b := min c (a / 8 * 8 + 8)
        parts := parts.push (a, b - a, false); a := b
    else parts := parts.push (o, c - o, !sets.all (·.contains o))
    o := c
  let mut out : Array Piece := #[]
  let mut next := next
  rest := ls
  for (_, n, grow) in parts do
    let xs := rest.map (·.front n)
    rest := rest.map (·.back n)
    if xs.all (· == xs.head!) && xs.head!.all (·.below base) then out := out ++ xs.head!.toArray
    else if xs.all (·.all Piece.data) then
      match out.back? with
      | some (.seg s) => if grow && base ≤ s.a then out := out.pop.push (.seg { s with n := s.n + n }) else out := out.push (.seg ⟨next, 0, n⟩); next := next + 1
      | _ => out := out.push (.seg ⟨next, 0, n⟩); next := next + 1
    else out := out.push (if xs.all (·.all Piece.plain) then .junk n else .any n)
  return (app out.toList [], next)

def mergeV (base : Nat) (vs : List V) (next : Nat) : V × Nat :=
  if vs.all (· == vs.head!) && vs.head!.below base then (vs.head!, next)
  else if vs.all (·.str.isSome) then (.sym [.seg ⟨next, 0, 8⟩], next + 1) else (.top, next)

def merge (s : S) (ends : List (V × S)) : Hint := Id.run do
  let base := s.next
  let (res, n) := mergeV base (ends.map (·.1)) base
  let mut next := n
  let mut vars := #[]
  for x in [0:s.vars.length] do
    let (v, n) := mergeV base (ends.map (·.2.vars.getD x .top)) next
    next := n
    if v != s.vars.getD x .top then vars := vars.push (x, v)
  let mut objs := #[]
  for j in [0:s.top] do
    let (l, n) := mergeStr base (ends.map fun e => ((e.2.objs.get j).map (·.l)).getD []) next
    next := n
    if some l != (s.objs.get j).map (·.l) then objs := objs.push (j, l)
  return { res, vars := vars.toList, objs := objs.toList, count := next - base, dirty := (ends.flatMap (·.2.dirty)).eraseDups }

unsafe def ends (run : S → K → Tree) (s : S) : List (Out × S) := unsafeBaseIO do
  let r ← IO.mkRef #[]
  let t := run s fun o s => unsafeBaseIO do r.modify (·.push (o, s)); pure (.leaf 0 [])
  if t matches .stuck 999999 then pure [] else pure (← r.get).toList

unsafe def turnsFrom (run : S → K → Tree) (n : Nat) (s : S) : List S :=
  n.fold (fun _ _ l => l.flatMap fun s => (ends run s).filterMap fun e => if e.1 matches .cont then some e.2 else none) [s]

/-- Pointers, constants by words and the kinds of the other pieces. -/
def outline (s : S) : Array (Nat × Nat × Piece) := Id.run do
  let mut out := #[]
  for j in [0:s.top] do
    let mut o := 0
    for p in ((s.objs.get j).map (·.l)).getD [] do
      match p with
      | .const _ n => if n ≤ 128 then for a in [0:n:8] do out := out.push (j, o + a, (p.back a).front (min 8 (n - a)))
      | .link .. => out := out.push (j, o, p)
      | _ => pure ()
      o := o + p.len
  return out

/-- Iterations before the pointers and small constants repeat, and their period. -/
unsafe def period (run : S → K → Tree) (s : S) : Nat × Nat := Id.run do
  let mut l := #[s]
  for _ in [0:72] do
    let [t] := turnsFrom run 1 l.back! | break
    l := l.push t
  let os : Array (Std.HashMap (Nat × Nat) Piece) := l.map fun t => Std.HashMap.ofList ((outline t).toList.map fun x => ((x.1, x.2.1), x.2.2))
  let val (i : Nat) (k : Nat × Nat) : Nat := match os[i]!.get? k with | some (Piece.const v _) => v | _ => 0
  let counts (k : Nat × Nat) := l.size > 1 && val 1 k > val 0 k && (List.range l.size).all fun i => val i k == val 0 k + i * (val 1 k - val 0 k)
  let sig := l.map fun t => ((outline t).filter fun x => !counts (x.1, x.2.1) && !(x.2.2 matches .link (.near ⟨_, _, _, _, _, some _⟩) ..))
  for n in [1:l.size] do
    for a in [0:n] do
      if sig[a]! == sig[n]! then return (a, n - a)
  return (0, 1)

structure Policy where
  join : List String        -- prefixes of the functions whose leaves are joined
  loops : List String       -- a loop has an invariant if its body names one of these
  long : List String        -- and needs a period
  split : List String       -- branches that name these are not joined

unsafe def search (y : Policy) (memo : IO.Ref (Std.HashMap Nat (Option Hint))) (per : IO.Ref Nat) (site : Site) (s : S) (run : S → K → Tree) :
    Option Hint := unsafeBaseIO do
  let key := site.key s
  if let some h := (← memo.get).get? key then return h
  let join (_ : Unit) : Option Hint :=
    let e := ends run (tick s 1)
    if e.isEmpty then none else some (merge s (e.map fun x => (match x.1 with | .ok v => v | _ => .top, x.2)))
  let h ← match site with
    | .branch a b => pure (if jumps a || jumps b || y.split.any (fun f => f == "*" || mentions f a || mentions f b) then none else join ())
    | .call f => pure (if y.long.any (·.isPrefixOf f) then
        some { merge s ((ends run (tick s 1)).filterMap fun x => if x.1 matches .ok (.k 0) then some (.k 0, x.2) else none) with only := true }
      else if y.join.any (·.isPrefixOf f) then join () else none)
    | .loop c =>
      if y.long.any (mentions · c) then
        let (a, p) := period run (tick s 5)
        per.set p
        pure (some { res := .void, vars := [], objs := [], count := 0, turns := a })
      else if y.loops.any (fun f => mentions f c && !nested f c && !mentions "kem_more" c) then per.set 1; pure (some { res := .void, vars := [], objs := [], count := 0 }) else pure none
    | .again =>
      let p ← per.get
      let mut h : Hint := { res := .void, vars := [], objs := [], count := 0, dirty := s.dirty }
      let mut seen := [(V.void, s)]
      let keep ← memo.get
      for _ in [0:6] do
        memo.set keep
        seen := seen ++ (turnsFrom run p (h.state s)).map (.void, ·)
        let h' := merge s seen
        if h'.vars == h.vars && h'.objs == h.objs && h'.dirty == h.dirty then break
        h := h'
      memo.set keep
      pure (some { h with turns := p - 1 })
  memo.modify (·.insert key h)
  return h

unsafe def findHints (y : Policy) (E : Env) (fs : List (String × Func)) (g : Sig) (F : Func) : IO (List (Nat × Hint) × Tree) := do
  let memo ← IO.mkRef {}
  let per ← IO.mkRef 1
  let t ← IO.lazyPure fun _ => whole { E with hint := search y memo per } fs g F
  let used ← IO.mkRef ({} : Std.HashMap Nat Hint)
  let all ← memo.get
  let t' ← IO.lazyPure fun _ => whole { E with hint := fun site s _ => unsafeBaseIO do
    let h := (all.get? (site.key s)).join
    if let some x := h then used.modify (·.insert (site.key s) x)
    pure h } fs g F
  pure ((← used.get).toList, if t matches .stuck 999999 then t else t')

/-- The functions that `f` reaches, callers first. -/
partial def reached (P : Program) (E : Env) (f : String) : List (String × Func) :=
  let rec names : Code → List String
    | .fn g => [g]
    | .set _ a | .cast _ _ a | .ret a | .load _ a => names a
    | .seq a b | .loop a b | .call a b | .arg a b | .bin _ _ a b | .scope _ a _ b | .step _ _ a b | .narrow a b | .store _ a b => names a ++ names b
    | .ite a b c | .copy _ a b c | .fill a b c => names a ++ names b ++ names c
    | _ => []
  let rec go (todo seen : List String) : List String := match todo with
    | [] => seen
    | g :: r => if seen.contains g then go r seen else go ((((P.funcs.lookup g).map (names ·.body)).getD []) ++ r) (g :: seen)
  let seen := go [f] []
  let _ := E
  P.funcs.reverse.filter fun e => seen.contains e.1 && e.1 != f

partial def Tree.text (t : Tree) (ind : String := "") (n : Nat := 0) : String :=
  let str (l : Str) := String.intercalate "+" (l.map fun
    | .const v k => s!"c{if k > 16 && v != 0 then "*" else toString v}:{k}" | .seg s => s!"{s.a}[{s.lo}:{s.n}]" | .junk k => s!"j{k}" | .any k => s!"any{k}" | .link .. => "ptr")
  let inp : In → String | .part l none _ => str l | .part l (some x) k => s!"({str l})@{x.s.a}[{x.s.lo}]:{k}" | .whole a => s!"all{a}"
  match t with
  | .leaf c v => s!"{ind}leaf {c} {v.map str}\n"
  | .call g i r => s!"{ind}call {g} {(i.take 9).map inp}\n" ++ r.text ind n
  | .bin o _ a b r => s!"{ind}bin {repr o} {str a} {str b}\n" ++ r.text ind n
  | .cast _ _ a r => s!"{ind}cast {str a}\n" ++ r.text ind n
  | .test c a b => s!"{ind}test {str c}\n" ++ a.text (ind ++ "| ") n ++ s!"{ind}else\n" ++ b.text (ind ++ "| ") n
  | .upTo x _ r => s!"{ind}upTo {str [.seg x]}\n" ++ r.text ind n
  | .sub a r => s!"{ind}sub\n" ++ a.text (ind ++ "  ") n ++ r.text ind n
  | .most c a r => s!"{ind}most {c}\n" ++ a.text (ind ++ "  ") n ++ r.text ind n
  | .loop c i b => s!"{ind}loop {c} {i.map str}\n" ++ b.text (ind ++ "  ") n
  | .stuck k => s!"{ind}STUCK {k}\n"

end PQ.Top
