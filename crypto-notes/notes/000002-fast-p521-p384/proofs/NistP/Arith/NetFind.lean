import NistP.Arith.Net
/-! # Search for the steps that `Net.checkFn` wants (not trusted) -/
namespace NistP.Arith.Net
open Isa Isa.Sym

partial def egcd (a b : Int) : Int × Int × Int :=
  if b = 0 then (a, 1, 0) else let (g, x, y) := egcd b (a % b); (g, y, x - (a / b) * y)

def centre (m : Nat) (x : Int) : Int := let r := x % m; if 2 * r > m then r - m else r

/-- `a` as a linear form in the variables, the latest that fit first. -/
partial def express (m : Nat) (vars : List NF) (a : NF) : Except String Lin := do
  let mut rest : NF := ⟨addTerms 1 a.terms [], a.c⟩
  let mut out : List (Nat × Int) := []
  let vs := vars.zipIdx.reverse
  for _ in [0:64] do
    match rest.terms.find? (·.2.2 % (m : Int) != 0) with
    | none => return ⟨out.reverse, centre m rest.c⟩
    | some (k, lo, w) =>
      let cands := vs.filterMap fun (b, i) =>
        (addTerms 1 b.terms []).find? (fun t => t.1 == k && t.2.1 == lo && t.2.2 % (m : Int) != 0) |>.map fun t =>
          let c := centre m (w * (egcd (t.2.2 % (m : Int)) m).2.1)
          let r : NF := ⟨addTerms (-c) b.terms rest.terms, rest.c - c * b.c⟩
          (i, c, r, (r.terms.filter (·.2.2 % (m : Int) != 0)).length)
      match cands.foldl (fun (best : Option _) x => match best with
          | some y => if x.2.2.2 < y.2.2.2 then some x else best
          | none => some x) none with
      | none => throw s!"node {k} (lower end {lo}) is in no element"
      | some (i, c, r, _) => rest := r; out := (i, c) :: out
  throw "no linear form"

def explain (s : St) (d : Side) (at' : List Atom) : String := Id.run do
  let mut r := ""
  for e in d.words do
    if !wordOk s.rng at' d.words e.1 then
      let have' := match (listAt at' e.1).getD (.c 0) with
        | .n k => s!"{repr (rngOf s.rng k)}"
        | .c v => s!"constant {v}"
      r := r ++ s!"\n  word {e.1}: wanted {repr e.2}, known {have'}"
  for (e, k) in d.sums.zipIdx do
    if !((toNF s.rng at' d.words e.1).any (sumOk s · e.2)) then r := r ++ s!"\n  sum {k}"
  for (e, k) in d.rels.zipIdx do
    if !((toRE s.rng at' d.words e.1).any fun a => s.rels.any (fun x => x.1 == a && e.2.lo ≤ x.2.lo && x.2.hi ≤ e.2.hi)) then
      r := r ++ s!"\n  relation {k}"
  for (e, k) in d.dvds.zipIdx do
    if !((toRE s.rng at' d.words e.1).any (dvdOk s · e.2)) then r := r ++ s!"\n  divisibility {k}"
  pure r

def args (m : Nat) (s : St) (d : Side) (at' : List Atom) (what : String) : Except String (List Lin) := do
  let some l := toNFs s.rng at' d.words d.elems | throw s!"{what}: a word of an element has another range{explain s d at'}"
  let a ← l.zipIdx.mapM fun (x, k) => (express m s.vars x).mapError (s!"{what}, element {k}: " ++ ·)
  if !need m s d at' a then throw s!"{what}: not met:{explain s d at'}"
  pure a

/-- The steps, the results and the numbers of results for `checkFn`. -/
def find (m : Nat) (sides : List (Side × Side)) (i o : Side) (g : Fn) :
    Except String (List FStep × List Lin × List Nat) := do
  let some s0 := learn ⟨Trie.empty, [], [], [], []⟩ i ((List.range g.nIn).map .n) | throw "inputs"
  let mut s := s0
  let mut k := g.nIn
  let mut fs := #[]
  let mut lens := Array.replicate sides.length 0
  for st in g.body do
    if let .app f a n := st then
      let some (di, d) := sides[f]? | throw s!"no sides for function {f}"
      let l ← args m s di a s!"call {fs.size} (function {f})"
      fs := fs.push (⟨f, l, s.vars.length, d.elems.length⟩ : FStep)
      lens := lens.set! f n
      let some s' := learn s d ((List.range n).map fun j => .n (k + j)) | throw s!"call {fs.size}: results"
      s := s'
    k := k + st.width
  pure (fs.toList, ← args m s o g.outs "results", lens.toList)

end NistP.Arith.Net
