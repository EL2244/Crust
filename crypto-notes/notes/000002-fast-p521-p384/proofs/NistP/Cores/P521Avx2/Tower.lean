import NistP.Cores.P521Avx2.Narrow
import NistP.Arith.Hint.Text
import NistP.Arith.CertData
import NistP.Word.Table
/-!
# A family of functions on halves, with their specifications

The tools write which words are split, the specifications and the certificates as text; all is checked here.
-/
namespace NistP.Halves
open Isa Isa.Sym NistP.Word Isa.Word NistP.Arith

/-- Function `g` is function `f` on halves. -/
structure Split where
  f : Nat
  g : Nat
  si : List Nat
  so : List Nat
  deriving Inhabited, DecidableEq

def Split.ofText (s : String) : List Split :=
  (s.splitOn "\n").filterMap fun l => match l.splitOn " " with
    | [_, f, g, a, b] => some ⟨f.toNat!, g.toNat!, a.toList.tail.map (·.toNat - 48), b.toList.tail.map (·.toNat - 48)⟩
    | _ => none

def Split.fn (s : Split) : Fn := onHalves s.f s.si s.so

def wrappers : List Split → Sym.Trie Fn
  | [] => .nil
  | s :: r => (wrappers r).set s.f (onWords s.g s.si s.so)

def splitsOk (t : Table) (l : List Split) : Bool :=
  l.all fun s => t[s.g]? == some (some s.fn) &&
    match t[s.f]? with
    | some (some k) => k.nIn == s.si.length && k.outs.length == s.so.length && roundTrip s.f s.g s.si s.so
    | _ => false

/-- The body of `s.g`, from the body `k` of `s.f`. -/
def Split.body (w : Sym.Trie Fn) (k : Fn) (s : Split) : Option Fn := clean true (w.set s.f k) 9 s.fn

/-- A specification of the function on halves number `g`; `uses` are numbers of earlier items. -/
structure Item where
  g : Nat
  spec : Spec
  uses : List Nat
  cert : Cert
  deriving Inhabited

/-- From the names of the functions on halves and the texts of specifications and certificates. -/
def Item.ofTexts (names : String) (l : List (String × String)) : List Item :=
  let num := fun (n : String) => ((names.splitOn "\n").findSome? fun x => match x.splitOn " " with
    | [a, _, g, _, _] => if a = n then some g.toNat! else none
    | _ => none).getD 0
  let jobs := l.map fun e => match Hint.parseJobs e.1 with
    | .ok a => a.getD 0 default
    | .error _ => default
  (jobs.zip l).map fun (j, e) => ⟨num j.fn, j.spec, j.uses.map fun u => jobs.findIdx (·.name == u), Cert.ofText e.2⟩

def Item.ok (ks : Nat → Option Fn) (l : List Split) (done : List (Nat × Spec)) (x : Item) : Bool :=
  match l.find? (·.g == x.g) with
  | some s =>
    match (ks s.f).bind (s.body (wrappers l)) with
    | some b => Arith.check x.spec (x.uses.filterMap (done[·]?)) b x.cert.cmds x.cert.final &&
        x.spec.inp.elems.length == x.spec.prog.nIn
    | none => false
  | none => false

def itemsOk (ks : Nat → Option Fn) (l : List Split) : List (Nat × Spec) → List Item → Bool
  | _, [] => true
  | done, x :: r => x.ok ks l done && itemsOk ks l (done ++ [(x.g, x.spec)]) r

end NistP.Halves
