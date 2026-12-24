import Faest.Proof.ProbSim
import Selection.Spec.Seeds.Ideal
/-! The ideal world in two steps: the values that are shown, and then the hidden calls. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind
variable {lam s m : Nat}

inductive Filled (lam m : Nat) where
  | opened (v : Nat) (z : BitVec lam)
  | leaf (v : Nat) (o : Blocks lam m)
  | node (v : Nat) (l r : Filled lam m)
  | free (l r : Filled lam m)

def fill : Paths → Prog Sig.empty (Filled lam m)
  | .opened v => (bits lam).bind fun z => .pure (.opened v z)
  | .leaf v => (vec (bits lam) m).bind fun o => .pure (.leaf v o)
  | .node v l r => (fill l).bind fun a => (fill r).bind fun b => .pure (.node v a b)
  | .free l r => (fill l).bind fun a => (fill r).bind fun b => .pure (.free a b)

namespace Filled

def paths : Filled lam m → Paths
  | opened v _ => .opened v
  | leaf v _ => .leaf v
  | node v l r => .node v l.paths r.paths
  | free l r => .free l.paths r.paths

def opening : Filled lam m → Opening lam m
  | opened v z => ⟨[(v, z)], []⟩
  | leaf v o => ⟨[], [(v, o)]⟩
  | node _ l r | free l r => l.opening ++ r.opening

def shownRoot : Filled lam m → List (BitVec lam)
  | opened _ z => [z]
  | _ => []

/-- The shown blocks that are outputs of hidden calls. -/
def outs : Filled lam m → List (BitVec lam)
  | opened .. => []
  | leaf _ o => o.toList
  | node _ l r => l.shownRoot ++ r.shownRoot ++ (l.outs ++ r.outs)
  | free l r => l.outs ++ r.outs

def top : Filled lam m → Prog Sig.empty (BitVec lam)
  | opened _ z => .pure z
  | _ => bits lam

def calls (labT : Labels lam s 2) (labΛ : Labels lam s m) (salt : BitVec s) :
    Filled lam m → BitVec lam → Prog Sig.empty (List (Call lam lam))
  | opened .., _ => .pure []
  | leaf v o, k => .pure (List.zipWith (fun x y => ⟨k, x, y⟩) (labΛ salt v).toList o.toList)
  | node v l r, k => l.top.bind fun a => r.top.bind fun b =>
      (calls labT labΛ salt l a).bind fun Hl => (calls labT labΛ salt r b).bind fun Hr =>
        .pure (⟨k, (labT salt v)[0], a⟩ :: ⟨k, (labT salt v)[1], b⟩ :: (Hl ++ Hr))
  | free l r, _ => l.top.bind fun a => r.top.bind fun b =>
      (calls labT labΛ salt l a).bind fun Hl => (calls labT labΛ salt r b).bind fun Hr => .pure (Hl ++ Hr)

end Filled

abbrev Session (lam s m : Nat) := BitVec s × Filled lam m

def drawAll (ts : List Paths) : Prog Sig.empty (List (Session lam s m)) :=
  mapList (fun t => (bits s).bind fun salt => (fill t).bind fun F => .pure (salt, F)) ts

def hiddenAll (labT : Labels lam s 2) (labΛ : Labels lam s m) (vs : List (Session lam s m)) :
    Prog Sig.empty (List (Call lam lam)) :=
  (mapList (fun v => v.2.top.bind (v.2.calls labT labΛ v.1)) vs).bind fun Hs => .pure Hs.flatten

def nodeLabels (labT : Labels lam s 2) (labΛ : Labels lam s m) (salt : BitVec s) (t : Paths) :
    List (List (BitVec lam)) := labelsOf labT salt t.inner ++ labelsOf labΛ salt t.leaves

def allLabels (labT : Labels lam s 2) (labΛ : Labels lam s m) (vs : List (Session lam s m)) : List (BitVec lam) :=
  vs.flatMap fun v => (nodeLabels labT labΛ v.1 v.2.paths).flatten

def allOuts (vs : List (Session lam s m)) : List (BitVec lam) := vs.flatMap (·.2.outs)

/-- The suppositions on a list of challenges. -/
structure Good (labT : Labels lam s 2) (labΛ : Labels lam s m) (lam' τ D ν₀ qp : Nat) (ts : List Paths) : Prop where
  le : lam' ≤ lam
  length : ts.length ≤ qp
  inner : ∀ t ∈ ts, t.inner.length ≤ τ * D
  leaves : ∀ t ∈ ts, t.leaves.length ≤ τ
  apart : ∀ t ∈ ts, ∀ salt, Apart (nodeLabels labT labΛ salt t) ν₀
  spreadT : ∀ t ∈ ts, t.inner ≠ [] → Spread labT lam'
  spreadΛ : Spread labΛ lam'

end Selection.Seeds
