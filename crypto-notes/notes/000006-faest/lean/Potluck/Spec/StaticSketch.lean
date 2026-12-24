import Potluck.Spec.StaticGame
import Faest.Spec.Instances
/-!
# Two ways in which the implementation saves space

It can share a sketch of the tree in the place of its nodes, and it opens each sharing in a normal form.
The propositions are proved in `Potluck/Static/Checks.lean`.
-/
namespace Faest.Static

/-! ## The sketch -/
namespace Sketch

/-- Layer `h` has the inner nodes from `edge (h + 1)` up to but excluding `edge h = ⌈L / 2^h⌉ - 1`. -/
def edge (P : Params) (h : Nat) : Nat := (P.L - 1) / 2 ^ h
def layer (P : Params) (h : Nat) : List Nat := List.range' (edge P (h + 1)) (edge P h - edge P (h + 1))
/-- The layers, from the root down. -/
def heights (P : Params) : List Nat := (List.range ((P.L - 1).log2 + 1)).reverse
/-- The most nodes of a layer that a challenge can hide. -/
def rank (P : Params) (h : Nat) : Nat := min (edge P h - edge P (h + 1)) P.tau
/-- The number of entries of the sketch. -/
def width (P : Params) : Nat := ((heights P).map fun h => 2 * rank P h).sum

variable (G : Group)

def X : G.K := ⟨2⟩
/-- The point `x_a` of node `a` of layer `h`. -/
def point (h a : Nat) : G.K := X G ^ (a - edge G.C.P (h + 1))

/-- Entry `j` of `f h b`, for each layer `h`, each `j` below its rank and each side `b`, in that order; then zeros. -/
def layout (f : (h b : Nat) → List G.K) : G.Nodes :=
  let entries := (heights G.C.P).flatMap fun h =>
    let (left, right) := (f h 0, f h 1)
    (List.range (rank G.C.P h)).flatMap fun j => [left.getD j 0, right.getD j 0]
  Vector.ofFn fun n => entries.getD n 0

/-- `Σ x_a^j k_{2a+1+b}` over the nodes `a` of layer `h`, by Horner's rule. -/
def syndrome (v : G.Nodes) (h b j : Nat) : G.K :=
  let step := X G ^ j
  (layer G.C.P h).foldr (fun a acc => v.getD (2 * a + b) 0 + acc * step) 0

/-- The coefficients, lowest first, of `∏ (Z + x_a)` over the hidden nodes `a ≠ p` of layer `h`. -/
def locator (δ : G.C.Chal) (h p : Nat) : List G.K :=
  (((layer G.C.P h).filter (G.C.hidden δ)).erase p).foldr
    (fun a n => let x := point G h a; addCoeffs (n.map (x * ·)) (0 :: n)) [1]

end Sketch

open Sketch in
/-- The row of the revealed node `c = 2p + 1 + b` applies the locator of `p` to side `b` of the layer of `p`. -/
def Code.sketch (G : Group) : Code G where
  encode v := layout G fun h b => (List.range (rank G.C.P h)).map (syndrome G v h b)
  rows ch3 := (G.C.revealed (ch3.setWidth _)).map fun c => layout G fun h b =>
    if b = (c - 1) % 2 ∧ (c - 1) / 2 ∈ layer G.C.P h then locator G (ch3.setWidth _) h ((c - 1) / 2) else []

/-- The sketch is shorter than the table, so `layout` cuts nothing off. -/
def SketchFits : Prop := (∀ s : ParamSet, Sketch.width s.params ≤ 2 * s.params.L - 2) ∧
  Sketch.width ParamSet.em128f.params = 272 ∧ Sketch.width ParamSet.em128s.params = 262

/-- Both codes meet the hypothesis of the theorem. -/
def CodesAreSafe : Prop := ∀ s T skWithX n t f records,
  let G : Group := ⟨faest s T skWithX, n, t, f, records⟩
  (Code.table G).Safe ∧ (Code.sketch G).Safe

/-- With the table, Round 2 is that of `Protocol.lean`. -/
def TableIsFigure : Prop := ∀ (G : Group) ch3 v, (Code.table G).release ch3 v = G.select v ch3

/-! ## The normal form -/

/-- Add to the masked shares `M` the polynomial of degree below `t` that vanishes at 0 and equals `M` on `head`. -/
def normalise (G : Group) {m : Nat} (head : Vector G.Party (G.t - 1)) (M : G.Party → Vector G.K m) (i : G.Party) :
    Vector G.K m :=
  Vector.ofFn fun c => (M i)[c] + GF.sumOver fun p : Fin (G.t - 1) => (M head[p])[c] * GF.prodOver fun o =>
    let root := if o = p then 0 else G.point head[o]
    (root + G.point i) * (root + G.point head[p]).inverse

/-- The implementation shares `x` with coefficients `r'` such that the shares of the first `t - 1` signers equal their
pads. Such coefficients exist, and what it then opens is `normalise` of what `maskedShares` opens, whatever its coins
`r`. So a forger in the game can compute it. -/
def NormalFormIsPublic : Prop := ∀ s T skWithX n t f records, n < 2 ^ (ParamSet.params s).lam →
  let G : Group := ⟨faest s T skWithX, n, t, f, records⟩
  ∀ (m : Nat) (x : Vector G.K m) (pad : G.Party → Vector G.K m) (head : Vector G.Party (G.t - 1)), head.toList.Nodup →
    let masked r i := G.plus (G.shareOf x r i) (pad i)
    let normal r' := ∀ p : Fin (G.t - 1), G.shareOf x r' head[p] = pad head[p]
    (∃ r', normal r') ∧ ∀ r', normal r' → ∀ r i, masked r' i = normalise G head (masked r) i

end Faest.Static
