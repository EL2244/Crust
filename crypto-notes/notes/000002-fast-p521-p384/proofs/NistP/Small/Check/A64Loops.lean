import NistP.Small.Check.Turn
import NistP.Small.Check.Judge
/-! # The straight pieces of neon521 as chains of elements (hints; not trusted) -/
namespace NistP.Small.A64

/-- A piece takes elements of the classes ins, makes further ones (arguments, value, class), numbered on, and gives those in outs. -/
structure Piece where
  name : String
  ins : List Nat
  links : List (List Nat × Expr × Nat)
  outs : List Nat

/-- An element has nine words, but for the eighteen columns of the class 10. -/
def size521 (c : Nat) : Nat := if c = 10 then 18 else 9

def pieces521 : List Piece :=
  let (a, b, c, d) := (Expr.var 0, Expr.var 1, Expr.var 2, Expr.var 3)
  [⟨"twice521_small", [8, 8], [([1, 0], a.sub b, 8)], [2]⟩,      -- σ, H
   ⟨"double521", [8, 8, 8, 8],      -- σ, η, t, w; e, E, T, G, F
    [([3, 2], a.sub b, 8), ([4], a.mul a, 8), ([2], a.mul a, 8), ([0, 3, 2], a.mul (b.sub c), 8), ([0, 3, 2], (a.mul (b.sub c)).sub (b.mul b), 8),
     ([8], a.mul a, 8), ([7, 5], a.mul b, 8), ([8, 1], a.mul b, 8), ([8, 6, 7, 5], (a.mul b).sub (c.mul d), 8)], [10, 11, 9, 12]⟩,
   ⟨"double521_end", [8, 8], [([1, 0], a.add b, 8)], [2]⟩,
   ⟨"STEP521", [8], [([0], a, 10)], [1]⟩,
   ⟨"step521", [8, 8, 8, 8, 10, 0, 0, 0, 0],      -- z, e, X, b, w, x, v, n, m; h, hh, N, r, rr, d, E, EE, j, K, J
    [([3, 2], .mul (.num 2) (a.sub b), 8), ([9], a.mul a, 8), ([4, 1, 8], a.sub (b.mul c), 8), ([1, 7, 11], (a.mul b).sub c, 8), ([12], a.mul a, 8), ([11, 9], a.mul b, 8),
     ([13, 10, 3, 2], a.sub (b.mul ((c.add d).add d)), 8), ([15], a.mul a, 8), ([12, 15, 14, 10], (a.mul b).add (c.mul d), 8), ([12, 15, 14, 10], ((a.mul b).add (c.mul d)).add (a.mul b), 8),
     ([17, 11, 16], ((a.mul b).add (a.mul b)).add c, 8), ([16, 0], a.mul b, 8), ([16, 15], a.mul b, 8), ([20, 5, 18, 14], (a.mul b).add (c.mul d), 8), ([20, 6], a.mul b, 8),
     ([21, 1], a.mul b, 8), ([18, 19], a.mul b, 10)], [20, 24, 22, 23, 25]⟩,
   ⟨"step521_end", [10], [([0], a, 8)], [1]⟩]

def Piece.classes (x : Piece) : List Nat := x.ins ++ x.links.map (·.2.2)
/-- The places of groups of these lengths, one behind the other -/
def behind : Nat → List Nat → List (List Nat)
  | _, [] => []
  | n, k :: r => List.range' n k :: behind (n + k) r
/-- All links: the classes of the arguments, the value and its class -/
def links521 : List (List Nat × Expr × Nat) := pieces521.flatMap fun x => x.links.map fun l => (l.1.map (x.classes.getD · 0), l.2)
def linkLane (l : List Nat × Expr × Nat) : Lane :=
  { name := "", ins := (l.1.zip (behind 0 (l.1.map size521))).map fun a => .elem a.1 a.2, outs := [.elem l.2.2 (List.range (size521 l.2.2)) l.2.1] }
def firstLink (n : String) : Nat := ((pieces521.takeWhile (·.name != n)).map (·.links.length)).sum

/-- The judge for a function of nIn inputs, if link k is the base b + k -/
def Piece.judge (x : Piece) (b nIn : Nat) : Judge :=
  let at' := behind 0 (x.ins.map size521) ++ behind nIn (x.links.map (size521 ·.2.2))
  X86.Ifma.oneLane (x.ins.zip at') (x.links.zipIdx.map fun l => ⟨b + firstLink x.name + l.2, l.1.1.flatMap (at'.getD · []), size521 l.1.2.2⟩) (x.outs.map fun k => (x.classes.getD k 0, at'.getD k []))

end NistP.Small.A64
