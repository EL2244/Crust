import Refine.Yedoma.Statement.Gates
/-! # Sums, products, adders and one-hot tables

The calls of sections 3 and 4 of specs/yedoma.md on vectors of bits and constants. The order of the calls is part of the claim. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.ExactSeeds.Lines (Bit)

/-- A vector of bits, or a constant. -/
abbrev Member := gates.Bit
instance {W : Type} : Inhabited (Member W) := ⟨.Zero⟩
def constant {W : Type} (one : Bool) : Member W := if one then .One else .Zero

namespace Gates
variable {σ W S : Type} (G : Gates σ W S)
def lanesOf (w : W) : Does σ ℕ := fun s => (G.count w s).map (·, s)
def readyOf : Member W → Does σ ℕ
  | .Is w => fun s => (G.ready w s).map (·, s)
  | _ => pure 0
/-- The vector itself, or n zeros or ones. -/
def wire (n : ℕ) : Member W → Does σ W
  | .Is w => pure w
  | .Zero => G.zeros n
  | .One => G.zeros n >>= G.not
def wires (l : List (Member W)) (n : ℕ) : Does σ (List W) := l.mapM (G.wire n)
/-- The vectors of a list, and the count of its ones. -/
def live (l : List (Member W)) : List W := l.filterMap fun | .Is w => some w | _ => none
def ones (l : List (Member W)) : ℕ := l.countP fun | .One => true | _ => false
/-- The sum of a list: the vectors in turn, and then the constant. -/
def sum (l : List (Member W)) : Does σ (Member W) :=
  match live l with
  | [] => pure (constant (ones l % 2 = 1))
  | w :: rest => do
    let x ← rest.foldlM G.xor w
    if ones l % 2 = 1 then .Is <$> G.not x else pure (.Is x)
def no (a : Member W) : Does σ (Member W) := G.sum [a, .One]
/-- A sum of products and of a list. A product with a constant is linear, and a sum with no product left is free. -/
def place (pairs : List (Member W × Member W)) (linear : List (Member W)) : Does σ (Member W) := do
  let plain := pairs.filterMap fun | (.One, b) => some b | (.Is x, .One) => some (.Is x) | _ => none
  let products := pairs.filterMap fun | (.Is x, .Is y) => some (x, y) | _ => none
  let a ← G.sum (linear ++ plain)
  if products = [] then pure a else match a with
    | .Is w => .Is <$> G.keep products (some w)
    | .Zero => .Is <$> G.keep products none
    | .One => .Is <$> (G.keep products none >>= G.not)
def mul (a b : Member W) : Does σ (Member W) := G.place [(a, b)] []
/-- The first of the members that stand first, and the others. -/
def first (l : List (Member W)) : Does σ (Member W × List (Member W)) := do
  let i ← (List.range' 1 (l.length - 1)).foldlM (init := 0) fun i k => do
    pure (if (← G.readyOf l[k]!) < (← G.readyOf l[i]!) then k else i)
  pure (← entry l i, l.eraseIdx i)
/-- The product of a list, where the two that stand first meet first. -/
def every (l : List (Member W)) : Does σ (Member W) := do
  let left ← (List.range (l.length - 1)).foldlM (init := l) fun l _ => do
    let (a, l) ← G.first l
    let (b, l) ← G.first l
    pure (l ++ [← G.mul a b])
  pure (left.headD .One)
/-- Whether all bits of a list agree. -/
def equal (l : List (Member W)) : Does σ (Member W) := do
  G.every (← (l.zip l.tail).mapM fun x => G.sum [x.1, x.2, .One])
/-- The first member, or the constant c if none is left. -/
def next (l : List (Member W)) (c : Member W) : Does σ (Member W × List (Member W)) := if l = [] then pure (c, l) else G.first l
/-- The column below the top, whose size members give one carry. -/
def joinedColumn (here : List (Member W)) (size : ℕ) : Does σ (Member W × List (Member W)) := do
  let (_, run, pairs) ← (List.range size).foldlM (init := (here, (.Zero : Member W), [])) fun (here, run, pairs) _ => do
    let (x, here) ← G.next here .One
    pure (here, ← G.sum [run, x], pairs ++ [(x, run)])
  pure (run, [← G.place pairs []])
/-- A column by ordinary adders, with at most k of them. -/
def adders : ℕ → List (Member W) → Bool → List (Member W) → Does σ (Member W × List (Member W))
  | _, [], one, up => pure (constant one, up)
  | _, [x], one, up => if one then do pure (← G.no x, up ++ [x]) else pure (x, up)
  | 0, _, _, _ => failure
  | k + 1, here, one, up => do
    let (x, here) ← G.first here
    let (y, here) ← G.first here
    let (z, rest) ← G.next here (constant one)
    let left ← G.sum [x, z]
    let right ← G.sum [y, z]
    let carry ← G.place [(left, right)] [z]
    adders k (rest ++ [← G.sum [left, y]]) (one && here ≠ []) (up ++ [carry])
/-- One column, where left counts it and those above it. It gives the digit and the carries. -/
def column (here : List (Member W)) (one : Bool) (left : ℕ) (top : gates.Top) : Does σ (Member W × List (Member W)) :=
  let size := here.length + one.toNat
  if left = 1 ∧ top ≠ .Spilled then do
    need (top ≠ .Whole ∨ size ≤ 2)
    pure (← G.sum (here ++ [constant one]), [])
  else if left = 2 ∧ top = .Joined ∧ 3 < size then G.joinedColumn here size
  else G.adders here.length here one []
/-- Adds column i at the weight 2^i, modulo 2^width. It gives the digits and the spilled carries. -/
def add (columns : List (List (Member W))) (width : ℕ) (top : gates.Top) : Does σ (List (Member W) × List (Member W)) := do
  let (out, up, count) ← (List.range width).foldlM (init := ([], [], 0)) fun (out, up, count) i => do
    let count := count / 2 + ones (columns.getD i [])
    let (digit, up) ← G.column ((live (columns.getD i [])).map .Is ++ up) (count % 2 = 1) (width - i) top
    pure (out ++ [digit], up, count)
  pure (out, up ++ .replicate (count / 2) .One)
/-- The table of all bits, from those of the low and of the high bits. -/
def cross (low high : List (Member W)) (root : Member W) : Does σ (List (Member W)) := do
  let size := low.length
  let out ← (List.range' 1 (size - 1)).foldlM (init := List.replicate (size * high.length) .Zero) fun out a => do
    let (out, column) ← (List.range' 1 (high.length - 1)).foldlM (init := (out, [← G.mul root low[a]!])) fun (out, column) b => do
      let x ← G.mul low[a]! high[b]!
      pure (out.set (b * size + a) x, column ++ [x])
    pure (out.set a (← G.sum column))
  (List.range high.length).foldlM (init := out) fun out b => do
    pure (out.set (b * size) (← G.sum (((out.set (b * size) high[b]!).drop (b * size)).take size)))
/-- root times [bits = k] for all k, by halves. -/
def onehot (bits : List (Member W)) (root : Member W) : Does σ (List (Member W)) :=
  match bits with
  | [] => pure [root]
  | [b] => do
    let x ← G.mul root b
    pure [← G.sum [root, x], x]
  | a :: b :: rest => do
    let half := (rest.length + 2) / 2
    let low ← onehot ((a :: b :: rest).take half) .One
    G.cross low (← onehot ((a :: b :: rest).drop half) root) root
termination_by bits.length
decreasing_by all_goals (simp; try omega)
end Gates

/-! ## Claims -/
abbrev Lists {α : Type} (v : alloc.vec.Vec α) (l : List α) : Prop := v.val = l
def columnsOf {α : Type} (l : List (alloc.vec.Vec α)) : List (List α) := l.map (·.val)

/-- **The code follows these steps**, on lists under 2^16 members. -/
def AddersFollow : Prop := ∀ (C σ W S : Type) (I : gates.Gates C W S) (G : Gates σ W S) R, Tracks I G R → ∀ c s, R c s →
  ∀ (l : Slice (Member W)) (p : Slice (Member W × Member W)) (a b : Member W) (n : Usize), l.val.length < 2 ^ 16 →
    p.val.length < 2 ^ 16 →
    Follows (gates.wires I c l n) (G.wires l.val n.val s) Lists R ∧ Follows (gates.xor I c l) (G.sum l.val s) Eq R ∧
    Follows (gates.no I c a) (G.no a s) Eq R ∧ Follows (gates.place I c p l) (G.place p.val l.val s) Eq R ∧
    Follows (gates.mul I c a b) (G.mul a b s) Eq R ∧ Follows (gates.every I c l) (G.every l.val s) Eq R ∧
    Follows (gates.equal I c l) (G.equal l.val s) Eq R ∧
    (l.val.length ≤ 16 → Follows (gates.onehot I c l a) (G.onehot l.val a s) Lists R) ∧
    ∀ (columns : Slice (alloc.vec.Vec (Member W))) top, n.val ≤ 64 → (∀ x ∈ columns.val, x.val.length < 2 ^ 16) →
      Follows (gates.add I c columns n top) (G.add (columnsOf columns.val) n.val top s) (fun x y => x.1.val = y.1 ∧ x.2.val = y.2) R

namespace Reading
variable {σ W S : Type} (V : Reading σ W S)
/-- The value of a member in lane l, and the number that some members hold as digits. -/
def value : Member W → ℕ → Bit
  | .Zero => 0
  | .One => 1
  | .Is w => V.val w
def number (digits : List (Member W)) (l : ℕ) : ℕ := Nat.ofDigits 2 (digits.map fun a => (V.value a l).val)
/-- All vectors among the members have n lanes. -/
def Fits (u : V.World) (n : ℕ) (l : List (Member W)) : Prop := ∀ w, .Is w ∈ l → V.Has u w n
/-- If the world agrees, p holds in each of n lanes. -/
def Each (u : V.World) (n : ℕ) (p : ℕ → Prop) : Prop := V.Agrees u → ∀ l < n, p l
end Reading

end Refine.Yedoma
