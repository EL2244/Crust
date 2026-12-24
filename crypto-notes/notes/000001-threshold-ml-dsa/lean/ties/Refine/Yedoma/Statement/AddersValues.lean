import Refine.Yedoma.Statement.Adders
/-! # What sums, products, adders and tables hold in the clear -/
noncomputable section
namespace Refine.Yedoma
open yedoma Classical
variable {σ W S : Type}

/-- The member is a vector. -/
def IsVector (a : Member W) : Prop := ∃ w, a = .Is w
/-- The carries and the count of ones that column i of an addition leaves, where column j has (shape j).1 vectors and (shape j).2
ones. It reads no value and no round. -/
def carried (shape : ℕ → ℕ × ℕ) (width : ℕ) (top : gates.Top) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | i + 1 =>
    let count := (carried shape width top i).2 / 2 + (shape i).2
    let size := (shape i).1 + (carried shape width top i).1 + count % 2
    (match top with
      | .Spilled => size / 2
      | .Whole => if width - i = 1 then 0 else size / 2
      | .Joined => if width - i = 1 then 0 else if width - i = 2 ∧ 3 < size then 1 else size / 2, count)
def shapeOf (columns : List (List (Member W))) (j : ℕ) : ℕ × ℕ := ((Gates.live (columns.getD j [])).length, Gates.ones (columns.getD j []))

namespace Reading
variable (V : Reading σ W S)
/-- The sum of the values of some members in lane l, as a number, and that of the first columns at the weights 2^i. -/
def weight (x : List (Member W)) (l : ℕ) : ℕ := (x.map fun a => (V.value a l).val).sum
def total (columns : List (List (Member W))) (width l : ℕ) : ℕ := ∑ i ∈ Finset.range width, 2 ^ i * V.weight (columns.getD i []) l
/-- At a price of at most k (n + 1,024), x gives a member on n lanes that holds f, and that is a vector if p holds. -/
def Makes (k : ℕ) (u : V.World) (n : ℕ) (x : Does σ (Member W)) (f : ℕ → ExactSeeds.Lines.Bit) (p : Prop) : Prop :=
  V.Gives (k * (n + 1024)) u x fun a u' => V.Fits u' n [a] ∧ V.Each u' n (fun l => V.value a l = f l) ∧ (p → IsVector a)
end Reading

/-- **The values of the calls on members**, on lists whose vectors have n lanes. -/
def SumsHold : Prop := ∀ (σ W S : Type) (G : Gates σ W S) V, Clear G V → ∀ u n (x : List (Member W)) (a b : Member W), n < lanes →
  V.Fits u n x → V.Fits u n [a] → V.Fits u n [b] →
  V.Gives 128 u (G.wire n a) (fun w u' => V.Is u' w n (V.value a)) ∧
  V.Gives (128 * x.length) u (G.wires x n) (fun ws u' => ws.length = x.length ∧ ∀ i (h : i < ws.length), V.Is u' ws[i] n (V.value x[i]!)) ∧
  V.Makes (x.length + 1) u n (G.sum x) (fun l => (x.map (V.value · l)).sum) (∃ c ∈ x, IsVector c) ∧
  V.Makes 1 u n (G.no a) (fun l => 1 + V.value a l) (IsVector a) ∧
  V.Makes 3 u n (G.mul a b) (fun l => V.value a l * V.value b l) (IsVector a ∧ IsVector b) ∧
  V.Makes (3 * x.length + 1) u n (G.every x) (fun l => (x.map (V.value · l)).prod) (x ≠ [] ∧ ∀ c ∈ x, IsVector c) ∧
  V.Makes (3 * x.length + 1) u n (G.equal x) (fun l => ((x.zip x.tail).map fun y => 1 + V.value y.1 l + V.value y.2 l).prod)
    (2 ≤ x.length ∧ ∀ c ∈ x, IsVector c) ∧
  (∀ p : List (Member W × Member W), p.length < 256 → V.Fits u n (p.map (·.1)) → V.Fits u n (p.map (·.2)) →
    V.Makes (x.length + p.length + 2) u n (G.place p x)
      (fun l => (p.map fun y => V.value y.1 l * V.value y.2 l).sum + (x.map (V.value · l)).sum)
      ((∃ y ∈ p, IsVector y.1 ∧ IsVector y.2) ∨ ∃ c ∈ x, IsVector c)) ∧
  V.Gives (6 * 2 ^ x.length * (n + 1024)) u (G.onehot x a) fun out u' => out.length = 2 ^ x.length ∧ V.Fits u' n out ∧
    V.Each u' n fun l => ∀ k < 2 ^ x.length, V.value out[k]! l =
      V.value a l * ∏ i ∈ Finset.range x.length, if k.testBit i then V.value x[i]! l else 1 + V.value x[i]! l

/-- **An addition** on columns of at most m members gives the digits of the sum modulo 2^width, and with a spilled top the whole sum.
A whole top must hold two members at most. A digit is a vector if its column holds one. -/
def AddHolds : Prop := ∀ (σ W S : Type) (G : Gates σ W S) V, Clear G V → ∀ u n (columns : List (List (Member W))) width top m,
  let left := carried (shapeOf columns) width top
  m ≤ 100 → (∀ x ∈ columns, x.length ≤ m ∧ V.Fits u n x) →
  (top = .Whole → 0 < width → (shapeOf columns (width - 1)).1 + (left (width - 1)).1 + (left width).2 % 2 ≤ 2) →
  V.Gives ((width * (3 * m + 2) + 1) * (n + 1024)) u (G.add columns width top) fun y u' =>
    y.1.length = width ∧ V.Fits u' n y.1 ∧ V.Fits u' n y.2 ∧
    (∀ i < width, 0 < (shapeOf columns i).1 + (left i).1 → IsVector y.1[i]!) ∧
    (∃ up, up.length = (left width).1 ∧ (∀ a ∈ up, IsVector a) ∧ y.2 = up ++ .replicate ((left width).2 / 2) .One) ∧
    V.Each u' n fun l => V.number y.1 l = V.total columns width l % 2 ^ width ∧
      (top = .Spilled → V.number y.1 l + 2 ^ width * V.weight y.2 l = V.total columns width l)

def AddersHold : Prop := SumsHold ∧ AddHolds

end Refine.Yedoma
