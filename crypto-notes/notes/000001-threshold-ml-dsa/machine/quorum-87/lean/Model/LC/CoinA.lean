import Model.Batch.IndexLevels
import Model.Sign.CircBits
/-! Values of the forms of a coin. -/
namespace MM.Index
open Lean.Grind MM CF
open Sig.Circ (numN drop)
open Lighter (row87p above)
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Type} [Field F]

def evalC (ev : Ref → F) (a : CF) : F := lsum a.1 (fun t => (t.1 : F) * ev t.2) + (a.2 : F)
def evalP (ev : Ref → F) (l : List Prd) : F := lsum l fun p => evalC ev p.1 * evalC ev p.2
/-- The words of a coin with the bits β. -/
def wordU (β : Nat → Bool) : Nat := numN β 50
def wordA (β : Nat → Bool) (s : Nat) : Nat := numN (drop (oA s) β) 50
def wordV (β : Nat → Bool) (s j : Nat) : Nat := numN (drop (oA s + 50 + 23 * j) β) 23
def wordR (β : Nat → Bool) (s : Nat) : Nat := numN (drop (oR s) β) 34
def sideW (β : Nat → Bool) (s : Nat) : Nat := flip s (2 ^ 50) (wordU β)
def fineW (β : Nat → Bool) (s : Nat) : Nat := 8388608 * (15 - above row87p.A (wordA β s)) + Sig.sumTo 3 (wordV β s)
structure Env (β : Nat → Bool) (ev : Ref → F) : Prop where
  bit : ∀ i, i < 356 → ev ⟨4, i⟩ = if β i then 1 else 0
  prod : ∀ n x, 5 ≤ n → n ≤ 10 → x < per n → ev ⟨n, x⟩ = evalP ev (prog n x)

theorem evalC_cst (ev : Ref → F) (c : Int) : evalC ev (cst c) = (c : F) := by simp only [evalC, cst, lsum_nil]; grind
theorem evalC_ref (ev : Ref → F) (n x : Nat) : evalC ev (ref n x) = ev ⟨n, x⟩ := by
  simp only [evalC, ref, lsum_cons, lsum_nil, Ring.intCast_one, Ring.intCast_zero]; grind
theorem evalC_add (ev : Ref → F) (a b : CF) : evalC ev (add a b) = evalC ev a + evalC ev b := by
  simp only [evalC, add, lsum_append, Ring.intCast_add]; grind
theorem evalC_smul (ev : Ref → F) (w : Int) (a : CF) : evalC ev (smul w a) = (w : F) * evalC ev a := by
  simp only [evalC, smul, lsum_map, Ring.intCast_mul]
  rw [Semiring.left_distrib, ← lsum_mul_left]
  exact congrArg (· + _) (lsum_congr fun _ _ => by grind)
theorem evalC_sum (ev : Ref → F) (l : List Nat) (f : Nat → CF) : evalC ev (sum l f) = lsum l fun x => evalC ev (f x) := by
  induction l with
  | nil => exact (evalC_cst ev 0).trans Ring.intCast_zero
  | cons x l ih => rw [lsum_cons, ← ih]; exact evalC_add ev _ _

def sgn' (k : Nat) : F := if k % 2 = 0 then 1 else -1
theorem evalC_pick (ev : Ref → F) (n : Nat) (p : Nat → Prop) [DecidablePred p] (f : Nat → CF) :
    evalC ev (sum ((List.range n).filter fun x => p x) f) = lsum (List.range n) fun x => if p x then evalC ev (f x) else 0 := by
  rw [evalC_sum, lsum_filter]; simp only [decide_eq_true_eq]
theorem evalC_oh (ev : Ref → F) (n : Nat) (m : Nat → CF) (j : Nat) : evalC ev (oh n m j) =
    lsum (List.range (2 ^ n)) fun B => if B &&& j = j then sgn' (pop n B + pop n j) * evalC ev (m B) else 0 := by
  rw [oh, evalC_pick]
  refine lsum_congr fun B _ => ?_
  rw [evalC_smul, sgn']
  by_cases c : (pop n B + pop n j) % 2 = 0 <;> simp only [c, if_true, if_false, Ring.intCast_neg, Ring.intCast_one]
theorem evalC_wU (ev : Ref → F) (s k v : Nat) : evalC ev (wU s k v) = lsum (List.range 256) fun b =>
    if cut row87p.F 42 (flip s 256 b) / 64 ^ k % 64 = v then evalC ev (oh 8 mU b) else 0 := evalC_pick ev _ _ _
theorem evalC_wA (ev : Ref → F) (s k v : Nat) : evalC ev (wA s k v) = lsum (List.range 16) fun b =>
    if cut row87p.A 46 b / 8 ^ k % 8 = v then evalC ev (oh 4 (mA s) b) else 0 := evalC_pick ev _ _ _
theorem evalC_live (ev : Ref → F) (s : Nat) : evalC ev (live s) = lsum (List.range 256) fun b =>
    if flip s 256 b < 152 then evalC ev (oh 8 mU b) else 0 := evalC_pick ev _ _ _
theorem evalC_nU (ev : Ref → F) (s : Nat) : evalC ev (nU s) = lsum (List.range 256) fun b =>
    (((base row87p.F 42 (flip s 256 b) : Nat) : Int) : F) * evalC ev (oh 8 mU b) := by simp only [nU, evalC_sum, evalC_smul]
theorem evalC_nA (ev : Ref → F) (s : Nat) : evalC ev (nA s) = lsum (List.range 16) fun b =>
    (((base row87p.A 46 b : Nat) : Int) : F) * evalC ev (oh 4 (mA s) b) := by simp only [nA, evalC_sum, evalC_smul]
end MM.Index
