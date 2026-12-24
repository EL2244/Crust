import Aggregate.Trees.Statement.Zero
open Aggregate.Iop.Fields Compressed

/-!
# The game at depth 0 under an ideal hash, in one bound

The three events that a win at depth 0 shows are bounded together, over all size classes. For classical programs the
figure is that of Lemma T1 of security/recursion-tree.md. The lemma itself, a game played under a uniform hash, is
not stated. The limits of the events are those of Trees/Statement/Zero.
-/

noncomputable section
namespace Aggregate.Tree
open Classical Aggregate.Iop Aggregate.Iop.Oracle Aggregate.Iop.Fidelity Aggregate.Tree.Rec
open Aggregate.Iop.Fidelity.Shown (sorts)

/-- A false fold, an inner proof of some size with no good table or a false count, a collision, or an input that hashes
to zero. -/
def BadZero (keys : Size → List K) (tables : Size → List (ClaimFold.Entry E4)) (D : DB (Cell sorts) sorts.Val) : Prop :=
  (foldGame keys tables).Miss D ∨ (∃ c ∈ sizes, (innerGame c).Miss D) ∨ HitsZero D
/-- The numbers of the last event alone: each call hits zero with 2^-448. -/
def zeroNums : Nums := ⟨1 / 2 ^ 448, 1 / 2 ^ 507, 1 / 2 ^ 448, 4, 3, 1⟩

/-- **A win at depth 0 shows the event** in each record that holds the calls of registration and of the node. The empty
record does not show it. -/
def ZeroBad : Prop := (∀ (F : Fixed) absent J f b, f.Tested → Apart F.names → ∀ h o n k,
  Descent.Win (shape f) 0 ⟨run (F.hashed absent) J f b h o, n, k⟩ → ∀ D, DB.Within (Built.asked limbs (nodeFold f.entries n ++
    (regCalls absent (keys o.list) (pairs h.table o.list) o.salt ++ wrapCalls n))) D → BadZero F.names f.entries D) ∧
  ∀ keys tables, ¬ BadZero keys tables fun _ => none

/-- **One bound for depth 0,** where the keys of the middle systems differ, for a program with `q` calls in superposition in `d` layers and `n` classical calls, those of
registration and of the challenger among them. -/
def IdealDepthZero : Prop := ∀ keys tables, Apart keys → ∀ (Mem : Type) [Fintype Mem] [Fintype (Cell sorts)]
    [Fintype sorts.Val] k (A : Prog (Cell sorts) sorts.Val Mem k) ψ (q d n : ℕ), A.Caps q d n → mass ψ = 1 →
  (q = 0 → A.prob ψ (BadZero keys tables) ≤ n / 2 ^ 218 + 161 * n ^ 2 / 2 ^ 449 + n / 2 ^ 448) ∧
    ∀ a e : ℝ, 0 < a → 0 < e → A.prob ψ (BadZero keys tables) ≤
      yBound InnerGame.nums q d n (n / 2 ^ 218) a e ^ 2 + yBound zeroNums q d n (n / 2 ^ 448) a e ^ 2

end Aggregate.Tree
