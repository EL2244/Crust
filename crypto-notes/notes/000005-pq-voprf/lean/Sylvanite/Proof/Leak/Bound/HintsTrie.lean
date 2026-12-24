import Sylvanite.Proof.Leak.Bound.HintsReduce
import Sylvanite.Proof.Impl.ReduceTrieSteps
/-! The trie of code/reduce. -/
open sylvanite_core sylvanite_reduce Aeneas Aeneas.Std Result
namespace Sylvanite.Leak.Bound
open Impl

/-- The values in a trie. -/
def vals {V : Type} : trie.Trie V → List V
  | .Empty => []
  | .Leaf _ v => [v]
  | .Branch lo hi => vals lo ++ vals hi

section
variable {V : Type} {R : V → Prop}
theorem all_branch {lo hi : trie.Trie V} : All R (vals (.Branch lo hi)) ↔ All R (vals lo) ∧ All R (vals hi) := by
  simp [All, vals, or_imp, forall_and]
theorem all_leaf {k} {v : V} : All R (vals (.Leaf k v)) ↔ R v := by simp [All, vals]

theorem vals_find {t : trie.Trie V} (h : All R (vals t)) (k p) : OptP R (Trie.find t k p) := by
  induction t generalizing p with
  | Empty => trivial
  | Leaf x v => rw [Trie.find_leaf]; split; exacts [(all_leaf.1 h : R v), trivial]
  | Branch lo hi i1 i2 =>
    by_cases hp : p ≤ 9 * k.length
    · rw [Trie.find_branch hp]; split; exacts [i2 (all_branch.1 h).2 _, i1 (all_branch.1 h).1 _]
    · simp [Trie.find, Trie.down, hp, Trie.leafVal, OptP]

theorem vals_fork {b} {t o : trie.Trie V} (h : All R (vals t)) (h' : All R (vals o)) : All R (vals (Trie.fork b t o)) := by
  unfold Trie.fork; split; exacts [all_branch.2 ⟨h', h⟩, all_branch.2 ⟨h, h'⟩]

theorem vals_split {k x} {t o : trie.Trie V} (h : All R (vals t)) (h' : All R (vals o)) (n p) :
    All R (vals (Trie.split k x t o n p)) := by
  induction n generalizing p with
  | zero => exact vals_fork h h'
  | succ n ih => unfold Trie.split; split; exacts [vals_fork (ih _) (All.nil _), vals_fork h h']

theorem vals_ins (k) {v : V} (r : R v) {t : trie.Trie V} (h : All R (vals t)) (p) : All R (vals (Trie.ins k v t p)) := by
  have l : All R (vals (.Leaf k v)) := all_leaf.2 r
  induction t generalizing p with
  | Empty => exact l
  | Leaf x w => unfold Trie.ins; split; exacts [l, vals_split l h _ _]
  | Branch lo hi i1 i2 =>
    obtain ⟨a, b⟩ := all_branch.1 h
    unfold Trie.ins; split
    · split; exacts [all_branch.2 ⟨a, i2 b _⟩, all_branch.2 ⟨i1 a _, b⟩]
    · exact l
end

variable [Wt]

theorem W.ofSm {A t n} (h : Sm A t n) : W t ⟨n, A, 0, 0⟩ := by
  have : W (t.flatMap fun e => [e]) (Cost.smul n ⟨1, A, 0, 0⟩) := W.flatMap (fun e he => by
    have := h.2 e he
    cases e <;> first | exact this.elim | exact W.single (by constructor) (by rintro _ ⟨⟩; exact this) | exact W.single (by constructor) nofun) h.1
  simpa [Cost.smul] using this

theorem Hint.sylvanite_reduce.trie.same (a b : Slice U8) :
    B (trie.same a b) (Of.sylvanite_reduce.trie.same.tr a b) (fun _ => True) ⟨6 * a.val.length + 6, 512, 0, 0⟩ :=
  B.any _ (W.ofSm (Trie.same_steps a b))

theorem Hint.sylvanite_reduce.trie.get {V : Type} {R : V → Prop} (t : trie.Trie V) (k : Slice U8) (h : All R (vals t)) :
    B (trie.get t k) (Of.sylvanite_reduce.trie.get.tr t k) (fun r => OptP R r) ⟨195 * k.val.length + 76, 512, 0, 0⟩ :=
  B.ofV (fun _ e => of_spec (Trie.get_spec t k) e ▸ vals_find h _ _) (W.ofSm (Trie.get_steps t k))

theorem Hint.sylvanite_reduce.trie.set {V : Type} {R : V → Prop} (t : trie.Trie V) (k : alloc.vec.Vec U8) (v : V)
    (h : All R (vals t)) (r : R v) :
    B (trie.set t k v) (Of.sylvanite_reduce.trie.set.tr t k v) (fun r => All R (vals r)) ⟨501 * k.val.length + 139, 512, 0, 0⟩ :=
  B.ofV (fun _ e => of_spec (Trie.set_eq t k v) e ▸ vals_ins k r h 0) (W.ofSm (Trie.set_steps t k v))

end Sylvanite.Leak.Bound
