import Aggregate.Outer.Statement.Compile

/-! # Compilation with two keys: one for the statement, and one for the registered list -/

noncomputable section
namespace Aggregate.Outer
open Classical Aggregate.Iop.Compile Aggregate.Iop.Chains

/-- Calls on tree 0 carry the name `n` of the list, calls on lists carry no key, and all others carry the key `k`. -/
def twoKeys {T : Sorts} (k n : T.CV) : Cell T → Option (T.CV ⊕ T.CV) × Cell T
  | .keys l => (none, .keys l)
  | .leaf t x r => (some (if t = 0 then .inr n else .inl k), .leaf t x r)
  | .node p a b => (some (if p.tree = 0 then .inr n else .inl k), .node p a b)
  | .round c i v m => (some (.inl k), .round c i v m)

/-- **Compilation with two keys.** Let tree 0 be committed in the first message alone, which also holds the name. Let
a failure show, under some key and name, a run that the game accepts while extraction fails, or two cells of one label
with one digest. Then the check has both bounds. -/
def CompileTwo : Prop :=
  ∀ (T : Sorts) [Fintype (Cell T)] [Fintype T.CV] [Fintype T.Val] [Nonempty T.Val] [Fintype T.Y] (G : Game T) (N : NumsFR)
    (Stmt : Type) (X : Compiled (Option (T.CV ⊕ T.CV) × Cell T) T.Val Stmt) (c : ℕ), Rules G N → N.Ok →
    (∀ b, ∀ i ∈ (G.V b).commits 0, i = 0) →
    X.Fails c (fun R D => ∃ k n, G.system.sys.ST (D ∘ twoKeys k n) ∨ ∃ r, G.Accepted (R ∘ twoKeys k n) r ∧
      (G.V r.chain.cls).kd r.chain.start.msg = n ∧ ¬ G.Finds (D ∘ twoKeys k n) r.chain r.list) → X.Bounds N c

end Aggregate.Outer
