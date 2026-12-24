import CellSpec.TransactionBalance
/-! Kinds under K_st by length: a map tree of any shape. Generic lemma; not tied to the built join tree. -/
namespace Link
open TowerField Leaf Cell
inductive Mp | leaf (m : List K) | opq (x : Dg) | node (a b : Mp)
variable (G : Cell.Par)
def Mp.val : Mp → Dg | leaf m => Cell.H G "st" m | opq x => x | node a b => Cell.H G "st" (a.val.l ++ b.val.l)
def Mp.ins : Mp → List (List K) | leaf m => [m] | opq _ => [] | node a b => ((a.val G).l ++ (b.val G).l) :: (a.ins ++ b.ins)
def Mp.lv : Mp → List (List K) | leaf m => [m] | opq _ => [] | node a b => a.lv ++ b.lv
def Mp.op : Mp → List Dg | leaf _ => [] | opq x => [x] | node a b => a.op ++ b.op
/-- v: the validator's view; t: the prover's tree. A leaf input (stmt, cl, U: not 64 B) of v is a leaf input of t, so of the same kind, or CR, or an input of v hits a non-hash slot value of t -/
theorem map_leaf : ∀ v t : Mp, (∀ m ∈ v.lv, m.length ≠ 8) → (∀ m ∈ t.lv, m.length ≠ 8) → v.val G = t.val G →
    (∀ a ∈ v.ins G, ∀ b ∈ t.ins G, ¬ Col G "st" a b) → (∀ a ∈ v.ins G, Cell.H G "st" a ∉ t.op) → ∀ m ∈ v.lv, m ∈ t.lv
  | .opq _, _, _, _, _, _, _ => by simp [Mp.lv]
  | .leaf m, .leaf m', _, _, e, c, _ => by have := (col_or e).resolve_right (c m (.head _) m' (.head _)); simp [Mp.lv, this]
  | .leaf m, .opq _, _, _, e, _, o => absurd (List.mem_singleton.2 e) (o m (.head _))
  | .leaf m, .node .., p, _, e, c, _ => absurd (kinds e (p m (.head _))) (c _ (.head _) _ (.head _))
  | .node .., .leaf m, _, p, e, c, _ => absurd (kinds e (p m (.head _)).symm) (c _ (.head _) _ (.head _))
  | .node .., .opq _, _, _, e, _, o => absurd (List.mem_singleton.2 e) (o _ (.head _))
  | .node a b, .node a' b', p, q, e, c, o => by
    have k := l_inj ((col_or e).resolve_right (c _ (.head _) _ (.head _)))
    simp only [Mp.lv, Mp.ins, Mp.op, List.forall_mem_append, List.forall_mem_cons, List.mem_append, not_or] at p q c o ⊢
    rintro m (h | h)
    · exact .inl (map_leaf a a' (fun x y => p x (.inl y)) (fun x y => q x (.inl y)) k.1 (fun x y z u => (c.2 x (.inl y)).2 z (.inl u)) (fun x y => (o.2 x (.inl y)).1) m h)
    · exact .inr (map_leaf b b' (fun x y => p x (.inr y)) (fun x y => q x (.inr y)) (l_inj1 k.2) (fun x y z u => (c.2 x (.inr y)).2 z (.inr u)) (fun x y => (o.2 x (.inr y)).2) m h)
end Link
#print axioms Link.map_leaf
