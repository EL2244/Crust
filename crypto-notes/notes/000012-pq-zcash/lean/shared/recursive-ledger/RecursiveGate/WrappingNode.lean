import RecursiveGate.Ends
import RecursiveGate.KeyNode
/-! The cut below a wrapping node (the seal), under the test: from any table that meets its rows to an accepted child. -/
namespace RecursiveGate.Gt
open TowerProofs RecursiveVerifier.WholeMessageStep CompiledCircuits
variable (g : Gt) (i : ℕ) (p : List ℕ)
/-- one slot p, no trapdoor call, one rank above the slot's, the root kept -/
def wrap : Bool := i ∈ g.R.ids ∧ g.kids i = [p] ∧ g.X.tp i = false ∧ g.X.hi i ≤ g.X.lo i ∧ (∀ j ∈ p, g.X.lo j < g.X.lo i) ∧ (g.F i).take 4 = ((g.F i).drop 4).take 4
variable {g i p} {w : Asg} (t : g.ok = true)
theorem Rows.ren (r : g.Rows i w) : ∀ q ∈ tableC (g.R.C i), (LedgerRules.BackendDecider.WideChildrenModel.ren (if g.wd i then g.xb i else fun _ => false) q).Holds w := by have := r.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this]
include t
attribute [local irreducible] GenericNodeText.nodeOk GenericNodeText.txt GenericNodeText.env shOf
/-- a named table keeps the rank of its name in the band of its id -/
theorem bandN {B n v} (a : n.id ∈ g.R.ids) (f : g.R.Named B n v) : g.X.lo n.id ≤ (n.m.getD 1 0).toNat ∧ (n.m.getD 1 0).toNat ≤ g.X.hi n.id := by
  obtain ⟨r, s⟩ := Rg.opens (reads (fun _ _ => True) t) a f
  obtain ⟨⟨-, b, -⟩, ⟨-, -, e, -⟩, -⟩ := GenericNodeText.node_ok (tv_ok (okR_ok (sp t).1)) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) (Bool.and_eq_true_iff.1 ((sp t).2.2 _ a)).1 r.1 (blk_bk r.2.1) (Rows.ren r)
  rw [← e, show _ = n.m.getD 1 0 from s 6 (by omega)] at b; exact b
/-- The cut: a table with true calls, a log D that shows BLAKE3 and holds them, a header m under the public digest with the key and a true accumulator: a child accepted on D, with an id of the slot, a rank of its band,
    the root of m and its header hashed under the header key; or D is bad -/
theorem cutG (u : g.wrap i p = true) (r : g.Rows i w) {D m} (s : CipherLift.Shows D realC) (h : ∀ u, g.Calls i w u → CipherLift.Has D u) (d : Pa (· ∈ CipherLift.W D) [] m (cD (Leaf.d4 w 169))) (k : w4 m 2 = g.R.key) (y : g.R.Dec i m) :
    ¬ g.Good D ∨ ∃ n, g.R.Acc (· ∈ CipherLift.W D) n ∧ n.id ∈ p ∧ (g.X.lo n.id ≤ (n.m.getD 1 0).toNat ∧ (n.m.getD 1 0).toNat ≤ g.X.hi n.id) ∧ w4 n.m 6 = w4 m 6 ∧ n.m.length = 10 + 3 * (g.R.np n.id + 1) ∧ n.d = cD (xof realC g.X.ka n.m 0).1 :=
  or_iff_not_imp_left.2 fun q => by
    replace q := not_not.1 q; obtain ⟨a, u⟩ := of_decide_eq_true u; obtain ⟨X, x⟩ := Rg.finds q.1
    obtain ⟨n, b, c, -, e⟩ := RecursiveGate.cut (tv_ok (okR_ok (sp t).1)) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) (Bool.and_eq_true_iff.1 ((sp t).2.2 _ a)).1 r.1 (blk_bk r.2.1) r.ren a u q.2 (CipherLift.holdsB s h) d k y
    exact ⟨n, b, c, bandN t b.1 (x n b), e⟩
#print axioms bandN
#print axioms cutG
end RecursiveGate.Gt
