import RecursiveGate.NodeRowsTest
import RecursiveGate.NodeRegistry
/-! NODE for the registry of a key (shapes computed once), and the cut below a wrapping node. -/
namespace RecursiveGate
open TowerField RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep GenericNodeText CompiledCircuits.DerivationTables List
open CompiledCircuits (realC)
section
variable {V : Tv} {R : Rg} {X : Fx} {i : ℕ} {a : S → GenericNodeText.AdC} {c : CompiledCircuits.Cf} {w : Asg} (v : V.Ok R) {Lg : Leaf.Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) {xb : ℕ → Bool} {cap : ℕ} {F : List ℕ} (t : nodeOk V R X i xb cap F a = true)
  (one : w 168 = 1#64) (bk : ∀ j < cap, Leaf.BK Lg (RowChecker.blk w j)) (rows : ∀ r ∈ CompiledCircuits.tableC (R.C i), (LedgerRules.BackendDecider.WideChildrenModel.ren xb r).Holds w)
include v hL t one bk rows
/-- The cut. A node with one slot p, no trapdoor call, a single rank above the slot's and the root kept: rows, a log that is good for the fold and holds the table's messages, a header m under the public digest with the key and a true accumulator
    give an accepted child: id in p, lower rank, the same root, header of full length hashed under the header key -/
theorem cut (u : i ∈ R.ids) {p} (s : R.kids i = [p] ∧ X.tp i = false ∧ X.hi i ≤ X.lo i ∧ (∀ j ∈ p, X.lo j < X.lo i) ∧ F.take 4 = (F.drop 4).take 4) {B m} (l : R.Last B) (h : ∀ e, WB c (On Lg) e → B e)
    (d : Pa B [] m (cD (Leaf.d4 w 169))) (k : w4 m 2 = R.key) (y : R.Dec i m) : ∃ n, R.Acc B n ∧ n.id ∈ p ∧ (n.m.getD 1 0).toNat < X.lo i ∧ w4 n.m 6 = w4 m 6 ∧ n.m.length = (dim R n.id).n ∧ n.d = cD (xof c X.ka n.m 0).1 := by
  obtain ⟨⟨-, b, -, r, q, -⟩, -, f⟩ := node_ok v hL t one bk rows; obtain ⟨e, -, g⟩ := node_end v hL t one bk rows
  cases d.uniq l.1 (e.mono h) rfl; obtain ⟨g1, g2, g3⟩ := g k
  have z := all_eq_true.1 (Bool.and_eq_true_iff.1 (all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 t).1).2 p (s.1 ▸ .head _))).2
  unfold kd at g1 g2 g3; simp only [GenericNodeText.nd, s.1, map_cons, map_nil] at q b r
  generalize (txt V R X i).1.2 = ks at *; cases q with | @cons _ x _ _ q n => ?_
  cases n; obtain ⟨⟨q1, ⟨e, e1, e2, e3, e4⟩, q3, q4, -⟩, -⟩ := q; have z := of_decide_eq_true (z _ q3)
  have j := l.2 i u _ _ (g1.imp fun _ _ => Rg.Kid.mono h) ((g3 nofun).mono h) y _ (.head _); have g := g2 _ (.head _); obtain ⟨o, y, g4⟩ := g.2 j.2
  refine ⟨_, ⟨z.1, g.1, e2 ▸ e3 ▸ .nil (h _ e1), j.1, o, y, g4.mono h⟩, q3, (q4.2 (by simpa using ⟨s.2.2.1, s.2.2.2.1⟩)).trans_le (b.2.trans s.2.2.1), ?_, by rw [q1]; simp only [dim, z.2.2.2], by rw [← e2, ← e3, dg, e1.1, xo, e4]; rfl⟩
  have f' := congrArg (map w) s.2.2.2.2; rw [map_take, map_take, map_drop, ← f] at f'
  have r := r.resolve_right fun r => by simpa [s.2.1] using r.1
  refine (D4_q4 x.m 6).symm.trans (((D4_of (ρ := env V R X i a c w) (y := (NodeText.q4 x.m 6).l) (d := D4 (env V R X i a c w) (CompiledCircuits.FrameRows.v4 300)) (e := []) f'.symm).trans (congrArg NodeText.cD r.symm)).trans ?_)
  rw [hd, w4, TowerProofs.Rows.D.of, hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega)]; rfl
end
variable (c : CompiledCircuits.Cfg) (key : LedgerRules.ChainCircuits.W4) (z : Fs) (a : GenericNodeText.Nd → ℕ → S → GenericNodeText.AdC)
/-- The test of the sixteen node texts; the advice may read the node -/
def nodesH : Bool := let l := (ids.map shape).eraseDups; let t := l.map fun e => (e, shOf e); let R := Rg.of key z.k (reg z.b) kids (memo t shOf); nodesOk R (fxH c) z fun i => a (GenericNodeText.nd tv R (fxH c) i) i
theorem nodesH_eq : nodesH c key z a = nodesOk (rgH key z) (fxH c) z fun i => a (GenericNodeText.nd tv (rgH key z) (fxH c) i) i := by simp only [nodesH, memo_eq]; rfl
#print axioms cut
#print axioms nodesH_eq
end RecursiveGate
