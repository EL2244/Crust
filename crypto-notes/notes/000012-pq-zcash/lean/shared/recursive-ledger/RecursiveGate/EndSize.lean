import RecursiveGate.Ends
import RecursiveGate.CallGraphParse
/-! The size of the end: a named table is fixed by the last step of its run, so the list holds at most two more of them than calls. -/
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep List CompiledCircuits
open ChildLayoutSteps (Cell)
variable {α : Type} {N : WholeMessageStep.Lay} {B : Log Wi Cell} {x : N.X}
theorem last {q : IOP _ _ _ α} {u t a} (h : N.fmt.Acc B x q u t a) : coins t ≠ [] → ∃ v e, coins t = coins v ++ [e.2] ∧ N.fmt.Chain B x (u ++ v) e.1 ∧ B e := by
  induction h with
  | ret => exact fun n => (n rfl).elim
  | send _ i | commit _ i => intro n; obtain ⟨v, e, a, b⟩ := i n; rw [append_assoc] at b; exact ⟨_, e, by exact a, b⟩
  | @coin _ _ _ z y s _ a b _ i =>
    intro _; by_cases n : coins s = []; exact ⟨[], (z, y), congrArg (y :: ·) n, (append_nil _).symm ▸ a, b⟩
    obtain ⟨v, e, a, b⟩ := i n; exact ⟨.coin y :: v, e, congrArg (y :: ·) a, by simpa only [append_assoc, singleton_append] using b⟩
  | read _ _ _ i => exact i
namespace Rg
variable {R : Rg} {n m : Nm} {v w : Asg}
/-- e = the last step of n's run -/
def Ends (R : Rg) (B : Log Wi Cell) (n : Nm) (e : Wi × Cell) : Prop := B e ∧ ∃ u, n.G.map (·.2) = coins u ++ [e.2] ∧ R.lay.fmt.Chain B n.id u e.1
attribute [local irreducible] Cn NarrowIop.VK Pn.VWK in
theorem cn_true {i} (a : i ∈ R.ids) : Cn (R.VN i) true := by
  rw [VN, if_pos a]; cases R.sh i with | inl s => rw [Sx.VN, Sum.elim_inl, Shp.VU]; exact (cn_VK (s.builtIop _) ..).map | inr w => rw [Sx.VN, Sum.elim_inr, Shw.VN]; exact (cn_VW w.s.pn ..).map
variable (hc : ¬ sig.Col B)
include hc
theorem Named.ends (a : R.Named B n v) : ∃ e, R.Ends B n e := by
  have i := cn_true a.mem; obtain ⟨t, _, ⟨a, e⟩, -⟩ := a
  obtain ⟨u, y, p, q⟩ := last a fun z => by cases a with | send a => exact nomatch (quiet hc i a z).1
  exact ⟨y, q.2, u, e ▸ p, q.1⟩
theorem Ends.one (h : R.Ok) {e} (p : R.Ends B n e) (q : R.Ends B m e) (a : R.Named B n v) (b : R.Named B m w) : n.id = m.id ∧ v = w := by
  obtain ⟨-, u, p, c⟩ := p; obtain ⟨-, _, q, d⟩ := q; obtain ⟨i, rfl⟩ := R.lay.fmt.chain_uniq hc c d
  refine ⟨i, a.one hc h ?_⟩
  obtain ⟨t, y, ⟨a, e⟩, z, -⟩ := a; obtain ⟨t', y', ⟨b, e'⟩, -, s⟩ := b; rw [← i] at b s; replace e' := e'.trans (q.trans p.symm)
  exact ⟨t', y', ⟨b, e'⟩, (seg1 hc (cn_VN R _) (det hc (cn_VN R _)) a b (e.trans e'.symm)).1 ▸ z, s⟩
end Rg
/-- size: S lists the calls Cs -/
theorem Gt.size {g : Gt} {Ex c Cs n l} {S : List Cu} (t : g.ok = true) (hc : ¬ sig.Col (WB c Cs)) (s : ∀ u, Cs u → u ∈ S) (h : g.Lists Ex (WB c Cs) n l) : l.length ≤ S.length + 2 := by
  classical
  obtain ⟨v, X, L, rfl, ⟨-, -, -, d⟩, -, m⟩ := h
  have : ∀ y ∈ L.erase (n.id, v), ∃ (k : Nm) (e : _), y = (k.id, (g.rd Ex).nar k.id (X k)) ∧ g.R.Named (WB c Cs) k (X k) ∧ g.R.Ends (WB c Cs) k e := fun y u => by
    obtain ⟨a, u⟩ := d.mem_erase_iff.1 u
    obtain rfl | ⟨_, -, k, -, e, -, p⟩ := (m y (.tail _ u)).1.1.cases_tail; exact (a rfl).elim
    exact ⟨k, (p.ends hc).imp fun _ q => ⟨e, p, q⟩⟩
  choose! k e f using this
  have r : ∀ e, WB c Cs e → WholeMessageStep.dg e = cD (lo c (RecursiveGate.top c (uD e.1.1) (ms e.1)).1) := fun e a => by rw [WholeMessageStep.dg, a.1, lo, (CipherLift.top_ps a).1.2]; rfl
  have := (subperm_of_subset ((d.erase _).map_on (f := fun y => (RecursiveGate.top c (uD (e y).1.1) (ms (e y).1)).1) fun y a z b q => by
    have p := Sig.uniq hc (f y a).2.2.1 (f z b).2.2.1 rfl ((r _ (f y a).2.2.1).trans (by rw [q]; exact (r _ (f z b).2.2.1).symm))
    have := (f y a).2.2.one hc (okR_ok (Gt.sp t).1) (p ▸ (f z b).2.2) (f y a).2.1 (f z b).2.1
    rw [(f y a).1, (f z b).1, this.1, this.2]) (forall_mem_map.2 fun y a => s _ ((f y a).2.2.1.2 _ (.head _)))).length_le
  rw [length_map, length_erase] at this; rw [length_cons]; split at this <;> omega
#print axioms Gt.size
end RecursiveGate
