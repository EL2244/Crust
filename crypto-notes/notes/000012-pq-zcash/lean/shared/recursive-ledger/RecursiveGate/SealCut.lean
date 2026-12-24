import RecursiveGate.RegistryGate
/-! The cut for a seal: an assignment of a circuit with true calls, its public words and the compiled decider give accepted children, or Bad. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep RecursiveVerifier.ProductDecider RecursiveVerifier.NodeText CompiledCircuits RecursiveGate.RootCheck List
/-- the compiled decider on the header m -/
def Rg.dec (R : Rg) (i : ℕ) (m : List K) : Bool := decF R.k R.C (R.nb i + 2) (R.nb i) (R.ib i) (f3 (m.drop 10) (R.np i + 1))
/-- the decider is exact -/
theorem Rg.dec_iff {R : Rg} {i m} (f : Fine R i) : R.dec i m = true ↔ R.Dec i m := by
  have l : 14 ≤ R.nb i + 2 ∧ 6 ≤ R.nb i := by have := f.1.2.2; omega
  have e : ∀ v, decF R.k R.C (R.nb i + 2) (R.nb i) (R.ib i) ((f3 (m.drop 10) (R.np i + 1)).set! (R.np i) v) = true → φ v = mle (Rn (R.np i) (dE (m.drop 10))) (Mx (R.nb i + 2) (R.nb i) (Mt R.k R.C)) := fun v d => by
    have := decF_ok f.2.1 l f.2.2.2 d
    refine ((congrArg φ (Array.getElem!_set!_self _ (R.np i) v (by simp [f3])).symm).trans this).trans (congrArg (mle · _) (R_cg fun j u => ?_))
    rw [Array.getElem!_set!_ne _ (R.np i) _ _ (Nat.ne_of_gt u), f3, φ_tab]; exact if_pos (Nat.lt_succ_of_lt u)
  have z : φ (f3 (m.drop 10) (R.np i + 1))[R.np i]! = dE (m.drop 10) (R.np i) := by rw [f3, φ_tab]; exact if_pos (Nat.lt_succ_self _)
  unfold Rg.dec Rg.Dec; rw [← z]; have s : (f3 (m.drop 10) (R.np i + 1)).size = R.np i + 1 := by simp [f3]
  generalize f3 (m.drop 10) (R.np i + 1) = A at *
  have q : ∀ v, valA R.k R.C (R.nb i + 2) (R.nb i) (R.ib i) (A.set! (R.np i) v) = valA R.k R.C (R.nb i + 2) (R.nb i) (R.ib i) A := fun v => by
    have : ∀ a b, b ≤ R.np i → (A.set! (R.np i) v).extract a b = A.extract a b := fun a b u => Array.ext (by simp) fun j x y => by
      simp only [Array.size_extract] at y; simp only [Array.getElem_extract, Array.set!_eq_setIfInBounds]; exact Array.getElem_setIfInBounds_ne _ (by omega)
    unfold valA; rw [this, this, this, this] <;> unfold Rg.np <;> omega
  have := e (valA R.k R.C (R.nb i + 2) (R.nb i) (R.ib i) A) (by
    simp only [decF, q, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨(Array.size_setIfInBounds ..).trans s, Array.getElem!_set!_self _ (R.np i) _ (by omega)⟩)
  simp only [decF, Bool.and_eq_true, decide_eq_true_eq, ← this]
  exact ⟨fun d => congrArg φ d.2, fun d => ⟨s, φ_inj d⟩⟩
namespace Rg
variable (R : Rg) (B : Log Wi ChildLayoutSteps.Cell) (i : ℕ) (ks : List Nm) (m : List K)
/-- two messages with one digest, or THIS fold led from a false claim to a true one -/
def Bad : Prop := sig.Col B ∨ Forall₂ (R.Kid B) (R.kids i) ks ∧ R.Fold B i ks m ∧ R.Dec i m ∧ ∃ y ∈ ks, ¬ (R.Dec y.id y.m ∧ R.Tru y)
variable {R B i ks m} (a : i ∈ R.ids)
include a
theorem Bad.last (b : R.Bad B i ks m) : ¬ R.Last B := fun l => b.elim l.1 fun ⟨p, q, r, y, u, v⟩ => v (l.2 i a _ _ p q r y u)
attribute [local irreducible] dec Dec Tru Fold Kid in
theorem cut {T : Rd} {w} (o : R.Ok) (r : R.Reads T) (f : ∀ j ∈ R.ids, Fine R j) (t : T.Rows i w) (b : ∀ e, T.Ms i w e → B e) (p : Pa B [] m (cD (Leaf.d4 w 169))) (k : w4 m 2 = R.key) (c : R.dec i m = true) :
    R.Bad B i (T.kd i w) m ∨ m = T.hd i w ∧ ∀ y ∈ T.kd i w, R.Acc B y ∧ R.Tru y ∧ R.dec y.id y.m = true := or_iff_not_imp_left.2 fun n => by
  have nc := fun x => n (.inl x); have x := (r i a).1 w t; have e := p.uniq nc (x.1.mono b) rfl; have c := (dec_iff (f i a)).1 c
  have z := fun p q s y u => by_contra fun v : ¬ (R.Dec y.id y.m ∧ R.Tru y) => n (.inr ⟨p, q, s, y, u, v⟩)
  refine ⟨e, fun y u => ?_⟩; subst e
  have A := link o r nc a t b p k c z y u; obtain ⟨q1, -, q3⟩ := x.2.2 k
  exact ⟨A, (z (q1.imp fun _ _ => Kid.mono b) ((q3 (ne_nil_of_mem u)).mono b) c y u).2, (dec_iff (f _ A.1)).2 A.2.2.2.1⟩
end Rg
namespace Gt
variable (g : Gt) (i : ℕ) (w : Asg)
noncomputable def kd : List Nm := GenericNodeText.kd tv g.R g.X i (g.a i) realC w (g.Calls i w)
variable {g i w} {B : Log Wi ChildLayoutSteps.Cell} {m : List K} (t : g.ok = true) (a : i ∈ g.R.ids)
include a t
theorem fine : Fine g.R i := by obtain ⟨s, n, rfl, -⟩ := row t a; obtain ⟨-, q, p, -⟩ := okB_id (okR_b (sp t).1) n; exact ⟨⟨a, p.2.1, p.2.2.1⟩, okB_k (okR_b (sp t).1), q.1, fun j _ => q.2.1 j⟩
variable (r : g.Rows i w)
include r
attribute [local irreducible] GenericNodeText.nodeOk LedgerRules.BackendDecider.CarryBlocks.wideOk tableC glueC GenericNodeText.txt shOf xof realC
theorem frame : let ρ := GenericNodeText.env tv g.R g.X i (g.a i) realC w; let y := (GenericNodeText.txt tv g.R g.X i).1
    GenericNodeText.NodeOk ρ (g.Calls i w) g.R i (GenericNodeText.nd tv g.R g.X i) y.1 y.2 ∧ (Leaf.d4 w 169 = NodeText.V4 ρ y.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ vk ρ (GenericNodeText.ports y.2) = (g.F i).map w :=
  GenericNodeText.node_ok (tv_ok (okR_ok (sp t).1)) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) (Bool.and_eq_true_iff.1 ((sp t).2.2 i a)).1 r.1 (blk_bk r.2.1) (by have := r.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this])
/-- rows fix id and band of the public words -/
theorem band : w 173 = .ofNat 64 i ∧ g.X.lo i ≤ (w 174).toNat ∧ (w 174).toNat ≤ g.X.hi i := have ⟨n, p, _⟩ := frame t a r; ⟨p.2.1.trans n.1, p.2.2.1 ▸ n.2.1⟩
variable {ka : Leaf.Dg} (l : m.length ≤ 2048) (d : (xof realC ka m 0).1 = Leaf.d4 w 169) (k : w4 m 2 = g.R.key) (c : g.R.dec i m = true) (b : ∀ e, WB realC (g.Calls i w) e → B e) (h : Has (xof realC) B (ka.l ++ m))
include l d k c b h
/-- m = a header with the table's public digest; B holds the table's messages and m -/
theorem cut : g.R.Bad B i (g.kd i w) m ∨ m = GenericNodeText.hd tv g.R g.X i (g.a i) realC w ∧ ∀ y ∈ g.kd i w, g.R.Acc B y ∧ g.R.Tru y ∧ g.R.dec y.id y.m = true :=
  Rg.cut a (okR_ok (sp t).1) (reads (fun _ _ => True) t) (fun _ => fine t) r b (by have p := has_pa l h; rwa [d] at p) k c
/-- A SEAL (one slot p, no trapdoor, the child's root is the app's): the child has an id of p, the same root, no higher rank, its header under the header key, and is accepted with true claims -/
theorem kid {p} (s : g.kids i = [p] ∧ g.X.tp i = false ∧ (g.F i).take 4 = ((g.F i).drop 4).take 4) : g.R.Bad B i (g.kd i w) m ∨ ∃ y, g.kd i w = [y] ∧ (y.id ∈ p ∧ w4 y.m 6 = w4 m 6 ∧ (y.m.getD 1 0).toNat ≤ g.X.hi i) ∧
    (y.m.length = 10 + 3 * (g.R.np y.id + 1) ∧ cD (xof realC g.X.ka y.m 0).1 = y.d) ∧ g.R.Acc B y ∧ g.R.Tru y ∧ g.R.dec y.id y.m = true := (cut t a r l d k c b h).imp_right fun ⟨e, A⟩ => by
  obtain ⟨⟨-, n, -, u, q, -⟩, -, f⟩ := frame t a r
  have o := (GenericNodeText.nd_ok (ρ := GenericNodeText.env tv g.R g.X i (g.a i) realC w) (C := g.Calls i w) (tv_ok (R := g.R) (okR_ok (sp t).1)) (by have := (Bool.and_eq_true_iff.1 ((sp t).2.2 i a)).1; unfold GenericNodeText.nodeOk at this; exact (Bool.and_eq_true_iff.1 this).1)).2.2.2.2
  replace u := u.resolve_right fun x => by have := x.1; rw [show (GenericNodeText.nd tv g.R g.X i).tp = false from s.2.1] at this; cases this
  simp only [kd, GenericNodeText.kd, GenericNodeText.hd] at A e ⊢
  rw [show (GenericNodeText.nd tv g.R g.X i).kids = map _ (g.kids i) from rfl, s.1] at q o
  generalize (GenericNodeText.txt tv g.R g.X i).1.2 = ks at *
  obtain _ | @⟨_, x, _, _, ⟨⟨x1, ⟨z, z1, z2, z3, z4⟩, x3, x4, -⟩, -⟩, ⟨⟩⟩ := q
  refine ⟨_, rfl, ⟨x3, ?_, x4.1.trans n.2⟩, ⟨x1.trans (congrArg GenericNodeText.Dm.n ((o _ (.head _)).2 _ x3).2.1), by erw [← z2, ← z3, WholeMessageStep.dg, z1.1]; unfold xo; rw [z4]; rfl⟩, A _ (.head _)⟩
  have y := congrArg (map w) s.2.2; rw [map_take, map_take, map_drop, ← f] at y
  refine (D4_q4 x.m 6).symm.trans ?_
  rw [e, w4, ← D4_q4, show D4 _ (q4 (GenericNodeText.hdr _ 0) 6) = NodeText.cD (Leaf.d4 (GenericNodeText.env tv g.R g.X i (g.a i) realC w).v 6) by rw [D4_q4, Rows.D.of, GenericNodeText.hdr_v 0 (by omega), GenericNodeText.hdr_v 0 (by omega), GenericNodeText.hdr_v 0 (by omega), GenericNodeText.hdr_v 0 (by omega)]; rfl, u]
  exact D4_of (y := (q4 x.m 6).l) (e := []) y.symm
#print axioms cut
#print axioms kid
end Gt
end RecursiveGate
