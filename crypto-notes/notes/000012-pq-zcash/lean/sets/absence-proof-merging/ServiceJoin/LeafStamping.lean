import ServiceJoin.OwnHistorySteps
import RecursiveNode.AnyChainIdEnds
/-! Join: every V leaf is pay, or val over linked cache objects that keep Jn.Der. One instance (no keyed call), one list of calls. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows
namespace FrameRows
open LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory List
set_option autoImplicit false
variable {x : Ob} {I : Inst} {R : Rel Ck} {p : Prog} {L : Lay} {D : Cs W4} {ns r bs : List Nat} {v : Vars W4 U Bool} {P : LedgerRules.ChainCircuits.Par} {E : Nat → W4} {d : Nat}
/-- the glue is checked (checkGJ); its ports are the frame's, then r -/
def GJ (I : Inst) (R : Rel Ck) (x : Ob) (bs r : List Nat) (v : Vars W4 U Bool) : Prop := ∃ ds es p L, R.checkGJ I.cv x.1.b x.1.cap bs ds es p L = true ∧ p.port.map (·.2) = x.1.F.take 8 ++ (x.1.F.drop 14).take 4 ++ r ∧ v = wit L decW x.2
theorem Fill.gj (s : Fill x) (f : FreeJ I.o realC) (hN : R.Natural) (bit : ∀ c ∈ bs, Bit (x.2 c)) (g : GJ I R x bs r v) (k : Frm x ns) (n : x.1.g.kids ≤ 2) :
    ∃ y, R.Holds I.o v y (decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) ++ (grp (r.map x.2)).map decW) := by
  obtain ⟨_, c, o, hL, s⟩ := s; obtain ⟨_, _, p, L, g, e, rfl⟩ := g
  have al : (grp ((p.port.map (·.2)).map x.2)).map decW = decW (d4 (x.σ 0) 300) :: x.1.g.ks.map (fun o => decW (d4 (x.σ o) 6)) ++ (grp (r.map x.2)).map decW := by
    rw [e, map_append, map_append, map_take, map_take, map_drop, k.2.2, Cfg.ks]
    match x.1.g.kids, n with | 0, _ | 1, _ | 2, _ => rfl
  obtain ⟨z, u, q⟩ := check_sat hL (extH I.o decW encW) s.1 s.2.1 g (tabX_holds s.1 s.2.2 bit)
  obtain ⟨a, -, b⟩ := hN (homJ (ρ := L.env x.2 c (extH I.o decW encW)) (cv := I.cv) (o.on I) rfl (show FreeJ I.o c by unfold FreeJ; rw [o.cmp]; exact f)) vars
  refine ⟨_, ?_, rfl, ?_⟩ <;> rw [← wit_eq L x.2 c (extH I.o decW encW)]
  · rw [a]; simpa only [Rel.stmJ, forall_mem_flatMap, forall_mem_map, zeros_iff (ρ := L.env x.2 c (extH I.o decW encW)) (o.on I)] using z
  · rw [b, ← al, ← q]; simp only [Rel.stmJ, grp_flat, map_map]; rfl
variable (I P E D x) in
/-- hs but for the child: r = columns of the file's word, u = the file's variables -/
def HsJ (r : List Nat) (u : Vars W4 U Bool) : Prop := let t := 1040; x.1.g.kids = 0 ∧ (t, (hR false).port (val I.o) u) ∈ D ∧
  ∃ m bs v, GJ I (hsR P E false m) x bs r v ∧ Opn I t D x bs r ∧ (t, v.w 1 :: pws (val I.o) v) ∈ D ∧ HsC P D v I.o false m
section
variable (s : Fill x) (f : FreeJ I.o realC) (k : Frm x ns) (hE : ∀ k ≤ 8, CachedHistory.cw (val I.o) E k = emp I.o k)
include s f k hE
theorem HsJ.keeps (hP : P.Ok) (nc : NC I.o.H (zero I.o) D) {u} (h : HsJ x I D P E r u) (e : Shows x r ((hR false).out (val I.o) u)) (kid : CachedHistory.Kid I.o P true d D (u.w 0) ((range 8).map (frow u)) false) :
    x.Keeps (Jn.Der I.o P true d 5 D) := fun _ => by
  obtain ⟨n, b, m, bs, v, g, op, a, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨y, h⟩ := s.gj f (hs_nat _ _ _ _) (s.bits nc (l := [u.w 0]) (hr := u.w 0) (ports := (range 8).map (frow u)) op rfl b e) g k (by omega)
  rw [Cfg.ks, n, e] at h
  have t := hs_tie I.num nc a b (cons.inj (cons.inj h.2.2).2).1
  obtain ⟨z, u, w⟩ := Jn.hs_step hP hE h (t.1 ▸ t.2 ▸ kid) a1 a2 a3 a4 a5
  exact (cons.inj u).1 ▸ w
end
variable {sg lk rr : W4 → W4 → Bool} {a : Nat} {alg : U}
variable (I P D d x) in
/-- val: file O and the glue; i = the V input read off -/
def VlJ (i : VIn W4 U Bool) : Prop := x.1.g.kids = 1 ∧ ∃ R j p L bs v, (oR P d R).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true ∧ i = (cutQuad P false true d 8 R).inp (wit L decW x.2) ∧ let r := (p.port.map (·.2)).take 4
  GJ I (valR P) x bs r v ∧ Opn I 1041 D x bs r ∧ ValC P D v I.o ∧ (1041, i.1.D (val I.o) :: i.1.anc :: (val I.o).n i.2.e :: (wordsQuad (val I.o) i.2.hr (i.2.hist.take 8)).tail) ∈ D
theorem VlJ.app (s : Fill x) (f : FreeJ I.o realC) (k : Frm x ns) (nc : NC I.o.H (zero I.o) D) (hP : P.Ok) (vt : P.vt.Nat) {i} (h : VlJ x I D P d i) :
    App2 I P (outQuad P true d 8) sg lk rr a alg x [.baseStep (.v i.1 i.2)] ∧ (Jn.Der I.o P true d 5 D (decW (d4 (x.σ 1000) 6)) → Jn.Val I.o P true d 5 D i.1.anc i.2.e (i.2.hist.take 8)) := by
  obtain ⟨n, R, j, p, L, bs, v, c, rfl, g, op, u, b⟩ := h
  have ⟨a, w⟩ := s.leaf (o_nat vt) c
  obtain ⟨y, h⟩ := s.gj f (val_nat _) (s.bits (I := I) nc (l := [_, _, _]) op rfl b w) g k (by omega)
  rw [Cfg.ks, n, w] at h
  have q1 := cons.inj h.2.2; have q2 := cons.inj q1.2; have q3 := (cons.inj q2.2).1; have z := cons.inj (nc.args u.2.2.2 b q3).2
  exact ⟨one (q1.1.symm.trans (by rw [z.1, (cons.inj z.2).1]; rfl)) fun _ _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 a⟩))⟩,
    fun t => (Jn.val_tie (o := I.o) I.num nc u.2.2.2 b q3 (Jn.val_step hP h (by rw [q2.1]; exact t) u.1 u.2.1 u.2.2.1).2).2⟩
end FrameRows
end CompiledCircuits
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
variable (c : Cfg) (h : c.ts = 1) (D : Cs W4)
def ValJ (cl : List O2) (y : O2) : Prop := FrameRows.Fill y.1 ∧ FrameRows.Link y.1 (cl.map (·.1)) ∧ ∃ i, VlJ y.1 (c.IQ h) D c.P 13 i ∧ y.2.2 = [.baseStep (.v i.1 i.2)]
/-- an object of the pool tier: one that reads no V, or pay, or val -/
def ObjJ (Pay : O2 → Prop) (sg lk rr : W4 → W4 → Bool) (a : ℕ) (cl : List O2) (y : O2) : Prop :=
  (GoodFrame (c.IQ h) c.P (outQuad c.P true 13 8) sg lk rr a 1 kA y ∧ ∀ x w, .v x w ∉ y.2.2.flatMap (·.base)) ∨ Fk y ∧ (Pay y ∨ c.ValJ h D cl y)
variable {c h D}
theorem empJ : ∀ k ≤ 8, CachedHistory.cw (val (c.IQ h).o) c.Eb k = emp (c.IQ h).o k := fun k l => (empQuad c h k l).trans (emp_px k)
theorem ObjJ.wf {Pay Pay' : O2 → Prop} {sg lk rr a cl y} (f : Fk y → Pay y → Pay' y) : c.ObjJ h D Pay sg lk rr a cl y → c.ObjJ h (wf D) Pay' sg lk rr a cl y := .imp_right fun z => ⟨z.1, z.2.imp (f z.1)
  fun ⟨s, l, i, ⟨n, R, j, p, L, bs, v, a, b, e, f, ⟨g1, g2, g3, g4⟩, u⟩, r⟩ => ⟨s, l, i, ⟨n, R, j, p, L, bs, v, a, b, e, opn_wf (by decide) f,
    ⟨cr_wf g1, lift_wf g2, fun j l => ⟨un_wf (g3 j l).1, ev_wf (g3 j l).2⟩, wf_pl g4 (by simp [Pl])⟩, wf_pl u (by simp [Pl])⟩, r⟩⟩
theorem hsJ_wf {x I P E r u} : HsJ x I D P E r u → HsJ x I (wf D) P E r u := fun ⟨a, b, m, bs, v, e, f, g, i1, i2, i3, i4, i5⟩ => have n : Pl 1040 := by decide
  ⟨a, wf_pl b n, m, bs, v, e, opn_wf n f, wf_pl g n, wf_pl i1 (by decide : Pl DomainTagNumber.an), lift_wf i2, fun j l => un_wf (i3 j l), page_wf i4, cr_wf i5⟩
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem stampJ (tw : c.two = 0) (nc : NC (c.IQ h).o.H (zero (c.IQ h).o) D) {sg lk rr a vs as m} {ob cl : List O2} (cx : Ctx (c.IQ h).o c.P 13 8 5 D vs as)
    (g : ∀ y ∈ ob, c.ObjJ h D (c.PayL h D) sg lk rr a cl y) (k : ∀ y ∈ cl, Fk y ∧ y.1.1.pub ∧ Frm y.1 y.2.1 ∧ y.1.Keeps (Jn.Der (c.IQ h).o c.P true 13 5 D)) (l : Links (cl.map (·.1)))
    (lf : liftC (c.IQ h).o (lifts ((ob.flatMap (·.2.2)).flatMap (·.base))) ⊆ D) (n : ¬ LostHeader kA m (ob ++ cl)) :
    (∀ y ∈ ob, GoodFrame (c.IQ h) c.P (outQuad c.P true 13 8) sg lk rr a 1 kA y) ∧ TwoLoose (c.IQ h).o c.P 13 8 5 D vs as ((ob.flatMap (·.2.2)).flatMap (·.base)) := by
  have kp := keptF (hs := m :: heads2 (ob ++ cl)) (fun a p b q z => Classical.byContradiction fun w => n (.inl ⟨a, p, b, q, z, w⟩)) cl
    (fun y i => have z := k y i; ⟨z.2.2.1, z.1.2.2, z.2.1, z.2.2.2, fun t => n (.inr ⟨y, mem_append_right _ i, t⟩)⟩) l
    (fun _ i => .tail _ (by rw [heads2, flatMap_append]; exact mem_append_right _ i))
  suffices ∀ y ∈ ob, GoodFrame (c.IQ h) c.P (outQuad c.P true 13 8) sg lk rr a 1 kA y ∧ ∀ x w, .v x w ∈ y.2.2.flatMap (·.base) → _ from
    ⟨fun y i => (this y i).1, lf, fun x w i => by obtain ⟨s, u, i⟩ := mem_flatMap.1 i; obtain ⟨y, j, u⟩ := mem_flatMap.1 u; exact (this y j).2 x w (mem_flatMap.2 ⟨s, u, i⟩)⟩
  intro y j
  obtain ⟨u, v⟩ | ⟨⟨u, v, w⟩, ⟨s, p, L, q, e, r, t⟩ | ⟨s, q, i, e, r⟩⟩ := g y j
  · exact ⟨u, fun _ _ i => (v _ _ i).elim⟩
  · have f := s.frm u v
    obtain ⟨e1, e2, -, _, _, _, b⟩ := q.cut tw
    rw [e1] at b; rw [e2] at r t
    exact ⟨⟨f, r ▸ (s.pay (I := c.IQ h) (D := D) (sg := sg) (lk := lk) (rr := rr) (a := a) (alg := 1) f c.vt_nat b e).1, w⟩, fun _ _ o => by rw [r] at o; cases mem_singleton.1 o; exact .inr (.inl t)⟩
  · have f := s.frm u v
    have z := e.app (sg := sg) (lk := lk) (rr := rr) (a := a) (alg := 1) s (freeJ c h) f nc cx.1 c.vt_nat
    refine ⟨⟨f, r ▸ z.1, w⟩, fun _ _ o => ?_⟩
    rw [r] at o; cases mem_singleton.1 o
    have ks : 1000 ∈ y.1.1.g.ks := by rw [FrameRows.Cfg.ks, e.1]; exact .head _
    rw [FrameRows.Link, f.2.2] at q
    obtain ⟨x, t, b⟩ := q _ (ten_mem _ ks)
    simp only [Leaf.D.l, cons_append, cons.injEq] at b
    exact .inr (.inr (Jn.Val.sem (opsQuad_ord ..) (c.IQ h).num (opsQuad_ends _ _ _ _) nc cx (z.2 (kp (ln y.2.1 1000, y.1.σ 1000) (.tail _ (mem_flatMap.2 ⟨y, mem_append_left _ j, .tail _ (mem_map.2 ⟨_, ks, rfl⟩)⟩)) x t (w ▸ Leaf.D.ext b.1 b.2.1 b.2.2.1 b.2.2.2.1)))))
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.stampJ
