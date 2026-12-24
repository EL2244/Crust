import RecursiveNode.CacheService
import ServiceChild.KeyedSteps
/-! TwoLoose discharged: every V leaf is an object of pay, or of val over linked objects of hs, hv, up, bd. No log here: an object with a child comes with what the child attests (CachedHistory.Kid). -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness CompiledCircuits.FrameRows List
variable (c : Cfg) (h : c.ts = 1) (D : Cs W4) (E : ℕ → W4)
abbrev IQ := c.instQ h c.chid QuadByteHash.p12
/-- file R over the history child is checked on x -/
def CkQ (R : Rel Ck) (x : Ob) (p : Prog) (L : Lay) : Prop := ∃ j gh m g, c.checkQ R x.1.b x.1.cap j p L gh m g = true
def Fk (y : O2) : Prop := checkK y.1.1.g y.2.1 y.1.1.b y.1.1.cap y.1.1.p y.1.1.L = true ∧ 16 < y.1.1.g.n ∧ y.1.1.g.ka = kA
/-- an object of the cache tier; Bt = hs or hv -/
def CObj (Bt : Ob → Prop) (y : O2) : Prop := Fk y ∧ y.1.1.pub ∧ (Bt y.1 ∨ FrameRows.Fill y.1 ∧ (Up y.1 (c.IQ h).x D E ∨ Bd y.1 (c.IQ h).x D c.P E))
def PayL (y : O2) : Prop := FrameRows.Fill y.1 ∧ ∃ p L, c.CkQ c.cut.R y.1 p L ∧ (p.port.map (·.2)).take 4 = y.1.1.F.take 4 ∧ let i := c.cut.inp (wit L decW y.1.2)
  y.2.2 = [.baseStep (.v i.1 i.2)] ∧ CachedHistory.Kid (c.IQ h).o c.P true 13 D i.2.hr (i.2.hist.take 8) false
def ValO (cl : List O2) (y : O2) : Prop := FrameRows.Fill y.1 ∧ FrameRows.Link y.1 (cl.map (·.1)) ∧ ∃ i, Vl y.1 (c.IQ h) D c.P 13 i ∧ y.2.2 = [.baseStep (.v i.1 i.2)]
/-- an object of the pool tier: one that reads no V, or pay, or val -/
def Obj (Pay : O2 → Prop) (sg lk rr : W4 → W4 → Bool) (a : ℕ) (cl : List O2) (y : O2) : Prop :=
  (GoodFrame (c.IQ h) c.P (outQuad c.P true 13 8) sg lk rr a 1 kA y ∧ ∀ x w, .v x w ∉ y.2.2.flatMap (·.base)) ∨ Fk y ∧ (Pay y ∨ c.ValO h D cl y)
variable {c h D E}
attribute [local irreducible] HiddenChild.text HiddenChild.checkAsk HiddenChild.okAll OmPolyForm.omOk CompiledPolyTest.omOk Rel.checkCL
theorem CkQ.cut (tw : c.two = 0) {R x p L} (k : c.CkQ R x p L) : c.cut.R = (cutQuad c.P false true 13 8 16384).R ∧ c.cut.inp (wit L decW x.2) = (cutQuad c.P false true 13 8 16384).inp (wit L decW x.2) ∧
    (∀ o q rs, c.cut.inn o q rs → (cutQuad c.P false true 13 8 16384).inn o q rs) ∧ ∃ Gs j gs, R.checkCL c.cv Gs x.1.b x.1.cap j false p L gs = true := by
  obtain ⟨j, gh, m, g, k⟩ := k
  simp only [checkQ, Bool.and_eq_true, decide_eq_true_eq, cons.injEq, and_true] at k
  obtain ⟨⟨⟨⟨⟨⟨-, e1, e2, e3, e4⟩, k⟩, -⟩, -⟩, -⟩, -⟩ := k
  have e : ∀ {F : ∀ {H}, Cut c.P H → Prop}, F (cutQuad c.P false true 13 8 16384) → F c.cut := fun z => by unfold Cfg.cut cutP; rw [tw, e1, e2, e3, e4]; exact z
  exact ⟨e (F := fun u => u.R = _) rfl, e (F := fun u => u.inp _ = _) rfl, fun _ _ _ => e (F := fun u => u.inn _ _ _ → _) id, _, _, _, k⟩
variable (tw : c.two = 0) (hP : c.P.Ok) (nc : NC (c.IQ h).x.o.H (zero (c.IQ h).o) D) (hE : ∀ k ≤ 8, CachedHistory.cw (val (c.IQ h).x.o) E k = emp (c.IQ h).x.o k)
  {Hv : Ob → Prop} (hv : ∀ x, Hv x → FrameRows.Fill x ∧ ∀ ns, Frm x ns → x.Keeps (CachedHistory.Der (c.IQ h).x.o c.P true 13 5 D))
include hE hv
theorem CObj.keeps {y} (k : c.CObj h D E Hv y) : Frm y.1 y.2.1 ∧ y.1.Keeps (CachedHistory.Der (c.IQ h).x.o c.P true 13 5 D) := by
  obtain ⟨⟨k, l, -⟩, -, q | ⟨s, q⟩⟩ := k
  · have f := (hv _ q).1.frm k l; exact ⟨f, (hv _ q).2 _ f⟩
  · have f := s.frm k l; exact ⟨f, q.elim (·.keeps s (freeQuad ..) f hE) (·.keeps s (freeQuad ..) f hE)⟩
include tw hP nc
theorem stamp {sg lk rr a vs as m B} {ob cl : List O2} (cx : Ctx (c.IQ h).o c.P 13 8 5 D vs as) (fx : filesCQuad (c.IQ h).x.o false (setOf c.P false vs) (c.P.x vs.length) ⊆ D)
    (g : ∀ y ∈ ob, c.Obj h D (c.PayL h B) sg lk rr a cl y) (k : ∀ y ∈ cl, c.CObj h D E Hv y) (l : Links (cl.map (·.1))) (lf : liftC (c.IQ h).o (lifts ((ob.flatMap (·.2.2)).flatMap (·.base))) ⊆ B) (n : ¬ LostHeader kA m (ob ++ cl)) :
    (∀ y ∈ ob, GoodFrame (c.IQ h) c.P (outQuad c.P true 13 8) sg lk rr a 1 kA y) ∧ TwoLoose (c.IQ h).o c.P 13 8 5 B vs as ((ob.flatMap (·.2.2)).flatMap (·.base)) := by
  have kp := keptF (hs := m :: heads2 (ob ++ cl)) (fun a p b q z => Classical.byContradiction fun w => n (.inl ⟨a, p, b, q, z, w⟩)) cl
    (fun y i => have z := (k y i).keeps hE hv; ⟨z.1, (k y i).1.2.2, (k y i).2.1, z.2, fun t => n (.inr ⟨y, mem_append_right _ i, t⟩)⟩) l
    (fun _ i => .tail _ (by rw [heads2, flatMap_append]; exact mem_append_right _ i))
  suffices ∀ y ∈ ob, GoodFrame (c.IQ h) c.P (outQuad c.P true 13 8) sg lk rr a 1 kA y ∧ ∀ x w, .v x w ∈ y.2.2.flatMap (·.base) → _ from
    ⟨fun y i => (this y i).1, lf, fun x w i => by obtain ⟨s, u, i⟩ := mem_flatMap.1 i; obtain ⟨y, j, u⟩ := mem_flatMap.1 u; exact (this y j).2 x w (mem_flatMap.2 ⟨s, u, i⟩)⟩
  intro y j
  obtain ⟨u, v⟩ | ⟨⟨u, v, w⟩, ⟨s, p, L, q, e, r, t⟩ | ⟨s, q, i, e, r⟩⟩ := g y j
  · exact ⟨u, fun _ _ i => (v _ _ i).elim⟩
  · have f := s.frm u v
    obtain ⟨e1, e2, -, _, _, _, b⟩ := q.cut tw
    rw [e1] at b; rw [e2] at r t
    exact ⟨⟨f, r ▸ (s.pay (I := c.IQ h) (D := B) (sg := sg) (lk := lk) (rr := rr) (a := a) (alg := 1) f c.vt_nat b e).1, w⟩, fun _ _ o => by rw [r] at o; cases mem_singleton.1 o; exact .inr (.inl t)⟩
  · have f := s.frm u v
    have z := e.app (sg := sg) (lk := lk) (rr := rr) (a := a) (alg := 1) s (freeQuad ..) f nc hP c.vt_nat
    refine ⟨⟨f, r ▸ z.1, w⟩, fun _ _ o => ?_⟩
    rw [r] at o; cases mem_singleton.1 o
    have ks : 1000 ∈ y.1.1.g.ks := by rw [FrameRows.Cfg.ks, e.1]; exact .head _
    rw [FrameRows.Link, f.2.2] at q
    obtain ⟨x, t, b⟩ := q _ (ten_mem _ ks)
    simp only [Leaf.D.l, cons_append, cons.injEq] at b
    exact .inr (.inr (sem_x (opsQuad_ord ..) (opsQuad_ends _ _ _ _) cx fx nc (z.2 (kp (ln y.2.1 1000, y.1.σ 1000) (.tail _ (mem_flatMap.2 ⟨y, mem_append_left _ j, .tail _ (mem_map.2 ⟨_, ks, rfl⟩)⟩)) x t (w ▸ Leaf.D.ext b.1 b.2.1 b.2.2.1 b.2.2.2.1)))))
omit tw hP nc hE hv
variable {I : Inst} {o : LedgerRules.Ops W4} {k : W4} {x : Ob} {Pay Pay' : O2 → Prop} {Hv' : Ob → Prop}
theorem opn_rt {t bs r} (n : t ≠ 1044) : Opn I t D x bs r → Opn I t (rt o k D) x bs r := fun ⟨pc, p, L, a, b, e, f⟩ => ⟨pc, p, L, a, b, e, rt_of f n⟩
theorem bot_rt {P sv r u} : Bot x I D P E sv r u → Bot x I (rt I.o k D) P E sv r u := fun ⟨a, b, m, bs, v, e, f, g, i⟩ => have n : (if sv then 1042 else 1040) ≠ 1044 := by split <;> decide
  ⟨a, rt_of b n, m, bs, v, e, opn_rt n f, rt_of g n, i.rt⟩
theorem CObj.rt {y} (z : CachedHistory.cw (val (c.IQ h).x.o) E 9 = k) : c.CObj h D E Hv y → c.CObj h (rt (c.IQ h).x.o k D) E Hv y := .imp_right <| .imp_right <| .imp_right <| .imp_right <|
  .imp (fun ⟨a, v, b, e⟩ => ⟨a, v, b, e.rt⟩) fun ⟨a, m, l, v, b, e⟩ => ⟨a, m, l, v, b, e.rt z⟩
theorem Obj.rt {sg lk rr a cl y} : c.Obj h D Pay sg lk rr a cl y → c.Obj h (rt (c.IQ h).x.o k D) Pay sg lk rr a cl y := .imp_right <| .imp_right <| .imp_right
  fun ⟨s, l, i, ⟨n, R, j, p, L, bs, v, a, b, e, f, g, u⟩, r⟩ => ⟨s, l, i, ⟨n, R, j, p, L, bs, v, a, b, e, opn_rt (by decide) f, g.rt, rt_of u (by simp)⟩, r⟩
theorem CObj.mono {y} (f : Hv y.1 → Hv' y.1) : c.CObj h D E Hv y → c.CObj h D E Hv' y := .imp_right <| .imp_right <| .imp_left f
theorem Obj.mono {sg lk rr a cl y} (f : Fk y → Pay y → Pay' y) : c.Obj h D Pay sg lk rr a cl y → c.Obj h D Pay' sg lk rr a cl y := .imp_right fun z => ⟨z.1, z.2.imp_left (f z.1)⟩
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.stamp
