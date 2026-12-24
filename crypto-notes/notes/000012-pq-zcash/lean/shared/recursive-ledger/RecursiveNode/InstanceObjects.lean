import RecursiveNode.ChildAttests
import ServiceChild.FilledTables
/-! What the test FilledTables.inst gives: the objects, as the ends take them. -/
set_option autoImplicit false
namespace CompiledCircuits.FilledTables
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List
section
variable {o : LedgerRules.Ops W4} {P : Par} {E : ℕ → W4} {v : Vars W4 U Bool} {«D» : Cs W4}
theorem ev_of : ∀ {p x}, evL o x p ⊆ D → CachedHistory.Ev o D x p
  | [], _, _ => trivial | _ :: _, _, h => ⟨h (.head _), ev_of (cons_subset.1 h).2⟩
theorem full_of {g} : ∀ {k i}, fullL o g k i ⊆ D → Full o D g k i
  | 0, _, _ => trivial | _ + 1, _, h => have z := append_subset.1 (cons_subset.1 h).2; ⟨h (.head _), full_of z.1, full_of z.2⟩
theorem page_of {g} (h : pageL o g ⊆ D) : Page o 5 D g := have z := append_subset.1 h; ⟨full_of z.1, fun _ l => z.2 (mem_map_of_mem (mem_range.2 l))⟩
theorem st_of {k p s n} (h : stL o P v k p s n ⊆ D) : stE P o D v k p s n := fun _ l => h (mem_map_of_mem (mem_range.2 l))
theorem ln_of {n} : ∀ {i}, lnL o P E v n i ⊆ D → lnE P E o D v n i
  | 0, h => st_of h | _ + 1, h => have z := append_subset.1 h; ⟨ln_of z.1, st_of z.2⟩
theorem at8 {g : ℕ → Cs W4} (h : (range 8).flatMap g ⊆ D) {i} (l : i < 8) : g i ⊆ D := fun _ m => h (mem_flatMap.2 ⟨i, mem_range.2 l, m⟩)
theorem up_of (h : upL o v ⊆ D) : UpC D v o := by
  simp only [upL, cons_subset, append_subset] at h; obtain ⟨a, b, c, d, e, f, g, i, -⟩ := h
  exact ⟨a, b, fun _ l => by have := at8 c l; simp only [cons_subset] at this; exact ⟨this.1, this.2.1, this.2.2.1, ev_of this.2.2.2⟩, full_of d, full_of e, ev_of f, ev_of g, i⟩
theorem bd_of {n} (h : bdL o P E v n ⊆ D) : BdC P D E v o n := by
  simp only [bdL, cons_subset, append_subset] at h; obtain ⟨a, b, c, d, e, -⟩ := h
  exact ⟨a, ln_of b, fun _ l => by have := at8 c l; simp only [cons_subset] at this; exact ⟨this.1, ev_of this.2.2, this.2.1⟩, page_of d, e⟩
theorem hs_of {sv n} (h : hsL o P v sv n ⊆ D) : HsC P D v o sv n := by
  simp only [hsL, cons_subset, append_subset] at h; obtain ⟨a, b, c, d, e, -⟩ := h
  exact ⟨a, b, fun _ l => c (mem_map_of_mem (mem_range.2 l)), page_of d, e⟩
theorem val_of (h : valL o P v ⊆ D) : ValC P D v o := by
  simp only [valL, cons_subset, append_subset] at h; obtain ⟨a, b, c, d⟩ := h
  exact ⟨a, c, fun _ l => by have := cons_subset.1 (at8 d l); exact ⟨this.1, ev_of this.2⟩, b⟩
end
theorem bk_of {z} (h : bkB z = true) : Leaf.BK (fun t lf k p q lo hi => realC t lf k p q = (lo, hi)) z := by
  simp only [bkB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, all_eq_true, mem_range, decide_eq_true_eq] at h
  have e : ∀ {x y : Leaf.Dg}, x.l = y.l → x = y := fun e => by simp only [Leaf.D.l, cons.injEq] at e; exact Leaf.D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1
  obtain ⟨⟨g, s⟩, a, b, c, d⟩ := h
  refine ⟨fun o => ?_, fun u l o => (s u l).resolve_left (by simp [o]), a, b, fun i l => ?_, d⟩
  · have g := g.resolve_left (by rw [o]; nofun); exact ⟨_, Prod.ext (e g.1) rfl, fun o => e (g.2.resolve_left (by rw [o]; nofun))⟩
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le c (Nat.pow_le_pow_right (n := 2) (by omega) l))
theorem nc_of {H z D} (h : ncB H z D = true) : NC H z D := by
  simp only [ncB, all_map, all_eq_true, Function.comp, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨fun a m b n e => ((h a m).2 b n).resolve_left (· e), fun a m => (h a m).1⟩
theorem srv_of {o : LedgerRules.Ops W4} {lo out D} : ∀ {l c k}, srvB o lo out l c k = true → srvC o l k ⊆ D → Srv o 13 D lo out c k
  | [], _, _, h, _ => nomatch h
  | r :: l, c, k, h, s => by
    simp only [srvB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, all_eq_true, mem_range] at h
    simp only [srvC, cons_subset, append_subset] at s
    obtain ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, f⟩ := h
    have ok : r.OkLink o 13 (r.ka (val o) 13) c := ⟨a, b, d, fun j x y => by simpa [y] using e j x⟩
    have ps : r.Pass o 13 := fun j x y => by simpa [y] using e j x
    exact f.elim (fun f => .one ok ps s.2.1 s.1 f.1 f.2) fun f => .more ok ps s.2.1 s.1 (srv_of f s.2.2)
theorem tn_eq : ∀ l, tn l = ten l := fun l => by fun_induction tn l <;> simp only [ten, *]
variable (c : CompiledCircuits.Cfg) (a : FilledTables.Adv)
def ob (x : It) : Ob := (⟨a.b x.1, 3904, fr c x.1, (a.f x.1).1, (a.f x.1).2, fun _ => [], x.1 != 10⟩, x.2.1)
def o2 (x : It) : O2 := (ob c a x, kn x.1, if x.1 < 5 then [] else [.baseStep (.v (vin c a x.1 x.2.1).1 (vin c a x.1 x.2.1).2)])
variable {c a}
theorem fill_of {x : It} (h : satB (a.b x.1) x.2.1 = true) : FrameRows.Fill (ob c a x) := by
  simp only [satB, Bool.and_eq_true, beq_iff_eq, all_eq_true, mem_range, decide_eq_true_eq] at h
  exact ⟨_, realC, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => id, h.1.1, fun i l => bk_of (h.1.2 i l), h.2⟩
theorem lk_of {x l} (h : lkB a x l = true) : FrameRows.Link (ob c a x) ((l.map (o2 c a)).map (·.1)) := fun s m => by
  simp only [lkB, tn_eq, all_eq_true, any_eq_true, beq_iff_eq] at h
  obtain ⟨y, u, e⟩ := h s m; exact ⟨_, mem_map_of_mem (mem_map_of_mem u), e⟩
theorem lks_of : ∀ {l}, lks a l = true → FrameRows.Links ((l.map (o2 c a)).map (·.1))
  | [], _ => trivial | _ :: _, h => have h := Bool.and_eq_true_iff.1 h; ⟨fun _ => lk_of h.1, lks_of h.2⟩
variable (n : c.ts = 1) {D : Cs W4} {x : It} {R : Rel Ck}
attribute [local irreducible] Rel.checkX Rel.checkC Rel.checkCL checkK Cfg.checkQ Cfg.checkSv
theorem gx_of {bs r} (h : gxB c a R x.1 bs r = true) : GX (c.IQ n).x R (ob c a x) bs r (wt (a.g x.1) x.2.1) :=
  have h := Bool.and_eq_true_iff.1 h; ⟨_, _, _, _, h.1, of_decide_eq_true h.2, rfl⟩
theorem op_of {t} (h : opB c a R t x.1 = true) (m : opnL (c.IQ n).x.o (wt (a.op x.1) x.2.1) t ∈ D) : let r := (pc (a.fi x.1)).take 4
    GX (c.IQ n).x R (ob c a x) (bes a x.1) r (wt (a.g x.1) x.2.1) ∧ Opn (c.IQ n).x t D (ob c a x) (bes a x.1) r := by
  simp only [opB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨gx_of n h.1, _, _, _, h.2.1, h.2.2.2, forall_mem_map.2 fun j l => ⟨j, mem_range.1 l, ?_⟩, m⟩
  have := mem_range.1 l; have := h.2.2.1; rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl
theorem bot_of {sv m} (k : kn x.1 = []) (h : opB c a (hsR c.P (eE c) sv m) (if sv then 1042 else 1040) x.1 = true) (s : botL c a x sv (if sv then 1042 else 1040) m ⊆ D) :
    Bot (ob c a x) (c.IQ n).x D c.P c.Eb sv ((pc (a.fi x.1)).take 4) (wit (a.fi x.1).2 decW x.2.1) := by
  simp only [botL, cons_subset] at s
  have g := op_of n h s.2.1
  exact ⟨by simp [ob, fr, FrameRows.Cfg.kids, k], s.1, m, _, _, g.1, g.2, s.2.2.1, hs_of s.2.2.2⟩
theorem fk_of (h : frB c a x.1 = true) : Cfg.Fk (o2 c a x) := ⟨h, by simp only [o2, ob, fr]; split <;> omega, rfl⟩
/-- The instance: objects of all kinds in the lists, linked and tied, on one list of calls with no collision under either reading -/
theorem inst_ok {p v l} (t : inst c a p v l = true) (sg lk rr d R r) : let D := (p :: v :: l).flatMap (cal c a); let cl := l.map (o2 c a); let o := (c.IQ n).o
    (Cfg.Fk (o2 c a p) ∧ c.PayL n D (o2 c a p)) ∧ (Cfg.Fk (o2 c a v) ∧ c.ValO n D cl (o2 c a v)) ∧ (∀ y ∈ [p, v].map (o2 c a), c.Obj n D (c.PayL n D) sg lk rr d cl y) ∧ (∀ y ∈ cl, c.CObj n D c.Eb (c.BtL n D) y) ∧ FrameRows.Links (cl.map (·.1)) ∧
    Tied c.nt c.chid ((p :: v :: l).map (o2 c a)) ∧ NC o.H (zero o) D ∧ Cfg.Wd c n D D c.nt c.chid c.P ⟨c.P, 13, 8, R, r, none⟩ := by
  intro D cl o
  have sub : ∀ x ∈ p :: v :: l, cal c a x ⊆ D := fun x m _ z => mem_flatMap.2 ⟨x, m, z⟩
  simp only [inst, dumps, lks, ncs, all_cons, all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq, all_eq_true] at t
  obtain ⟨⟨⟨⟨⟨q1, ⟨q5, e5⟩, q3, q0, o1, o3, o0, g2, g4, ⟨f1, f2, f3, f4, f5, f0⟩, ka, tw⟩, sp, sv, sl⟩, i5, i0, il⟩, lv, ll⟩, n1, n2⟩ := t
  have n1 : NC o.H (zero o) D := nc_of n1
  have n2 : NC (c.IQ n).x.o.H (zero o) D := nc_of n2
  clear_value D
  have K : c.K = 16384 := by unfold qB Cfg.checkQ at q1; simp only [Bool.and_eq_true, decide_eq_true_eq, cons.injEq] at q1; exact q1.1.1.1.1.1.2.2.2.2.1
  have P : Cfg.Fk (o2 c a p) ∧ c.PayL n D (o2 c a p) := by
    have s := sub p (.head _); obtain ⟨_, w, rs⟩ := p; cases i5
    have k : c.CkQ c.cut.R (ob c a (5, w, rs)) (a.fi 5).1 (a.fi 5).2 := ⟨_, _, _, _, q5⟩
    have e : c.cut.inp (wit (a.fi 5).2 decW w) = vin c a 5 w := (k.cut tw).2.1.trans (by rw [vin, K]; rfl)
    refine ⟨fk_of f5, fill_of sp.1, _, _, k, e5, ?_⟩
    dsimp only [o2, ob]; rw [e]; exact ⟨rfl, _, sp.2, (append_subset.1 s).1⟩
  have V : Cfg.Fk (o2 c a v) ∧ c.ValO n D cl (o2 c a v) := by
    have s := sub v (.tail _ (.head _)); obtain ⟨_, w, rs⟩ := v; cases i0
    simp only [cal, cons_subset, append_subset] at s
    have g := op_of n (x := (10, w, rs)) o0 s.2.1
    exact ⟨fk_of f0, fill_of sv.1, lk_of lv, _, ⟨rfl, _, _, _, _, _, _, q0, rfl, g.1, g.2, val_of s.2.2.1, s.1⟩, rfl⟩
  refine ⟨P, V, forall_mem_cons.2 ⟨.inr ⟨P.1, .inl P.2⟩, forall_mem_singleton.2 (.inr ⟨V.1, .inr V.2⟩)⟩, forall_mem_map.2 fun x m => ?_, lks_of ll,
    ⟨forall_mem_map.2 fun _ _ => ⟨rfl, rfl, rfl⟩, forall_mem_flatMap.2 (forall_mem_map.2 fun x _ => forall_mem_cons.2 ⟨?_, forall_mem_map.2 ?_⟩)⟩, n1, ⟨⟨rfl, rfl, rfl, tw, rfl, rfl⟩, ka, Subset.refl _⟩, n2.mono rt_sub⟩
  · have s := sub x (.tail _ (.tail _ m)); have u := sl x m; have f := fill_of (c := c) u.1; have i := il x m; obtain ⟨_, w, rs⟩ := x
    simp only [mem_cons, not_mem_nil, or_false] at i
    obtain rfl | rfl | rfl | rfl := i
    · have s := append_subset.1 s; exact ⟨fk_of f1, rfl, .inl ⟨f, false, _, _, ⟨_, _, _, _, q1⟩, bot_of n rfl o1 s.1, _, u.2, rows_rt s.2⟩⟩
    · exact ⟨fk_of f2, rfl, .inr ⟨f, .inl ⟨rfl, _, gx_of n g2, up_of s⟩⟩⟩
    · have s := append_subset.1 s
      refine ⟨fk_of f3, rfl, .inl ⟨f, true, _, _, ⟨_, _, _, _, q3⟩, bot_of n rfl o3 s.1, fun y i b => ?_⟩⟩
      obtain ⟨z, j, e⟩ := any_eq_true.1 ((Bool.or_eq_true_iff.1 (all_eq_true.1 u.2 y i)).resolve_left fun e => nomatch b.symm.trans ((Bool.not_eq_true' _).mp e))
      exact ⟨_, (srv_of e fun _ k => s.2 (mem_flatMap.2 ⟨z, j, k⟩)).rt .top⟩
    · exact ⟨fk_of f4, rfl, .inr ⟨f, .inr ⟨rfl, 116, by decide, _, gx_of n g4, bd_of s⟩⟩⟩
  · simp only [o2, ob, fr]; split <;> omega
  · simp only [o2, ob, fr, FrameRows.Cfg.ks, FrameRows.Cfg.kids, length_map, kn]; split; decide; split <;> decide
#print axioms inst_ok
end CompiledCircuits.FilledTables
