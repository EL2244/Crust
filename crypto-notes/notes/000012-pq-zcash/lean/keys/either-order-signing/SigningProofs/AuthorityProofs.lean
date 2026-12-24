import SigningProofs.AuthorityObject
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.BooleanAlgebra
/-! Proofs for the authority object, and the counts of clause keys. -/
set_option linter.unusedSectionVars false
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
variable {W : Type} [DecidableEq W] {E : Env W} {G : Cls W} {D : List (Call W)} {K : List (KC E)} {x : RunEither E}
theorem side_inj (nc : NC E.o.H (z E) D) {a a' b b'} (p : (TermJoins.au, a) ∈ D) (p' : (TermJoins.au, a') ∈ D) (q : b = true → (oxT, [E.o.H TermJoins.au a]) ∈ D)
    (q' : b' = true → (oxT, [E.o.H TermJoins.au a']) ∈ D) (e : side E b (E.o.H TermJoins.au a) = side E b' (E.o.H TermJoins.au a')) :
    E.o.H TermJoins.au a = E.o.H TermJoins.au a' ∧ b = b' := by
  cases b <;> cases b'
  · exact ⟨e, rfl⟩
  · cases (nc.args p (q' rfl) e).1
  · cases (nc.args (q rfl) p' e).1
  · exact ⟨by simpa using (nc.args (q rfl) (q' rfl) e).2, rfl⟩
theorem Own.Ok.mono {q : Own W} {D'} (s : D ⊆ D') (h : q.Ok E G D) : q.Ok E G D' := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ m => s (h.2.2.2.2 m)⟩
/-- two own openings of one word -/
theorem own_inj (on : G.off = none') (num : NumInj E.o) (nc : NC E.o.H (z E) D) {q q' : Own W} (h : q.Ok E G D) (h' : q'.Ok E G D)
    (e : q.c.word E = q'.c.word E) : q.au E = q'.au E ∧ q.lo = q'.lo ∧ q.hi = q'.hi ∧ q.c.z = q'.c.z := by
  obtain ⟨a, b, c, d, s⟩ := h; obtain ⟨a', b', _, d', s'⟩ := h'
  simp only [cons_subset] at s s'
  have t := Open.sub s.2.2; have t' := Open.sub s'.2.2
  obtain ⟨e1, e2⟩ := word_inj nc t.1 t.2.1 t'.1 t'.2.1 e
  have e3 := a.symm.trans (e1.trans a')
  obtain ⟨bl, m⟩ := exists_mem_of_ne_nil _ c
  have r := al_inj on num nc t.2.2.1 t'.2.2.1 e3 d d'
  exact ⟨(side_inj nc s.1 s'.1 (fun _ => s.2.1) (fun _ => s'.2.1) (on_au nc t'.2.2.2 (t.2.2.2 bl m) (b' ▸ e2 ▸ b ▸ mem_map_of_mem m)).symm).1,
    r.1, r.2, (cons.inj (nc.args t.2.2.1 t'.2.2.1 e3).2).1⟩
def Lw.own (E : Env W) (G : Cls W) (w : Lw E) : Own W := ⟨w.cur, (auEither E G [] w.th w.sp w.pr w.xw).2, w.lo, w.hi, w.ax⟩
theorem Lw.mem_real {w : Lw E} {n} : n ∈ w.real E G [] ↔ n < G.T ∧ G.T * (w.k - w.lo) + n < w.tw E := by simp [Lw.real]
structure COk (E : Env W) (G : Cls W) (D : List (Call W)) (x : RunEither E) (j : Nat) : Prop where
  own : ((x.l j).own E G).Ok E G D
  k : (x.l j).k = j ∧ (x.l j).lo ≤ j ∧ j < (x.l j).hi
  word : x.b.As.getD j (z E) = (x.l j).cur.word E
  len : (x.l j).cur.os.length = G.C
  num : (x.l j).th < 2 ^ 16 ∧ (x.l j).sp < 2 ^ 16
  ax : (x.l j).ax = decide (G.T * (j - (x.l j).lo + 1) < (x.l j).tw E)
  row : ∀ n < G.T, let y := (x.l j).row n; y.path.length = G.d ∧ E.lift ((x.l j).vk n) = E.up y.h + E.f y.x ∧ E.P y.x = true ∧
    akC E G y.kap y.h ∈ D ∧ climbC E.o TermJoins.pn (y.pw E G) y.path ⊆ D ∧ pwC (y.ak E G) y.uw ⊆ D
  root : ∀ n ∈ (x.l j).real E G [], climb E (((x.l j).row n).pw E G) ((x.l j).row n).path = (x.l j).pr
  rise : (x.l j).tw E ≤ G.T → (((x.l j).real E G []).map fun n => AppendTrees.idx ((x.l j).row n).path).Pairwise (· < ·)
  atg : G.T < (x.l j).tw E → ∀ n ∈ (x.l j).real E G [], AppendTrees.idx ((x.l j).row n).path = G.T * (j - (x.l j).lo) + n
  prev : j ≠ (x.l j).lo → x.b.As.getD (j - 1) (z E) = (x.l j).prev.word E ∧ (x.l j).prev.al = hs E (alC E G (x.l j).prev.z (x.l j).lo (x.l j).hi) ∧
    (∃ b, hs E (owC (side E b ((x.l j).au E G [])) (x.l j).bl) ∈ (x.l j).prev.os ∧ owC (side E b ((x.l j).au E G [])) (x.l j).bl ∈ D) ∧
    (x.l j).prev.calls E G (x.l j).pau (x.l j).lo (x.l j).hi ⊆ D
  fc : x.b.fC E G j ∈ D
  vk : ∀ n < G.T, (x.r j).vk n = (x.l j).vk n ∧ (x.r j).ks.getD n (z E) = E.kd G.pid n ((x.l j).vk n)
  r0 : ∀ n < G.T, RW E G x.ch ((x.r j).ks.getD n (z E)) (x.b.f E G j) n ((x.r j).vk n) ((x.r j).r n) = true
variable (cl : x.Clean E G [] D K)
omit cl in
theorem ksub {j n} (l : j < x.c E) (ln : n < G.T) : .kd G.pid n ((x.r j).vk n) :: muK E G G.pid n ((x.l j).vk n) (x.b.f E G j) ⊆ x.kcalls E G ++ K :=
  fun _ m => mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨j, mem_range.2 l, mem_flatMap.2 ⟨n, mem_range.2 ln, m⟩⟩))
include cl
theorem cok (acc : x.Accept E G []) {j} (l : j < x.c E) : COk E G (x.calls E G [] ++ D) x j := by
  have a := acc j l
  have s : [x.itC E [] j, x.b.fC E G j] ++ (x.l j).calls E G [] ⊆ x.calls E G [] ++ D := fun _ m =>
    mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨j, mem_range.2 l, m⟩))))
  simp only [Lw.calls, append_subset, cons_subset] at s
  obtain ⟨⟨s1, s2, _⟩, ⟨⟨⟨t1, t2, t3, t4, _⟩, t7⟩, t8⟩, t9⟩ := s
  simp only [okEither, LFree, not_mem_nil, decide_false, Bool.false_or, all_append, all_cons, all_nil, Bool.and_eq_true, all_eq_true, mem_range,
    decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, and_true] at a
  obtain ⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, it, ce, h, ax, al, rg, ro, rt, ri, ag, pv, pa, kw⟩, r1, r2, r3⟩ := a
  have e := (cl.nc.args s1 t1 it).2
  simp only [v, not_mem_nil, ite_false, cons.injEq, and_true] at e
  have k := ofNat_inj (by have := cl.len.1; omega) (by omega) (cl.num.n e.2.2.1)
  have f := cl.kt j l (r1.symm.trans (e.2.1.trans kw))
  rw [← k] at ax rg ag pv
  refine ⟨⟨al, h, fun q => ?_, ⟨n2, n3⟩, cons_subset.2 ⟨t2, cons_subset.2 ⟨t3, t7⟩⟩⟩, ⟨k.symm, rg⟩, e.1.trans ce, n6, ⟨n4, n5⟩, ax,
    fun n ln => ⟨(ro n ln).1.1, (ro n ln).1.2, (ro n ln).2,
      (cons_subset.1 fun _ m => t9 (mem_flatMap.2 ⟨n, mem_range.2 ln, m⟩)).imp_right append_subset.1⟩, rt, fun q => ri.resolve_left (by omega),
    fun q => ag.resolve_left (by omega), fun q => ?_, s2, fun n ln => ?_, r3⟩
  · have := cl.C.1; rw [h, Open.on, show (x.l j).cur.blinds = [] from q] at n6; simp at n6; omega
  · obtain ⟨⟨p1, p2⟩, p3⟩ := pv.resolve_left q
    rw [if_neg (by omega)] at e
    exact ⟨e.2.2.2.trans p1, p2, pa.elim (fun u => ⟨_, u ▸ mem_of_mem_head? p3, u ▸ t4⟩) fun u => ⟨_, u ▸ mem_of_mem_head? p3, u ▸ t4⟩, t8⟩
  · have g : (x.r j).ks.getD n (z E) = E.kd G.pid n ((x.l j).vk n) := by simp [f, Lw.kds, ln]
    exact ⟨kd_inj cl.nk (ksub l ln (.head _)) (ksub l ln (.tail _ (.head _))) ((r2 n ln).symm.trans g), g⟩
variable (acc : x.Accept E G [])
/-- a call at a mu that names cell j of b, whose word has the opening q, logged q's account and range -/
theorem call_log {y : RowPress E} (my : y ∈ x.hist) (c : y.called E G []) {b : Head W} {j n kd} {q : Own W} (lj : j < 2 ^ 64)
    (e : y.mu E G = muW E G kd G.pid n (b.f E G j)) (k : muC E G kd G.pid n (b.f E G j) ∈ x.kcalls E G ++ K)
    (f : b.fC E G j ∈ x.calls E G [] ++ D) (w : b.As.getD j (z E) = q.c.word E) (h : q.Ok E G (x.calls E G [] ++ D)) :
    y.logged E G [] ∧ y.y.log E = (q.au E, b.m, q.lo, q.hi) ∧ kd = E.kd G.pid n (y.vk E) ∧ .kd G.pid n (y.vk E) ∈ x.kcalls E G ++ K ∧
      y.y.n = n ∧ y.j = j ∧ y.y.hd.m = b.m := by
  have k1 : _ ⊆ x.kcalls E G ++ K := fun _ m => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, m⟩))
  have s : y.calls E G ⊆ x.calls E G [] ++ D := fun _ m =>
    mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, m⟩))))
  simp only [RowPress.calls, cons_subset, append_subset] at k1 s
  simp only [RowPress.called, Bool.and_eq_true, beq_iff_eq] at c
  have lg := c.1
  simp only [RowPress.logged, okEither, not_mem_nil, decide_false, Bool.false_or, all_cons, all_nil, Bool.and_eq_true, all_eq_true, decide_eq_true_eq,
    beq_iff_eq, and_true, Option.any_eq_true] at lg
  obtain ⟨⟨⟨⟨n1, n2⟩, _⟩, n3⟩, ce, au, le, p, ep, ho⟩ := lg
  obtain ⟨e1, e2, e3, e4⟩ := mu_inj cl.on.1 cl.nk k1.2.1 k e
  obtain ⟨_, f2, f3, f4⟩ := ds_inj cl.on.1 cl.num cl.nc s.1.1 f e4 (by omega) lj
  obtain ⟨c1, c2⟩ := ce (p, _) (mem_zipIdx_iff_getElem?.2 ep)
  rw [getD_eq_getElem?_getD, show y.j = y.y.lo + (y.j - y.y.lo) by omega, c1, w] at f2
  have t : p.calls E G (side E y.ax y.y.au) y.y.lo y.y.hi ⊆ x.calls E G [] ++ D := fun _ m => s.2 (mem_flatMap.2 ⟨p, mem_of_getElem? ep, m⟩)
  have u := Open.sub t; have u' := Open.sub (cons_subset.1 (cons_subset.1 h.2.2.2.2).2).2
  obtain ⟨r1, r2, r3, _⟩ := own_inj cl.on.1 cl.num cl.nc (q := ⟨p, y.aw, y.y.lo, y.y.hi, y.ax⟩) ⟨c2, by rw [Own.au, ← au]; exact ho, fun z => h.2.2.1 (by
      have := (word_inj cl.nc u.1 u.2.1 u'.1 u'.2.1 f2).2
      rw [ho, h.2.1, Open.on, show p.blinds = [] from z] at this; simpa [Open.on] using this), by simp only; omega,
    by rw [Own.au, ← au]; exact cons_subset.2 ⟨s.1.2.1, cons_subset.2 ⟨s.1.2.2.1, t⟩⟩⟩ h f2
  exact ⟨c.1, by rw [Pz.log, ← n3, au, f3 cl.on.2, ← r1, ← r2, ← r3]; rfl, by rw [← e1, ← e2, ← e3, c.2], e2 ▸ e3 ▸ k1.1, e3, f4, f3 cl.on.2⟩
include acc
/-- cells lo..j share (au, lo, hi) -/
theorem range_shared {j} (l : j < x.c E) : ∀ i, (x.l j).lo ≤ i → i ≤ j →
    (x.l i).lo = (x.l j).lo ∧ (x.l i).hi = (x.l j).hi ∧ (x.l i).au E G [] = (x.l j).au E G [] := by
  induction j with
  | zero => intro i _ b; cases Nat.le_zero.1 b; exact ⟨rfl, rfl, rfl⟩
  | succ j ih =>
    intro i a b
    rcases Nat.of_le_succ b with b | rfl
    swap; · exact ⟨rfl, rfl, rfl⟩
    have h := cok cl acc l; have h' := cok cl acc (show j < x.c E by omega)
    obtain ⟨p1, p2, ⟨s, p3, p4⟩, p5⟩ := h.prev (by omega)
    obtain ⟨a1, a2, _, a3, a4⟩ := h'.own; have a5 := h.own.2.2.2
    simp only [cons_subset] at a4 a5
    have t := Open.sub p5; have t' := Open.sub a4.2.2
    obtain ⟨q1, q2⟩ := word_inj cl.nc t.1 t.2.1 t'.1 t'.2.1 (p1.symm.trans h'.word)
    obtain ⟨r1, r2⟩ := al_inj cl.on.1 cl.num cl.nc t.2.2.1 t'.2.2.1 (p2.symm.trans (q1.trans a1)) a5.1 a3
    have r3 := (side_inj cl.nc a4.1 a5.2.1 (fun _ => a4.2.1) (fun _ => a5.2.2.1) (on_au cl.nc t'.2.2.2 p4 (a2 ▸ q2 ▸ p3))).1
    obtain ⟨i1, i2, i3⟩ := ih (by omega) i (le_of_eq_of_le r1.symm a) b
    exact ⟨i1.trans r1.symm, i2.trans r2.symm, i3.trans r3⟩
theorem metEither {j a} (l : j < x.c E) (ma : a ∈ x.accts) (e : a.au E G [] = (x.l j).au E G [])
    (key : ∀ i, (x.l j).lo ≤ i → i ≤ j → ∀ n < G.T, ∀ k ∈ x.shut, ((x.l i).row n).ak E G = ak E G k →
      ∃ y ∈ x.hist, y.y.i = k ∧ y.called E G [] ∧ y.mu E G = x.mu E G i n) :
    if (x.l j).ax then ∀ p < G.T, x.good E G [] a x.b.m (x.l j).lo (x.l j).hi p else x.Met E G [] a x.b.m (x.l j).lo (x.l j).hi := by
  have s : a.calls E G [] ⊆ x.calls E G [] ++ D := fun _ m =>
    mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨a, ma, m⟩)))
  simp only [Acc.calls, cons_subset, append_subset] at s
  have gd : ∀ i, (x.l j).lo ≤ i → i ≤ j → (x.l i).tw E = twOf a.th a.sp ∧ ∀ n ∈ (x.l i).real E G [], AppendTrees.idx ((x.l i).row n).path < 2 ^ G.d ∧
      x.good E G [] a x.b.m (x.l j).lo (x.l j).hi (AppendTrees.idx ((x.l i).row n).path) := fun i a1 a2 => by
    have h := cok cl acc (show i < x.c E by omega)
    obtain ⟨i1, i2, i3⟩ := range_shared cl acc l i a1 a2
    have op := (cl.nc.args s.1 (h.own.2.2.2.2 (.head _)) (e.trans i3.symm)).2
    simp only [Lw.own, auEither, not_mem_nil, ite_false, cons.injEq] at op
    have := h.num; have nu := cl.num.pk op.1
    refine ⟨by rw [Lw.tw, ofNat_inj (cl.len.2 a ma).1 (by omega) nu.1, ofNat_inj (cl.len.2 a ma).2 (by omega) nu.2.2.2], fun n m => ?_⟩
    have ln := (Lw.mem_real.1 m).1
    obtain ⟨d, _, _, c1, c2, c3⟩ := h.row n ln
    rw [RunEither.good, ← cl.nc.climb c2 s.2.1 d ((h.root n m).trans op.2.1.symm), Bool.or_eq_true]
    refine ⟨d ▸ AppendTrees.idx_lt _, (em _).imp_right fun nb => ?_⟩
    simp only [RunEither.bad, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, all_eq_true, not_and, not_forall, not_or, ne_eq, not_not] at nb
    obtain ⟨q, mq, pe, nb⟩ := nb (cl.nc.nz _ (c3 (.head _)))
    have ae := pw_inj cl.nc c3 (fun _ m => s.2.2 (mem_flatMap.2 ⟨q, mq, m⟩)) pe.symm
    obtain ⟨k, mk, ke⟩ := nb (ae ▸ cl.nc.nz _ c1)
    obtain ⟨y, my, rfl, ca, mu⟩ := key i a1 a2 n ln k mk (ae.trans ke.symm)
    rw [RunEither.mu, (h.vk n ln).2] at mu
    obtain ⟨lg, g, _⟩ := call_log cl my ca (by have := cl.len.1; omega) mu (ksub (by omega) ln (.tail _ (.tail _ (.head _)))) h.fc h.word h.own
    simp only [RunEither.pressed, any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨q, mq, pe, y, my, ⟨⟨mk, ke⟩, lg⟩, by rw [g, e, ← i1, ← i2, ← i3]; rfl⟩
  have h := cok cl acc l
  have tj := (gd j h.k.2.1 le_rfl).1
  have T0 := cl.C.2
  have big : G.T < twOf a.th a.sp → ∀ g < twOf a.th a.sp, g < G.T * (j - (x.l j).lo + 1) → g < 2 ^ G.d ∧
      x.good E G [] a x.b.m (x.l j).lo (x.l j).hi g := fun b g l1 l2 => by
    have := Nat.div_lt_of_lt_mul l2; have := h.k
    have h' := cok cl acc (show (x.l j).lo + g / G.T < x.c E by omega)
    obtain ⟨t, r⟩ := gd ((x.l j).lo + g / G.T) (Nat.le_add_right ..) (by omega)
    have i1 := (range_shared cl acc l ((x.l j).lo + g / G.T) (Nat.le_add_right ..) (by omega)).1
    have m : g % G.T ∈ (x.l ((x.l j).lo + g / G.T)).real E G [] := Lw.mem_real.2 ⟨Nat.mod_lt _ T0, by
      rwa [h'.k.1, i1, Nat.add_sub_cancel_left, Nat.div_add_mod, t]⟩
    have := r _ m
    rwa [h'.atg (t ▸ b) _ m, i1, Nat.add_sub_cancel_left, Nat.div_add_mod] at this
  have le : G.T ≤ G.T * (j - (x.l j).lo + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have ax := h.ax; rw [tj] at ax
  split
  · next q => rw [q, eq_comm, decide_eq_true_eq] at ax; exact fun p lp => (big (by omega) p (by omega) (by omega)).2
  next q =>
  have ax : twOf a.th a.sp ≤ G.T * (j - (x.l j).lo + 1) := by simpa [q] using ax
  rcases Nat.lt_or_ge G.T (twOf a.th a.sp) with b | b
  · rw [RunEither.Met, ← length_range (n := twOf _ _)]
    exact (subperm_of_subset nodup_range fun g m => by
      have := big b g (mem_range.1 m) (by have := mem_range.1 m; omega); exact mem_filter.2 ⟨mem_range.2 this.1, this.2⟩).length_le
  · have h' := cok cl acc (show (x.l j).lo < x.c E by have := h.k; omega)
    obtain ⟨t, r⟩ := gd _ le_rfl h.k.2.1
    have i1 := (range_shared cl acc l _ le_rfl h.k.2.1).1
    refine Nat.le_trans ?_ (subperm_of_subset ((h'.rise (t ▸ b)).imp Nat.ne_of_lt) fun p m =>
      let ⟨n, mn, e⟩ := mem_map.1 m; e ▸ mem_filter.2 ⟨mem_range.2 (r n mn).1, (r n mn).2⟩).length_le
    rw [length_map, ← length_range (n := twOf _ _)]
    exact (subperm_of_subset nodup_range fun g m => Lw.mem_real.2 (by
      have := mem_range.1 m; rw [h'.k.1, i1, Nat.sub_self, t]; omega)).length_le
theorem opens {i n k} (l : i < x.c E) (ln : n < G.T) (mk : k ∈ x.shut) (e : ((x.l i).row n).ak E G = ak E G k) :
    ((x.l i).row n).kap = kap E G (E.kap0 k) (E.t k) ∧ ((x.l i).row n).h = E.top (E.t k) :=
  ak_inj cl.on.1 cl.enc cl.nc ((cok cl acc l).row n ln).2.2.2.1 (mem_append_left _ (mem_append_right _ (mem_map_of_mem mk))) e
theorem holdsEither {j p a bl} (s : tgt E G [] p a bl ⊆ D) (h : x.Holds E G [] j p a bl) : a.au E G [] = (x.l j).au E G [] ∧ (x.l j).ax = false := by
  have s : tgt E G [] p a bl ⊆ x.calls E G [] ++ D := fun _ m => mem_append_right _ (s m)
  have c := cok cl acc h.lt
  obtain ⟨_, a2, _, _, a4⟩ := c.own
  simp only [tgt, cons_subset] at s a4
  have t := Open.sub a4.2.2
  have := side_inj cl.nc (b := false) (mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨a, h.acct, .head _⟩)))) a4.1
    nofun (fun _ => a4.2.1) (on_au cl.nc t.2.2.2 s.2.2.1 (a2 ▸ (word_inj cl.nc s.1 s.2.1 t.1 t.2.1 (h.word.symm.trans c.word)).2 ▸ h.mem)).symm
  exact ⟨this.1, this.2.symm⟩
theorem calledEither (nf : ¬ x.Forged E G []) {i n k} (l : i < x.c E) (ln : n < G.T) (mk : k ∈ x.shut)
    (e : ((x.l i).row n).ak E G = ak E G k) : ∃ y ∈ x.hist, y.y.i = k ∧ y.called E G [] ∧ y.mu E G = x.mu E G i n := by
  have h := cok cl acc l
  have r := h.r0 n ln
  simp only [RW, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at r
  obtain ⟨⟨c, ec, q⟩, v⟩ := r
  obtain ⟨_, rg, p, _⟩ := h.row n ln
  exact Classical.byContradiction fun no => nf ⟨i, l, n, ln, k, mk, fun y my a b d => no ⟨y, my, a, b, d⟩, c, ec,
    E.extract q ((h.vk n ln).1 ▸ (opens cl acc l ln mk e).2 ▸ rg), fun u s hs => E.g3 _ _ _ _ _ u v p hs⟩
omit cl acc
theorem refineOwn : RefineEither := fun _ _ E G x D K cl acc => (em _).imp_right fun nf j l =>
  let h := cok cl acc l
  ⟨h.word, h.own.2.1, h.own.1, h.k.2.1, h.k.2.2, fun _ ma e => metEither cl acc l ma e fun _ _ _ _ ln _ => calledEither cl acc nf (by omega) ln⟩
theorem authEither : AuthEither [] := fun W _ E G x j p a bl _ cl acc h => (refineOwn W E G x _ _ cl acc).imp_right fun r => by
  obtain ⟨_, _, _, b, c, m⟩ := r j h.lt
  obtain ⟨e, ax⟩ := holdsEither cl acc (fun _ m => m) h
  exact ⟨_, _, b, c, by simpa [ax] using m a h.acct e⟩
theorem idsEither : IdsEither [] := fun _ _ E G x cl acc => (em _).imp_right fun nf j l n ln i mi e => by
  have h := cok cl acc l
  obtain ⟨y, my, a, b, mu⟩ := calledEither cl acc nf l ln mi e
  rw [RunEither.mu, (h.vk n ln).2] at mu
  obtain ⟨_, _, k, k', r⟩ := call_log cl my b (by have := cl.len.1; omega) mu (ksub l ln (.tail _ (.tail _ (.head _)))) h.fc h.word h.own
  exact ⟨y, my, a, b, (kd_inj cl.nk k' (ksub l ln (.tail _ (.head _))) k.symm).trans (h.vk n ln).1.symm, r⟩

/-! Quorums -/
/-- an empty place or a pad is never counted -/
theorem pad_not_good (cl : x.Clean E G [] D K) {a m lo hi p} (ma : a ∈ x.accts)
    (h : a.ks.getD p (z E) = z E ∨ ∃ q ∈ a.ops, q.1 = z E ∧ pwOf E q.1 q.2 = a.ks.getD p (z E)) : ¬ x.good E G [] a m lo hi p := by
  have s : ∀ q ∈ a.ops, pwC q.1 q.2 ⊆ x.calls E G [] ++ D := fun q mq _ m => mem_append_left _ (mem_append_left _
    (mem_append_right _ (mem_flatMap.2 ⟨a, ma, .tail _ (mem_append_right _ (mem_flatMap.2 ⟨q, mq, m⟩))⟩)))
  simp only [RunEither.good, RunEither.bad, RunEither.pressed, Bool.or_eq_true, Bool.and_eq_true, any_eq_true, all_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  rintro (⟨n, b⟩ | ⟨q, mq, pe, y, _, ⟨⟨mi, ke⟩, _⟩, _⟩)
  · obtain ⟨q, mq, z, e⟩ := h.resolve_left n; exact (b q mq).elim (· e) (·.1 z)
  · rcases h with h | ⟨q', mq', z, e⟩
    · exact cl.nc.ne (s q mq (.head _)) (pe.trans h)
    · exact cl.nc.nz _ (mem_append_left _ (mem_append_right _ (mem_map_of_mem mi)))
        (ke.trans ((pw_inj cl.nc (s q mq) (s q' mq') (pe.trans e.symm)).trans z))
/-- tw = u and only places below u count: Met says that every clause is bad or logged -/
theorem met_all {a : Acc W} {m lo hi} (h : x.Met E G [] a m lo hi) (pad : ∀ p, twOf a.th a.sp ≤ p → ¬ x.good E G [] a m lo hi p) :
    ∀ p < twOf a.th a.sp, x.good E G [] a m lo hi p := fun p l =>
  (mem_filter.1 (((subperm_of_subset (nodup_range.filter _) fun q mq => mem_range.2 (Nat.lt_of_not_le fun c => pad q c (mem_filter.1 mq).2)).perm_of_length_le
    (by rwa [length_range])).symm.subset (mem_range.2 l))).2
open Finset in
/-- a set meets all clauses of n - t + 1 members iff it has at least t members -/
theorem clause_iff {n t} (S : Finset (Fin n)) (h : 1 ≤ t ∧ t ≤ n) : (∀ I : Finset (Fin n), I.card = n - t + 1 → ¬ Disjoint I S) ↔ t ≤ S.card := by
  refine ⟨fun a => Nat.le_of_not_lt fun l => ?_, fun a I c d => ?_⟩
  · obtain ⟨I, s, c⟩ := exists_subset_card_eq (s := Sᶜ) (n := n - t + 1) (by rw [card_compl, Fintype.card_fin]; omega)
    exact a I c (subset_compl_iff_disjoint_right.1 s)
  · have := card_le_univ (I ∪ S); rw [card_union_of_disjoint d, Fintype.card_fin] at this; omega
/-- clause_iff from Met: S = corrupt or pressing members, I p = the holders of place p -/
theorem clause_met {n t} {a : Acc W} {m lo hi} (I : Nat → Finset (Fin n)) (S : Finset (Fin n)) (ht : 1 ≤ t ∧ t ≤ n) (h : x.Met E G [] a m lo hi)
    (pad : ∀ p, twOf a.th a.sp ≤ p → ¬ x.good E G [] a m lo hi p) (all : ∀ J : Finset (Fin n), J.card = n - t + 1 → ∃ p < twOf a.th a.sp, I p = J)
    (slot : ∀ p < twOf a.th a.sp, x.good E G [] a m lo hi p → ¬ Disjoint (I p) S) : t ≤ S.card :=
  (clause_iff S ht).1 fun J c => let ⟨p, l, e⟩ := all J c; e ▸ slot p l (met_all h pad p l)
open Finset in
/-- v >= C(n, t - 1) -/
theorem clause_count {n t v} (ht : 1 ≤ t) (I : Fin v → Finset (Fin n)) (fin : ∀ S : Finset (Fin n), S.card = t → ∀ k, ¬ Disjoint S (I k))
    (miss : ∀ S : Finset (Fin n), S.card = t - 1 → ∃ k, Disjoint S (I k)) : n.choose (t - 1) ≤ v := by
  classical
  choose k hk using miss
  have e : ∀ S c, S = (I (k S c))ᶜ := fun S c => eq_of_subset_of_card_le (subset_compl_iff_disjoint_right.2 (hk S c)) (Nat.le_of_not_lt fun l => by
    obtain ⟨U, s, d⟩ := exists_subset_card_eq (s := (I (k S c))ᶜ) (n := t) (by omega)
    exact fin U d _ (subset_compl_iff_disjoint_right.1 s))
  have := card_le_card (show powersetCard (t - 1) univ ⊆ univ.image fun j => (I j)ᶜ from fun S m =>
    mem_image.2 ⟨_, mem_univ _, (e S (mem_powersetCard.1 m).2).symm⟩)
  simpa using this.trans card_image_le
end EitherOrderSigning.FreeLink
#print axioms EitherOrderSigning.FreeLink.refineOwn
#print axioms EitherOrderSigning.FreeLink.authEither
#print axioms EitherOrderSigning.FreeLink.idsEither
#print axioms EitherOrderSigning.FreeLink.pad_not_good
#print axioms EitherOrderSigning.FreeLink.clause_met
#print axioms EitherOrderSigning.FreeLink.clause_count
