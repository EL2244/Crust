import AuthorizationDebts.GadgetRules
/-! The truth lemma, with the closure Sr. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits LedgerRules.Safe List
open LedgerRules.RecursiveRows.RecursiveSoundness (Imp imp_map k1 core coreC raL)
local macro "exacts" "[" a:term "," b:term "]" : tactic => `(tactic| ((· exact $a); (· exact $b)))
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {d : Nat} {alg : U} {X : Box W} {us : List (Step W)} {D : Cs W} {Sg Sr K : W → Prop} {a t u v x e : W} (c : RecursiveRows.Cx o P Hs box us D)
local notation "E" => El o P d alg X us D Sg Sr K
local notation "E0" => El o P d alg X us D Sg Sr no
local notation "EK" => El o P d alg X us D Sg Sr
local notation "OK" => OkT o d alg X D Sg Sr
theorem Rch.no (h : Rch o D Sg no K a t) : False := by induction h <;> assumption
theorem OkT.lo {m au n l} (h : OkT o d alg X D Sg no K m au n l) : OK K m au n l := by
  induction h with | start a b c => exact .start a b c | rch _ h => exact h.no.elim | la _ i => exact .la i | step _ a b c e f g h j i => exact .step i a b c e f g h j
theorem El.lo (h : El o P d alg X us D Sg no K a t) : E a t := by
  induction h with
  | z => exact .z | v a b c => exact .v a b c | s m q => exact .s m q.lo | ok m q => exact .ok m q.lo | dr m q => exact .dr m q | sn g _ _ m p r => exact .sn g p r m
  | bw n _ i => exact .bw n i | wk n s _ i => exact .wk n s i | wr _ h => exact h.elim fun _ h => h.2.no.elim | rc h => exact h.elim fun _ h => h.2.no.elim
theorem run_inv {σ β : Type} {f : σ → β → σ × Bool × Cs W} {I : σ → Prop} {p : β → Prop} (h : ∀ s y, p y → I s → (f s y).2.1 → (f s y).2.2 ⊆ D → I (f s y).1) : ∀ l s, (∀ y ∈ l, p y) → I s → (run f l s).2.1 → (run f l s).2.2 ⊆ D → I (run f l s).1
  | [], _, _, i, _, _ => i
  | y :: l, s, g, i, k, q => have k := Bool.and_eq_true_iff.1 k; have q := append_subset.1 q; run_inv h l _ (fun y m => g y (.tail _ m)) (h s y (g y (.head _)) i k.1 q.1) k.2 q.2
theorem rows_ok {s kr g au hv} {t : U} {y} (pc : polC o d alg t kr hv ∈ D) : ∀ rs n l, rows o s d kr g rs n l = some y → rowC o (rs.map (·.2.1)) ⊆ D →
    (∀ z ∈ rs, z.1 → au = hc o (polC o d alg t kr hv) ∧ (s (z.2.1.key (val o)) g → Cnt o X D Sg K g z.2.1)) → OK K g au n l → OK K g au y.1 y.2
  | [], _, _, e, _, _, h => by cases e; exact h
  | (a, r, m) :: rs, n, l, e, c, k, h => by
    replace c : rowC o [r] ⊆ D ∧ rowC o (rs.map (·.2.1)) ⊆ D := by simpa only [Safe.rowC, map_cons, flatMap_cons, flatMap_nil, append_nil, append_subset] using c
    simp only [rows, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at e
    refine rows_ok pc rs _ _ e.2 c.2 (fun z m => k z (.tail _ m)) ?_
    cases a; exact h
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, -⟩ := e
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e3
    obtain ⟨⟨⟨u, rfl⟩, p⟩, q⟩ := e3; have k := k _ (.head _) rfl
    exact .step h pc k.1 e1 u c.1 (k.2 e2) p q
/-- the debts of a word that is wrapped if b -/
def un (o : Ops W) (D : Cs W) (b : Bool) (e : W) : W → Prop := fun w => b = true ∧ Dr o D w e
theorem rebw_el {b} (m : (1052, [x, e]) ∈ D) (h : EK (un o D b e) a x) : E0 a (rebw o b x e) := by
  cases b; exacts [h.mono fun _ z => (nomatch z.1), El.bw m (h.mono fun _ z => .inl (.inr z.2))]
theorem Ext.el (h : Ext o P d alg X us D Sg Sr K a u v) : (E a u → E a v) ∧ ((1055, [u, v]) ∈ D → E a (wk o u v)) := by
  obtain ⟨l, rfl, s, q⟩ | h := h
  exacts [⟨fun h => chain_el _ _ s h q, fun m => .wk m s q⟩, ⟨fun _ => .rc h, fun m => .wr m h⟩]
theorem lf_inj : ∀ {p q : List (W × W)}, lfC p = lfC q → p = q
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => by simp [lfC] at h
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [lfC, flatMap_cons, cons_append, nil_append, Prod.mk.injEq, cons.injEq, true_and] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, lf_inj (congrArg (Prod.mk 1054) h.2.2)⟩
include c
theorem ck_on {n b} : ck P n b = b := by rw [ck, c.on]; rfl
theorem sw_on {α : Type} {n} {x y : α} : sw P n x y = x := by rw [sw, c.on]; rfl
theorem ob_el {q : Ob W} (m : (1052, [q.x, q.d]) ∈ D) (k : q.ok o P u) (h : E0 a u) : EK (un o D q.b q.d) a (q.val u) := by
  rw [Ob.ok, ck_on c] at k; unfold Ob.val; split
  · next z => rw [z] at k; cases eq_of_beq (a := u) k; exact (h.unbw c m).mono fun _ y => .inl ⟨z, y.elim nofun id⟩
  · exact h.any
theorem kd_el {q : Kd W} {k} (s : q.calls o ⊆ D) (h : q.ok o P k) (t : Tru o P d alg X us D Sg Sr k) : E0 q.x q.u ∧ E0 q.x q.s0.v ∧ E0 q.x q.s1.v := by
  simp only [Kd.ok, Kd.calls, ck_on c, Bool.and_eq_true, cons_append, cons_subset, append_subset] at s h
  have : E0 q.x q.u := by
    obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
    cases z : q.has <;> simp only [z, Bool.false_or, Bool.not_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
    exacts [h2.1 ▸ .z, Tru.read c s.1 (h1 ▸ t :)]
  exact ⟨this, slot_el c h.1.2 s.2.1 this, slot_el c h.2 s.2.2 this⟩
theorem owe_ok {g} : ∀ l s, (run (owe o P g) l s).2.2 ⊆ D → let f := (run (owe o P g) l s).1
    (∀ w, un o D s.1 s.2 w → un o D f.1 f.2 w) ∧ ∀ y ∈ l, [y.sndC P, y.tu P g, y.tv o P g, y.dr o P g] ⊆ D ∧ (y.on → un o D f.1 f.2 (hc o (y.dr o P g)))
  | [], _, _ => ⟨fun _ => id, nofun⟩
  | y :: l, s, q => by
    have q := append_subset.1 q; have i := owe_ok l _ q.2; have q := cons_subset.1 q.1
    have z : Dr o D (hc o (y.dr o P g)) (hc o (y.dr o P g)) := .here (q.2 (.tail _ (.tail _ (.tail _ (.head _))))) rfl
    have q1 := q.1; rw [sw_on c] at q1
    refine ⟨fun w h => i.1 w ?_, forall_mem_cons.2 ⟨⟨q.2, fun h => i.1 _ ?_⟩, i.2⟩⟩ <;> simp only [owe, sw_on c, un]
    · rw [h.1]; refine ⟨rfl, ?_⟩; split; exacts [.l q1 h.2, h.2]
    · rw [h]; refine ⟨Bool.or_true _, ?_⟩; cases s.1; exacts [z, .r q1 z]
section
variable {Rr : W → Prop} (ro : ∀ {p q}, (tls, [p, q]) ∈ D → Rr (ls o p q) → Rr p ∧ Rr q)
include ro
theorem see_ok {y : Ms W} (m : (tls, [y.r0, y.r1]) ∈ D) (k : y.see o P u) (h : Rr u) : Rr (if y.b5 then y.r0 else u) ∧ (y.b4 → Rr y.r1) ∧ (y.b1 → Rr y.r1) := by
  simp only [Ms.see, ck_on c, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at k
  have A : y.b4 = true → _ := fun e => ro m (k.1.1.resolve_left (by simp [e]) ▸ h)
  exact ⟨by split; exacts [(A (k.1.2.resolve_left (by simp [*]))).1, h], fun e => (A e).2, fun e => (A (k.2.resolve_left (by simp [e]))).2⟩
/-- the machine is a run of Pend on the pending words cur, hold -/
theorem mach_ok (s y) (i : Pend o D Rr e [s.1, s.2.1] ∧ Rr s.2.2) (k : (mach o P s y).2.1) (q : (mach o P s y).2.2 ⊆ D) : let f := (mach o P s y).1; Pend o D Rr e [f.1, f.2.1] ∧ Rr f.2.2 := by
  simp only [mach, ck_on c, sw_on c, Bool.and_eq_true, cons_subset] at k q ⊢
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k; have z := see_ok c ro q.2.1 k2 i.2; refine ⟨?_, z.1⟩; have z := z.2.2; have i := i.1; have q3 := q.2.2.1
  cases h0 : y.b0 <;> cases h1 : y.b1 <;> simp only [h0, h1, Bool.not_true, Bool.false_or, beq_iff_eq, ite_true, Bool.false_eq_true, ite_false, forall_const] at k1 k3 z q3 ⊢
  · exact i.sub (by cases y.b2 <;> simp)
  · exact (i.drop (.inr (k3 ▸ z))).sub (by cases y.b2 <;> simp)
  all_goals have i := (k1 ▸ i).split q.1
  · split
    · next h => exact (Pend.drop (.inl (by simpa [h] using k4 : s.2.1 = _)) (i.sub (by simp)))
    · exact (Pend.join (l := [y.a0]) q3 (i.sub (by simp))).sub (by simp)
  · exact Pend.drop (.inr (k3 ▸ z : Rr y.a1)) (i.sub (by simp))
variable {j : Prop} (re : j → ∀ {p}, Rr p → El o P d alg X us D Sg Sr no a p) (rp : ∀ w p, Rr p → Dr o D w p → Sg w)
include re rp
theorem pace_ok (s) (y : Ms W) (x : y.b3 → j) (i : E0 a s.1 ∧ Ext o P d alg X us D Sg Sr no a s.2.1 t ∧ Rr s.2.2) (k : (pace o P s y).2.1) (q : (pace o P s y).2.2 ⊆ D) :
    let f := (pace o P s y).1; E0 a f.1 ∧ Ext o P d alg X us D Sg Sr no a f.2.1 t ∧ Rr f.2.2 := by
  simp only [pace, ck_on c, Bool.and_eq_true, cons_subset, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at k q ⊢
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k; have z := see_ok c ro q.2.1 k2 i.2.2
  have A : y.b0 = true → _ := fun e => El.open c true q.1 (k1.resolve_left (by simp [e]) ▸ i.1 : E0 a (ls o y.a0 y.a1))
  refine ⟨by split; exacts [(A ‹_›).1, i.1], ?_, z.1⟩
  split; swap; exact i.2.1
  next h =>
  refine i.2.1.imp_left fun ⟨l, p, r, g⟩ => ?_
  rw [k6.resolve_left (by simp [h])] at p r
  refine ⟨(_, true) :: l, p, cons_subset.2 ⟨q.2.2.2.1, r⟩, forall_mem_cons.2 ⟨?_, g⟩⟩
  show E0 a (ite ..); split
  · exact re (x ‹_›) (z.2.1 (k4.resolve_left (by simp [*])))
  have A := (A (by simpa [*] using k5)).2
  split; swap; exact A
  exact (ruleP (u := a) c rp q.2.2.1 (k3.resolve_left (by simp [*]) ▸ A) (.drop (.inr (z.2.2 ‹_›)) .start)).2 rfl
theorem pay_el {w : Pw W} {r k0} (ha : a = w.k.x) (q : w.calls o P r ⊆ D) (k : w.ok o P r k0) (h : Tru o P d alg X us D Sg Sr k0) (hr : Rr r) (x : (w.jn → j) ∧ (w.e4 → j) ∧ ∀ y ∈ w.q, y.b3 → j) : E0 a (w.t o P r) := by
  simp only [Pw.ok, Pw.calls, ck_on c, Bool.and_eq_true, cons_append, cons_subset, append_subset, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at k q
  obtain ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩ := k; obtain ⟨-, q1, q2, q3, q4, q5, q6, qa, ⟨q7, q8⟩, q9⟩ := q
  obtain ⟨-, h0, h1⟩ := ha ▸ kd_el c q7 k1 h
  have M := run_inv (fun s y _ => mach_ok (e := w.b.d) c ro s y) w.m (w.b.d, zero o, r) (fun _ _ => trivial) ⟨Pend.start.sub (by simp), hr⟩ k3 q8
  have p : Pend o D Rr w.b.d [w.dd o P r] := by
    unfold Pw.dd; split
    exacts [.drop (.inl (k4.resolve_left (by simp [*]))) (M.1.sub (by simp [Pw.M])), .join q2 (M.1.sub (by simp [Pw.M]))]
  have N := run_inv (pace_ok (t := w.out) c ro re rp) w.q (rebw o (w.b.b && !w.e1) (w.b.val w.k.s0.v) (w.dd o P r), if w.e2 then w.c else w.out, (w.M o P r).1.2.2) x.2.2 ⟨rebw_el q3 ((ob_el c q1 k2 h0).mono fun y z => ((p.dr c (rp y) z.2).symm.imp_left fun g => by
      have g : Dr o D y (w.dd o P r) := by simpa using g
      exact ⟨by rw [z.1, k5.resolve_right fun e => (e ▸ g : Dr o D y (zero o)).nil c]; rfl, g⟩)),
    by show Ext _ _ _ _ _ _ _ _ _ _ _ (ite ..) _; split; exacts [El.unwk c q4 (k6.resolve_left (by simp [*]) ▸ h1), .inl ⟨[], rfl, nil_subset _, nofun⟩], M.2⟩ k7 q9
  have : E0 a (w.uv o P r).1 ∧ E0 a (w.uv o P r).2 := by
    unfold Pw.uv; split
    exacts [⟨by show E0 a (ite ..); split; exacts [.sn false N.1 (re (x.1 ‹_›) N.2.2) qa, N.1], N.2.1.el.2 q5⟩, ⟨N.2.1.el.1 (by show E0 a (w.N o P r).1.2.1; rw [k8.resolve_left ‹_›]; split; exacts [re (x.2.1 ‹_›) N.2.2, E_ite N.1 .z]), h1⟩]
  exact E_ite (.sn false this.1 this.2 q6) this.1
end
variable (nj : ChainCircuits.NumInj o)
include nj
theorem core_ok {s w y} (q : coreC o d alg w ⊆ D) (e : core o s d alg w = some y) (k : ∀ z ∈ w.rs, z.1 → s (z.2.1.key (val o)) w.msg → Cnt o X D Sg K w.msg z.2.1) (h : w.on → E a w.x) : OK K w.msg w.au y.1 y.2 := by
  simp only [RecursiveSoundness.core, coreC, cons_subset, Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at q e
  obtain ⟨⟨⟨e2, e3⟩, e4⟩, e⟩ := e
  refine rows_ok q.2.1 _ _ _ e q.2.2 (fun z m i => ⟨e4.resolve_left fun f => by simpa [i] using any_eq_false.1 f.2 z m, k z m i⟩) ?_
  cases z : w.on <;> simp only [z, Bool.false_eq_true, false_and, false_or, Bool.true_eq_false] at e2 e3 e4
  exacts [.start q.2.1 e4 e3, El.unok c nj q.1 (e2 ▸ h z)]
theorem lj_el {w : Lj W} {k0 k1 y} (q : w.calls o P d alg y ⊆ D) (k : w.ok o P d alg k0 k1 y) (h : Tru o P d alg X us D Sg Sr k0) {f} (e : k1 = hc o (lfC f)) (m : lfC f ∈ D) (g : ∀ x ∈ f, X.lrel x.1 x.2) :
    E0 w.k.x (w.t o P y) := by
  simp only [Lj.ok, Lj.calls, ck_on c, Bool.and_eq_true, cons_append, cons_subset, append_subset, beq_iff_eq] at k q
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k; obtain ⟨-, q1, q2, q3, q4, q5, ⟨q6, q7⟩, q8⟩ := q
  obtain ⟨-, h0, h1⟩ := kd_el c q6 k1 h; have z := owe_ok c _ _ q8
  cases lf_inj (c.nc.inj _ m _ q1 (e.symm.trans k2))
  have : E0 w.k.x (w.y o P y) := rebw_el q4 (.ok q3 (core_ok (w := w.gw o P) c nj q7 k4 (forall_mem_map.2 fun x n i _ => by
    have z := z.2 x n; simp only [Ln.sndC, Ln.tu, Ln.tv, Ln.dr, sw_on c] at z
    exact .inr ⟨x.pk, x.ak, x.w2, x.kd, x.salt, x.tx, by simp only [Ln.row, Ln.sndC, sw_on c]; rfl, g _ (mem_map_of_mem n), z.1, .inl (z.2 i)⟩)
    fun _ => (ob_el c q2 k3 h0).mono fun v u => .inl (z.1 v u)))
  exact E_ite (.sn false this h1 q5) this
theorem rl_el {w : Rl W} {k0 y} (m : (St.r k0 w y).base ⊆ us) (q : w.calls o P d alg ⊆ D) (k : w.ok o P Hs d alg X k0 y) (h : Tru o P d alg X us D Sg Sr k0) : E0 w.x (w.t2 o P) := by
  simp only [Rl.ok, Rl.tail, Rl.calls, ck_on c, Bool.and_eq_true, beq_iff_eq, cons_append, cons_subset, append_subset, all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at k q
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, -⟩, k9⟩ := k; obtain ⟨q1, -, q2, q3, q4, q5, q6, ⟨⟨⟨⟨q7, q8⟩, q9⟩, qa⟩, qb⟩, qc⟩ := q
  have h : E0 w.x w.t := Tru.read c q1 (.inr (.inr ⟨_, _, k2.symm, c.sub _ (m (.head _)) (.tail _ (.head _)), node_el c (m (.head _)) k1 (forall_mem_singleton.2 h)⟩))
  have d0 : w.b0.b = true → Holds o D w.b0.d (w.dd o P) := fun z => by
    simp only [Rl.dd, sw_on c, z, ite_true]; split; split; exact .refl; exacts [.l q6 .refl, .refl]
  have d1 : w.ow = true → Holds o D w.b1.d (w.dd o P) := fun z => by
    simp only [Rl.dd, sw_on c, z, ite_true]; split; split; exact t1.resolve_left (by simp [*]) ▸ .refl; exacts [.r q6 .refl, .refl]
  have u1 : w.ow = true → ∀ v, Dr o D v w.b1.d → un o D w.ou (w.dd o P) v := fun z v r => ⟨t3.resolve_left (by simp [z]), (d1 z).dr r⟩
  have h0 : EK (un o D w.ou (w.dd o P)) w.x _ := (ob_el c q2 k5 (slot_el c k3 q7 h)).mono fun _ z => .inl ⟨t2.resolve_left (by simp [z.1]), (d0 z.1).dr z.2⟩
  have h1 : EK (un o D w.ou (w.dd o P)) w.x _ := (ob_el c q3 k6 (slot_el c k4 q8 h)).mono fun _ z => .inl (u1 (t4.resolve_left (by simp [z.1])) _ z.2)
  have g := core_ok c nj q9 k7 (fun _ _ _ => .inl) fun _ => h0
  have : EK (un o D w.ou (w.dd o P)) w.x (w.out o).1 := tree_imp c _ _ _ _ (imp_map _ fun x n z => by
    obtain ⟨⟨⟨-, p⟩, p1⟩, p2⟩ := k9 x n; have f := fun v z => qc (a := v) (mem_flatMap.2 ⟨_, n, z⟩)
    have z : EK (un o D w.ou (w.dd o P)) w.x (x.val (w.b0.val w.s0.v)) := by
      refine E_ite h0 ?_; split; swap; exact z
      exact (El.unbw c (f _ (.tail _ (.head _))) (p2.resolve_left (by simp [*]) ▸ z)).mono fun v r => .inl (r.elim id (u1 (p1.resolve_left (by simp [*])) v))
    unfold Lf.out; split; swap; exact z
    next e =>
    obtain ⟨⟨p, p3⟩, p4⟩ := p.resolve_left (by simp [e])
    have s : EK (un o D w.ou (w.dd o P)) w.x _ := .s (l := y.2) (m (.tail _ (mem_map.2 ⟨x, mem_filter.2 ⟨n, e⟩, rfl⟩))) (p ▸ p3 ▸ p4 ▸ g)
    exact E_ite s (.sn false z s (f _ (.head _)))) qa qb (k8 ▸ h1 :)
  exact rebw_el q4 (E_ite (.sn false h0 this q5) this)
omit c nj in
/-- what a root of each kind says -/
def Gd (o : Ops W) (P : Par) (d : Nat) (alg : U) (X : Box W) (us : List (Step W)) (D : Cs W) (Sg Sr : W → Prop) : Nat → W → Prop
  | 1, z => ∃ q, z = hc o (lfC q) ∧ lfC q ∈ D ∧ ∀ x ∈ q, X.lrel x.1 x.2
  | 2, z => ∀ a, El o P d alg X us D Sg no no a z
  | _, z => Tru o P d alg X us D Sg Sr z
/-- Sg holds the words of satisfied R rows, Sr the roots made at b = 1; if jn is used, Sg is shut; if plain children stay unopened, all is paid and linked. Off Bad (c.nc), every root is true. -/
theorem truth (hs : ∀ k, Paid o D (X.rr · ·) k → Sg k) (hf : X.fr → (∀ k, Sg k) ∧ ∀ a b, X.lrel a b) : ∀ l : List (St W), (∀ s ∈ l, s.base ⊆ us ∧ s.own o P d alg ⊆ D) → (∀ y ∈ stps o P l, Sr y.1) → (∀ k w, .p k none w ∈ l → Shut o D Sg Sr) →
    valid o P Hs d alg X l → ∀ i, ∀ z ∈ roots o P l i, Gd o P d alg X us D Sg Sr i z
  | [], _, _, _, _ => nofun
  | s :: l, m, f, j, k => by
    have ⟨k, k'⟩ := Bool.and_eq_true_iff.1 k; have ⟨⟨m, q⟩, m'⟩ := forall_mem_cons.1 m; have ⟨f, f'⟩ := forall_mem_append.1 f
    have ih := truth hs hf l m' f' (fun y w z => j y w (.tail _ z)) k'
    suffices Gd o P d alg X us D Sg Sr s.kind (s.root o P) by
      intro i z n; simp only [roots, filter_cons] at n; split at n
      · next e => cases eq_of_beq e; exact (mem_cons.1 n).elim (· ▸ this) (ih _ z)
      · exact ih i z n
    cases s with
    | baseStep s =>
      have m := m (.head _); have q := c.sub _ m
      refine .inr (.inr ⟨_, _, rfl, ?_⟩)
      cases s with
      | v x w => exact ⟨q (.head _), .v m (nil_subset _) rfl⟩
      | s y w => cases k
      | n g rs w =>
        simp only [St.ok, Step.ok, Bool.and_eq_true, all_eq_true, contains_iff_mem] at k
        exact ⟨q (.tail _ (.head _)), node_el c m k.2 fun r n => ih 0 r (k.1 r n)⟩
    | g w b y =>
      simp only [St.ok, St.own, Bool.and_eq_true, beq_iff_eq, cons_subset, all_eq_true] at k q
      show Tru _ _ _ _ _ _ _ _ _ (ite ..); split
      · exact .inl rfl
      obtain ⟨q1, q2, q3, q4, q5, q8⟩ := q; obtain ⟨⟨⟨k1, k2⟩, k3⟩, k5⟩ := k
      have g := core_ok (a := w.ca) (w := gW w b) (X := X) (Sr := Sr) (Sg := Sg) (K := un o D b.b b.d) c nj q8 k3 (forall_mem_map.2 fun z n i _ => by
        have k5 := k5 z n; rw [show z.1 = true from i] at k5; have k6 := k5.1; rw [eq_of_beq (a := z.2.2) k5.2] at k6
        exact .inl k6) fun z => (ob_el c q3 k2 (by
        split at k1
        · rw [eq_of_beq (Bool.and_eq_true_iff.1 k1).1]; exact .z
        · simp only [show w.on = true from z, Bool.and_eq_true, contains_iff_mem, Bool.true_or, Bool.not_true, Bool.false_or, beq_iff_eq] at k1; exact Tru.read c q2 (k1.2 ▸ ih 0 _ k1.1 :)))
      refine .inr (.inr ⟨_, _, rfl, q1, ?_⟩); rw [gY, sw_on c]
      exact rebw_el q5 (.ok q4 (by split; exacts [.la g, g]))
    | l u => exact ⟨u, rfl, q (.head _), fun x n => (ck_on c).symm.trans (all_eq_true.1 k x n)⟩
    | j k0 k1 w y =>
      simp only [St.ok, Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem] at k
      obtain ⟨_, e, n, g⟩ : Gd o P d alg X us D Sg Sr 1 k1 := k.1.2.elim (fun z => ⟨_, by have := k.2; simp only [Lj.ok, ck_on c, Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.2, q (.tail _ (.head _)), fun _ _ => (hf z).2 _ _⟩) (ih 1 _)
      exact .inr (.inr ⟨_, _, rfl, q (.head _), lj_el c nj q k.2 (ih 0 _ k.1.1) e n g⟩)
    | r kid w y =>
      simp only [St.ok, Bool.and_eq_true, contains_iff_mem] at k
      cases z : w.st
      · exact .inr (.inr ⟨_, _, by simp only [St.root, Rl.root, z]; rfl, q (.tail _ (.head _)), rl_el c nj m q k.2 (ih 0 _ k.1)⟩)
      · exact .inr (.inl (f (_, _, _) (by simp only [z, ite_true]; exact .head _)))
    | a u =>
      simp only [St.ok, St.own, append_subset, all_eq_true, ck_on c] at k q
      exact fun _ => chain_el _ _ q.1 .z (forall_mem_map.2 fun x n => have i := q.2 (mem_map_of_mem n); .dr i (hs _ ⟨_, _, i, rfl, k x n⟩))
    | p k0 r w =>
      simp only [St.ok, St.own, Bool.and_eq_true, contains_iff_mem, append_subset] at k q; obtain ⟨k, x1, x2⟩ := k
      refine .inr (.inr ⟨_, _, rfl, q.1 (.head _), ?_⟩); have t := ih 0 _ k.1.1
      cases r with
      | some r =>
        obtain z | z : X.fr ∨ r ∈ roots o P l 2 := by simpa [ck_on c] using k.1.2
        · exact pay_el (Rr := fun _ => True) (j := False) c (fun _ _ => ⟨trivial, trivial⟩) nofun (fun _ _ _ _ => (hf z).1 _) rfl q.1 k.2 t trivial (by simpa [ck_on c, eq_of_beq x1] using x2)
        · exact pay_el (j := True) c (El.open c true) (fun _ => El.lo) (fun _ _ h g => h.paid c (fun _ _ _ h => h.no.elim) g) rfl q.1 k.2 t (ih 2 r z _) (by simp)
      | none =>
        have k2 := k.2; simp only [Pw.ok, Bool.and_eq_true] at k2
        exact pay_el (j := True) c (El.open c true) (fun _ => id) (fun _ _ h g => h.paid c (j _ _ (.head _)) g) rfl q.1 k.2 t
          (slot_el c k.1.2 q.2 (kd_el c (fun _ z => q.1 (by simp only [Pw.calls, cons_append, mem_cons, mem_append, z, true_or, or_true])) k2.1.1.1.1.1.1.1 t).1) (by simp)
    | q u =>
      simp only [St.ok, St.own, ck_on c, all_eq_true, contains_iff_mem, cons_append, cons_subset, append_subset, mem_cons] at k q
      exact .inr (.inr ⟨_, _, rfl, q.1, (chain_iff c _ _ q.2.1).2 ⟨.z, fun y n => let ⟨x, i, n⟩ := mem_flatten.1 n
        ((chain_iff c _ _ fun _ z => q.2.2 (mem_flatMap.2 ⟨x, i, z⟩)).1 ((k x i).elim (fun e => by rw [e]; exact .z) fun z => (ih 2 _ z _).lo)).2 y n⟩⟩)
end LedgerRules.RecursiveRows.WideDebts
#print axioms LedgerRules.RecursiveRows.WideDebts.truth
