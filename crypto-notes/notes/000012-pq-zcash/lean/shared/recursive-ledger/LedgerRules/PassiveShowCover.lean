import LedgerRules.ShowMatchedEntries
import LedgerRules.BuiltSlotDials
import LedgerRules.PassiveShowObjects
/-! Show + Cov => DP: matched events have matched view entries. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.BuiltQuadSlot
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Criterion
variable {lt lt' : Term → Term → Bool} {accts : List Acct} {roles : List LedgerRules.Role} {Q : Term → Term → Prop}
variable {P : Par} {two : Bool} {Kc : Nat} {g : CoreLeakView.Dial} {w : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat}
theorem unseen {z e d} (a : Show (symEnv accts roles lt) g w s τ z e d) (n : seen (.chain :: roles) z = false) : d = .nil := by
  have k : ∀ (to_ : List LedgerRules.Role) d, to_.any (.chain :: roles).contains = false → shown (symEnv accts roles lt) to_ d = .nil := fun to_ d h =>
    if_neg fun x => by
      obtain ⟨a, m, p⟩ := List.any_eq_true.1 x
      exact List.any_eq_false.1 h a m (by simp only [List.contains_cons, Bool.or_eq_true]; exact .inr p)
  cases a <;> first | rfl | exact k _ _ n | cases n
variable {c : Cx} {w' : World (cD lt' P two Kc)} {s' : CoreLeakView.S} {τ' : List Nat} (hP : P.Ok) (h : Hy c.X c.Y c.al) (S : Std c.on)
  (all : ∀ i, g.has i = true) (B : Br c w s τ) (B' : Br c.symm w' s' τ') (hQ : ∀ a b, RC c a b → Q a b)
include hQ in
theorem sigs_dp {b : Bool} {p p' ss ss'} {r r' : SReq Term} (a : if b then ∃ D, device (cD lt P two Kc) (symEnv accts roles lt) p r = some (D, ss) else ss = [])
    (a' : if b then ∃ D, device (cD lt' P two Kc) (symEnv accts roles lt') p' r' = some (D, ss') else ss' = [])
    (q : All2 (fun a b : Term × Term => RC c a.1 b.1 ∧ RC c a.2 b.2) (if r.tau.isNone then [(auT p, r.msg (symOps lt) P)] else [])
      (if r'.tau.isNone then [(auT p', r'.msg (symOps lt') P)] else [])) : DP Q (docSigs ss) (docSigs ss') := by
  cases b
  · cases a; cases a'; exact .set (xs := []) .nil .nil
  · obtain ⟨_, a⟩ := a; obtain ⟨_, a'⟩ := a'; rw [dev_eq a, dev_eq a']
    exact .set (dp_list (all2_mapd (MoveVerdicts.imp q fun _ _ _ _ r => .cons (.w (hQ _ _ r.1)) (.cons (.w (hQ _ _ r.2)) .nil)))) (.refl _)
include h B B' hQ
theorem note_dp {n m n' m'} (a : NM w s n m) (a' : NM w' s' n' m') (k : c.X.sc n → c.Y.sc n' → c.al.nt n n') : DP Q (dNote m) (dNote m') := by
  obtain ⟨p, rfl⟩ := B.nm _ _ a; obtain ⟨q, rfl⟩ := B'.nm _ _ a'
  exact dp_of_dr hQ (dr_note (nr_nt h (k p q))) rfl
theorem notes_dp {ns ms ns' ms'} (a : NB w s ns ms) (a' : NB w' s' ns' ms') (k : Cov c (.notes ns) (.notes ns')) : DP Q (bagN ms) (bagN ms') := by
  obtain ⟨_, _, e, k⟩ := k; cases e
  exact dp_bag k a a' fun _ _ _ _ _ t p q => note_dp h B B' hQ p q t
include hP S all
theorem form_dr {y y' e e'} (a : FM w s y e) (a' : FM w' s' y' e') (m : DM c.Rb (form c.on (CoreLeakView.tagF g y)) (form c.on (CoreLeakView.tagF g y')))
    (k : FoC c (CoreLeakView.tagF g y) (CoreLeakView.tagF g y')) : DR (RC c) (dBody e.1) (dBody e'.1) ∧ y.2 = y'.2 := by
  obtain ⟨f, an⟩ := y; obtain ⟨f', an'⟩ := y'
  obtain ⟨r, x, st, cl, _, q, p, _⟩ := a; obtain ⟨r', x', st', cl', _, q', p', _⟩ := a'
  obtain ⟨i, fe, rfl⟩ : ∃ i fe, f = CoreLeakView.formOf s r i fe := ⟨_, _, q⟩; obtain ⟨i', fe', rfl⟩ : ∃ i fe, f' = CoreLeakView.formOf s' r' i fe := ⟨_, _, q'⟩
  have b := B.cl _ _ cl; have b' := B'.cl _ _ cl'
  simp only [form, Doc.tup, Doc.list, dm_cons, extD, num, S.t .ext (by decide), if_true, dm_n, Int.natCast_inj] at m
  have t : cp (s.t.plan r).q.ext.till (cp i an) = cp (s'.t.plan r').q.ext.till (cp i' an') := by simpa [CoreLeakView.tagF, all, CoreLeakView.formOf] using m.2.2.2.1.2.1
  obtain ⟨t1, t⟩ := LedgerRules.Priv.PassiveNames.cp_inj t; obtain ⟨rfl, rfl⟩ := LedgerRules.Priv.PassiveNames.cp_inj t
  obtain ⟨me, ef, _, ac, _, ff⟩ := k rfl
  obtain rfl : fe = fe' := ef
  obtain ⟨n, pr⟩ := slot_at b b' ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (ac.2 (ord_ne b :) (ord_ne b' :))
  have ff : c.al.ff (s.t.plan r).q.f (s'.t.plan r').q.f fe := ff (b.run.2.2.2.2 ▸ b.run.2.1 :) (b'.run.2.2.2.2 ▸ b'.run.2.1 :) rfl
  rw [b.run.2.2.2.2, b'.run.2.2.2.2] at ff
  exact ⟨body_dr hP h b b' p p' n (fun t l => (pr t l).2.2 t t ⟨b.run.1, l, rfl⟩ ⟨b'.run.1, (n ▸ l :), rfl⟩ rfl) ff me.1 m.2.2.2.1.1
    (cr_of b b' t1 me.2.2.1 me.2.2.2), rfl⟩
theorem stamp_dp (rl : c.on .rel = true) {a b a' b'} (p : SM w s τ a b) (p' : SM w' s' τ' a' b') (k : StC c (tagS g a) (tagS g a'))
    (AN : ∀ n y y', anc w n = some y → anc w' n = some y' → (∃ t, (t, y) ∈ b.2) → InS (tagS g a) n → y.1 = y'.1 ∧ Q y.2 y'.2) :
    DP Q (relW (symEnv accts roles lt) b.1) (relW (symEnv accts roles lt') b'.1) ∧ DP Q (dPack b.2) (dPack b'.2) := by
  obtain ⟨_, _, _, t, l, u, v⟩ := p; obtain ⟨_, _, _, t', l', u', v'⟩ := p'
  refine ⟨.w (hQ _ _ ?_), dp_bag k.2.2.2.2 ⟨_, all2_mapl _ (MoveVerdicts.imp u fun _ m _ _ r => And.intro m r), v⟩ ⟨_, all2_mapl _ u', v'⟩ ?_⟩
  · have := rk_M (X := c.X) (Y := c.Y) (.atm (k.2.2.2.1 rl))
    have e : ∀ t, 3 * (2 * t + 1) + 1 = 6 * t + 4 := fun t => by omega
    simp only [symEnv, e, ← B.rx _ _ t, ← B'.rx _ _ t']; exact this
  · rintro _ _ e e' m ⟨d, f⟩ ⟨y, rfl, my, q⟩ ⟨y', rfl, q'⟩
    obtain ⟨d, n⟩ := form_dr hP h S all B B' hQ q q' d f
    obtain ⟨_, _, _, _, _, _, _, x⟩ := q; obtain ⟨_, _, _, _, _, _, _, x'⟩ := q'
    have := AN _ _ _ x (n ▸ x') ⟨_, m⟩ ⟨_, List.mem_map_of_mem my, y.1.p.ext.till, y.1.e, by simp [CoreLeakView.tagF, all]⟩
    exact .cons (dp_of_dr hQ d (nos_body _)) (.cons (this.1 ▸ .n _) (.cons (.w this.2) .nil))
/-- Q: any relation above RK that also relates the anchor words of this entry (AN). -/
theorem show_dp (o : c.on .recv = true ∧ c.on .parent = true ∧ c.on .rel = true) (hC : c.C = .chain :: roles) (HT : ∀ a, CoreLeakView.ht s a = CoreLeakView.ht s' a)
    {z e d z' e' d'} (a : Show (symEnv accts roles lt) g w s τ z e d) (a' : Show (symEnv accts roles lt') g w' s' τ' z' e' d')
    (AN : ∀ a y y', anc w a = some y → anc w' a = some y' → InB d y → InE d y → (∃ st ∈ stampsOf z, InS st a) → y.1 = y'.1 ∧ Q y.2 y'.2)
    (v : EvC c z z') (v' : seen c.C z' = true → seen c.C z = true) (xm : seen c.C z = true → XM c s s' z z' e e') : DP Q d d' := by
  cases sn : seen c.C z
  · have sn' : seen c.C z' = false := Bool.eq_false_iff.2 fun k => by simp [v' k] at sn
    rw [unseen a (hC ▸ sn), unseen a' (hC ▸ sn')]; exact .nil
  have k := (v sn).2; have xm := xm sn; have t := tg_eq k
  have R {to_ to_' : List LedgerRules.Role} (e : to_.filter c.C.contains = to_'.filter c.C.contains) := hC ▸ e
  have z0 : DP Q (docSigs []) (docSigs []) := .set (xs := []) .nil .nil
  cases a <;> cases a' <;> (try (first | (cases t; done) | exact xm.elim | (cases xm; done) | (cases xm.1; done))) <;> replace k := a2_1 k
  case hid.hid => exact .nil
  case no1.no1 => exact shown_dp (R (rc_eq o.1 k.1.1)) fun _ => .cons .nil z0
  case no2.no2 => exact shown_dp (R (rc_eq o.1 k.1.1)) fun _ => .n _
  case no3.no3 => exact shown_dp (R (rc_eq o.1 k.1.1)) fun _ => .cons (.n _) z0
  case no4.no4 => exact .n _
  case credit.credit => exact .n _
  case ask.ask =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := xm
    exact shown_dp (R (rc_eq o.1 k.1.1)) fun _ => dp_list (all2_map fun _ _ => .n _)
  case press.press =>
    obtain ⟨d, _, _, _, e, m, _, _, f⟩ := k.1; cases e
    have b := B.cl _ _ ‹_›; have b' := B'.cl _ _ ‹_›
    obtain ⟨f, y⟩ := (f nofun).2 (.inl ⟨ord_ne b, ord_ne b'⟩)
    exact shown_dp (R (rc_eq o.1 d)) fun _ => dp_of_dr hQ (sreq_dr hP h b b' m f y) (nos_sreq _)
  case plan.plan =>
    obtain ⟨d, _, _, _, e, m, _, _, f⟩ := k.1; cases e
    have b := B.cl _ _ ‹_›; have b' := B'.cl _ _ ‹_›
    obtain ⟨f, y⟩ := (f nofun).2 (.inl ⟨ord_ne b, ord_ne b'⟩)
    obtain ⟨x1, x2, x3⟩ := xm.2.2.2 rfl
    obtain ⟨u, q⟩ := plan_dr hP h b b' m f y x1 x2 x3
    exact .cons (.n _) (.cons (dp_of_dr hQ u (nos_plan _)) (.cons (sigs_dp hQ ‹_› ‹_› q) .nil))
  case job.job =>
    obtain ⟨d, _, _, e, fe, f⟩ := k.1; cases e; cases fe
    have b := B.cl _ _ ‹_›; have b' := B'.cl _ _ ‹_›
    obtain ⟨f, y⟩ := f (.inl ⟨(ord_ne b :), (ord_ne b' :)⟩)
    exact shown_dp (R (rc_eq o.1 d)) fun _ => .cons (dp_of_dr hQ (job_dr hP h b b' ‹_› (by rw [HT]; assumption) f y xm.2.1 xm.2.2.1) (nos_job _ _)) z0
  case send.send =>
    have p := ‹SM w s τ _ _›; have p' := ‹SM w' s' τ' _ _›; have n := ‹NB w s _ _›; have n' := ‹NB w' s' _ _›
    obtain ⟨d, _, _, e, f⟩ := k.1; cases e
    refine shown_dp (R (rc_eq o.1 d)) fun u => ?_
    have := stamp_dp (accts := accts) (roles := roles) hP h S all B B' hQ o.2.2 p p' f fun a y y' i j q z => AN a y y' i j (fun _ _ _ _ e => by
      have := congrArg isB e; rw [isB_shown] at this; cases this) (q.imp fun _ q => .inl (u.imp fun _ u => ⟨_, _, _, u, q⟩)) ⟨_, .head _, z⟩
    exact .cons (.n _) (.cons this.1 (.cons this.2 (.cons (notes_dp h B B' hQ n n' (a2_1 k.2).1) .nil)))
  case block.block =>
    have p := ‹All2 (SM w s τ) _ _›; have p' := ‹All2 (SM w' s' τ') _ _›; have n := ‹NB w s _ _›; have n' := ‹NB w' s' _ _›
    have bp := pick_perm p ‹_›; have bp' := pick_perm p' ‹_›
    obtain ⟨d, _, _, _, _, e, pa, f⟩ := k.1; cases e; cases pa o.2.1
    have := all2_three (MoveVerdicts.unmap f) (MoveVerdicts.imp p fun _ m _ _ r => And.intro m r) p' fun x y u v m i ⟨mx, j⟩ l =>
      stamp_dp (accts := accts) (roles := roles) hP h S all B B' hQ o.2.2 j l i fun a y y' i j q z =>
      AN a y y' i j (fun _ _ _ _ e => by
        simp only [Doc.list, Doc.cons.injEq] at e; rw [← (Laws.dl_iff Laws.pack _ _).1 (Doc.set.inj e.2.2.1)]
        exact q.imp fun _ q => List.mem_flatten.2 ⟨_, bp.symm.subset (List.mem_map_of_mem m), q⟩)
        (q.imp fun _ q => .inr ⟨_, _, _, _, rfl, List.mem_flatten.2 ⟨_, bp.symm.subset (List.mem_map_of_mem m), q⟩⟩) ⟨_, List.mem_map_of_mem mx, z⟩
    refine .cons (.n _) (.cons (dp_list (all2_mapd (MoveVerdicts.imp this fun _ _ _ _ r => r.1))) (.cons ?_ (.cons (notes_dp h B B' hQ n n' (a2_1 (a2_1 k.2).2).1) .nil)))
    exact dp_bag ⟨_, .refl _, this⟩ ⟨_, all2_graph _, bp.symm⟩ ⟨_, all2_graph _, bp'.symm⟩ fun _ _ _ _ _ r u v => u ▸ v ▸ r.2
  case pk.pk => obtain ⟨_, _, e, f⟩ := k.1; cases e; exact .w (hQ _ _ ((dr_keys hP).1 f))
  case pak.pak => obtain ⟨_, _, e, f⟩ := k.1; cases e; exact dp_of_dr hQ ((dr_keys hP).2.1 ((h.g.ky _ _ _ f).2.1 (Nat.le_refl _)) f) rfl
  case host.host => obtain ⟨_, _, e, f⟩ := k.1; cases e; exact dp_of_dr hQ ((dr_keys hP).2.2 xm.1 (xm.2 _ _ rfl rfl) f) rfl
  case seed.seed =>
    have n := ‹NB w s _ _›; have n' := ‹NB w' s' _ _›
    obtain ⟨_, _, e, f⟩ := k.1; cases e
    exact .cons (.w (hQ _ _ (rk_M (.pa f)))) (notes_dp h B B' hQ n n' (a2_1 k.2).1)
  case note.note =>
    have n := ‹NM w s _ _›; have n' := ‹NM w' s' _ _›
    obtain ⟨_, _, e, l, f, q⟩ := k.1; cases e
    rw [List.perm_singleton.1 f] at q; exact note_dp h B B' hQ n n' (a2_1 q).1
  case nseed.nseed =>
    obtain ⟨_, i', j', e, e', f⟩ := k.1
    cases Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by decide) e)
    cases Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by decide) (LEv.seed.inj e'))
    exact .w (hQ _ _ (rk_M (.atm f)))
end LedgerRules.Priv.DeliverySim.QuadFileSlot
