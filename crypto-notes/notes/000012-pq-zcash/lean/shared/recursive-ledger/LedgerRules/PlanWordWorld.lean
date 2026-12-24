import LedgerRules.NamedPlans
/-! From SimP to the world of the recursive design's words (Wk). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
structure Wk (w : World (cD lt P two Kc)) (s : CoreLeakView.S) (X : LeakWd) : Prop where
  wf : X.WF
  sk : X.pl = plK s ∧ X.cf = cfK s ∧ X.src = srcK s ∧ X.sc = scK s ∧ X.run = runK s ∧ X.C = P.C ∧ X.hk = hkW w
  so : ∀ r, X.hf r = true ∧ X.rs r = some r ∧ X.kc r = (ax s (r / 2)).cap ∧ X.own r = (s.t.plan (r / 2)).p ∧ X.rng r = limbs 0 (uu (X.c r)) 0 0
  z : ∀ r, ∃ t, .coin (3 * t) 0 ∈ X.pre r
  kn : X.kn = (B0 w s).tw.kn
  plan : ∀ k x, w.plan? k = some x → Laid P lt X (2 * k) x.plan.dr.x1 (0 - x.plan.q.hd.vbal) (x.plan.q.hd.coin == 0) x.plan ∧ Solo P lt X (2 * k) x.plan ∧
    cu0 lt x.plan = (x.plan.q.hd.coin != 0) ∧ X.tf (2 * k) = !CoreLeakView.spends s k ∧
    (∀ t, X.gnd (2 * k) = some t ↔ (s.t.plan k).q.ext.coin = 0 ∧ t < X.n (2 * k) ∧ ixK s (2 * k) t = 0) ∧ (s.t.plan k).q.net = (s.t.plan k).q.pub
  sd : ∀ c r t, X.src c = .out r t → SeedM s (X.at_ r t).n (.coin (X.sd c).1 (X.sd c).2)
  seeds : ∀ y ∈ s.seeds, scK s y.1 ∧ (∃ r t, X.src y.1.cls = .out r t) ∧ 0 < y.2 ∧ X.sd y.1.cls = (3 * (y.2 - 1) + 2, 0)
theorem x_n {s} {X : LeakWd} (e : X.pl = plK s) (r) : X.n r = (wireK s r).length := by simp [LeakWd.n, e, plK]
theorem x_at {s} {X : LeakWd} (e : X.pl = plK s) {r t : Nat} {a} (k : (wireK s r)[t]? = some a) : X.at_ r t = { a with r := cp a.r a.i, i := 0 } := by
  simp [LeakWd.at_, e, plK, k]
theorem pasv_tape {x : List Ev} (p : pasv x = true) : ∀ e ∈ x, e.tape = 0 := fun e m => by
  have := List.all_eq_true.1 p e m; cases e <;> first | rfl | exact beq_iff_eq.1 this
variable {w : World (cD lt P two Kc)} {s : CoreLeakView.S} (hP : P.Ok) (h : SimP (symEnv accts roles lt) w s)
include hP h
theorem out_rcm {k j n x o} (a : CoreLeakView.ref s (.out k j) = (n, true)) (e : w.plan? k = some x) (q : x.req.outs[j]? = some o) :
    ∃ ps, (B0 w s).rcm n.cls = H DomainTagNumber.rcm [o.2.2, ps] := by
  obtain ⟨t, d, _, f⟩ := (h.more.plan k x e).frm; obtain ⟨_, _, _, z, _⟩ := (ref_outO h.ok).1 a
  obtain ⟨_, c, it⟩ := out_item hP h e f ((h.more.plan k x e).len.1 ▸ z); cases q.symm.trans c
  have := congrArg Note.rcm (nm_kn hP h (m := (ouI d o j).1.nt) ⟨_, a, by rw [out_at hP e f.f, it]; rfl⟩).1
  exact ⟨_, this⟩
theorem wk_any {G} (i : Inv (symEnv accts roles lt) w G) (pa : ∀ e ∈ w.ev, e.tape = 0) : ∃ X, Wk w s X := by
  have ch : ∀ r, ∃ y : Option (Dt lt P (hGap P two Kc) fun _ => 0), (¬runK s r → y = none) ∧ (runK s r → ∃ z, y = some z) ∧
      ∀ z, y = some z → ∃ k, r = 2 * k ∧ w.plan? k = some z.x ∧ Lk s k z.x z.t z.d z.ord := fun r => by
    by_cases u : runK s r
    · obtain ⟨x, e⟩ := has_plan hP h u.2; obtain ⟨t, d, o, f⟩ := (h.more.plan _ x e).frm
      refine ⟨some ⟨x, t, d, o⟩, fun k => absurd u k, fun _ => ⟨⟨x, t, d, o⟩, Eq.refl _⟩, fun z q => ?_⟩
      rw [← Option.some.inj q]; exact ⟨r / 2, by have := u.1; omega, e, f⟩
    · exact ⟨none, fun _ => Eq.refl _, fun k => absurd k u, fun z q => absurd q (Option.some_ne_none z).symm⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice ch
  have nf : ∀ r z, F r = some z → Named (B0 w s) r z.x ∧ PlanLayout.From z.x z.t z.d z.ord := fun r z e => by
    obtain ⟨k, rfl, p, f⟩ := (hF r).2.2 z e; exact ⟨named hP h p f, f.f⟩
  have inj := pre_inj (fun r z e => (nf r z e).2) fun r r' z y a b e => by
    obtain ⟨k, rfl, p, f, _⟩ := (hF r).2.2 z a; obtain ⟨k', rfl, p', f', _⟩ := (hF r').2.2 y b
    obtain ⟨c, mc, rfl, _, _, u⟩ := plan_from hP i p; obtain ⟨c', mc', rfl, _, _, u'⟩ := plan_from hP i p'
    rw [untaped i pa c mc c' mc' ((from_tick u f).trans (e.trans (from_tick f' u')))]
  obtain ⟨wf, z, re⟩ := world_fill hP (B0 w s) (inj := inj) rfl (fun _ => ⟨rfl, rfl, rfl⟩) (names h.ok _ _ _ _ (cls0 hP h))
    (fun r u => ⟨(hF r).1 u, by show (wireK s r).map _ = []; rw [wireK, if_neg (show ¬runK s r from u)]; rfl⟩) (fun r u => (hF r).2.1 u) nf
  have at' : ∀ {r t : Nat} {a}, (wireK s r)[t]? = some a → (((B0 w s).fill F inj).tw.at_ r t) = { a with r := cp a.r a.i, i := 0 } := fun e => x_at rfl e
  have nn : ∀ r, ((B0 w s).fill F inj).tw.n r = (wireK s r).length := x_n rfl
  refine ⟨_, wf, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun r => ⟨rfl, rfl, rfl, rfl, congrArg (fun c => ((limbs 0 (uu c) 0 0 : Nat) : Int)) (Nat.zero_add _)⟩, z, rfl,
    fun k x e => ?_, fun c r t e => ?_, fun y m => ?_⟩
  · have u := run_of hP h e; obtain ⟨y, q⟩ := (hF _).2.1 u; obtain ⟨k', ek, p, Lf⟩ := (hF _).2.2 y q
    obtain rfl : k = k' := by omega
    obtain rfl : y.x = x := Option.some.inj (p.symm.trans e)
    have R := re _ y q; have L := real_laid hP R; have M := h.yes k _ e; have f := Lf.f; have D := (from_O hP f).1
    have st : ((B0 w s).fill F inj).st (2 * k) = (0 - y.d.hd.vbal, y.d.hd.coin == 0, y.d.x1) := by simp only [Base.fill, q, Option.map, Option.getD]
    have tf : ((B0 w s).fill F inj).tf (2 * k) = (wire y.d y.ord).all fun y => y.1.vr.isNone && !y.1.sp := by simp only [Base.fill, q, Option.map, Option.getD]
    have co : y.d.hd.coin = (s.t.plan k).q.ext.coin := by rw [f.run.D.coin, M.hd.2.2.2.2.1]
    have g0 : ∀ t : Nat, (s.t.plan k).q.ext.coin = 0 → (ordK s k)[t]? = some 0 → ∃ a, (wire y.d y.ord)[t]? = some a ∧ a.2.2.2.2 = true := fun t c z => by
      obtain ⟨v, a, b⟩ := Option.map_eq_some_iff.1 (D.gr (M.hd.2.2.2.2.1 ▸ c))
      exact ⟨_, by
        have a : y.x.req.ins[0]? = some v := List.head?_eq_getElem? ▸ a
        rw [wire_pt hP h e Lf, z]; exact (its_at hP h e Lf ((h.ok.plan k M.st.1).slot.1.2 0 ((h.more.plan k _ e).len.1 ▸ (List.getElem?_eq_some_iff.1 a).1))).trans (D.inp a), by simp [spI, co, c, b]⟩
    rw [st, ← from_x1 f] at L
    refine ⟨by rw [f.hd.2.2]; exact L, real_solo hP R f.hd.1 (by rw [f.hd.2.2]), by rw [f.run.dr.2.2.2]; exact (real_gr hP R).2.2.2 rfl,
      tf.trans (Bool.eq_iff_iff.2 ?_), fun t => ⟨fun c => ?_, fun c => ?_⟩, ?_⟩
    · simp only [List.all_eq_true, CoreLeakView.spends, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
      refine ⟨fun c a m => ?_, fun c a m => ?_⟩
      · obtain ⟨j, l, rfl⟩ := List.getElem_of_mem m; obtain ⟨t, z⟩ := wire_has h.ok M.st.1 (List.getElem?_eq_getElem l)
        have := c _ (List.mem_of_getElem? (real_itm hP R (nn _ ▸ (List.getElem?_eq_some_iff.1 z).1)).1)
        rw [LeakWd.itm, at' z] at this; simpa using this
      · obtain ⟨t, l, rfl⟩ := List.getElem_of_mem m; have l' := real_n hP R ▸ l; have z := List.getElem?_eq_getElem (nn _ ▸ l')
        have := (wire_inv h.ok z).2.2; rw [half] at this
        simp [(List.getElem?_eq_some_iff.1 (real_itm hP R l').1).2, LeakWd.itm, at' z, c _ (List.mem_of_getElem? this)]
    · have c0 := co ▸ (gnd_clr hP R c).1; have l := (real_ok hP R).gnd t c
      obtain ⟨t0, l0, z⟩ := List.getElem_of_mem ((ord_perm h.ok M.st.1).mem_iff.2 (List.mem_range.2 (h.ok.plan k M.st.1).slot.2.2))
      have z := (List.getElem?_eq_getElem l0).trans (congrArg some z); obtain ⟨a, a1, a2⟩ := g0 t0 c0 z
      obtain ⟨_, b, _⟩ := List.findIdx?_eq_some_iff_getElem.1 (R.gnd.symm.trans c)
      obtain rfl := clr_one hP f.run.D f.run.pm a1 (List.getElem?_eq_getElem _) a2 b
      have v := List.getElem?_eq_getElem (nn _ ▸ l); have := (wire_inv h.ok v).2.1; rw [half, z] at this
      exact ⟨c0, l, by simp only [ixK, List.getD_eq_getElem?_getD, v, Option.getD_some]; exact (Option.some.inj this).symm⟩
    · have v := List.getElem?_eq_getElem (nn _ ▸ c.2.1); have z := (wire_inv h.ok v).2.1; have x0 := c.2.2
      simp only [ixK, List.getD_eq_getElem?_getD, v, Option.getD_some] at x0; rw [half, x0] at z
      obtain ⟨a, a1, a2⟩ := g0 t c.1 z; rw [(real_itm hP R c.2.1).1] at a1; cases a1
      simp only [LeakWd.itm, Bool.and_eq_true, beq_iff_eq] at a2; exact a2.2
    · have := D.net
      have v : (s.t.plan k).q.acts.map (fun a => if a.spend then (a.n.v : Int) else -a.n.v) = (y.d.acts.filterMap id).map fun y =>
          if y.1.sp then (y.1.nt.v.toNat : Int) else -y.1.nt.v.toNat := List.ext_getElem? fun j => by
        have := congrArg (Option.map fun z : Bool × Note Term => if z.1 then (z.2.v.toNat : Int) else -z.2.v.toNat) (item_eq hP h e Lf j)
        simp only [List.getElem?_map, Option.map_map, Function.comp_def] at this ⊢; rw [this]
        cases c : (s.t.plan k).q.acts[j]?; rfl
        obtain ⟨t, z⟩ := wire_has h.ok M.st.1 c; have := (sc_v h.ok (wire_r h.ok z).2.1).1
        simp only [Option.map_some, LeakWd.kn, uu, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
      rw [Plan.net, v, M.hd.2.2.1, (h.more.plan k _ e).cap]; omega
  · obtain ⟨a, p, o, rfl⟩ := (src_out h.ok).1 e; obtain ⟨u, _, q⟩ := wire_inv h.ok p; obtain ⟨j, _, _, _, l, _⟩ := (out_cls h.ok p o).2
    obtain ⟨x, y⟩ := has_plan hP h u.2; have N := h.more.plan _ x y; obtain ⟨_, _, _, f⟩ := N.frm; obtain ⟨_, v, _⟩ := out_item hP h y f (N.len.1 ▸ l)
    obtain ⟨ps, z⟩ := out_rcm hP h ((ref_outO h.ok).2 ⟨u.2, _, a, l, q, rfl⟩) y v
    have sm := (N.outs j _ _ a v (N.len.1 ▸ l) q).2.2
    show SeedM s _ (.coin (sdOf ((B0 w s).rcm _)).1 (sdOf ((B0 w s).rcm _)).2); rw [at' p, z]
    rcases sm with ⟨b, c, d⟩ | ⟨b, c, d⟩
    · rw [c]; exact .inl ⟨b, rfl, d⟩
    · rw [d]; exact .inr ⟨b, c, rfl⟩
  · obtain ⟨k, j, x, o, e, a, q, p, c⟩ := h.more.seeds y m; obtain ⟨ps, z⟩ := out_rcm hP h a e q
    obtain ⟨n, _, b, b0, b1, b2⟩ := (ref_outO h.ok).1 a; obtain ⟨t, v⟩ := wire_has h.ok n b1
    exact ⟨ref_sc h.ok a, ⟨_, t, (src_out h.ok).2 ⟨b, v, ((h.ok.plan k n).act _ _ b1).2.2.1.trans (decide_eq_false (Nat.not_lt.2 ((h.ok.plan k n).ge b0))), by rw [b2]⟩⟩, p, by
      show sdOf ((B0 w s).rcm _) = _; rw [z, c]; rfl⟩
omit h
theorem wk_ofU {b G} (_ : P.own = b) (h : SimP (symEnv accts roles lt) w s) (i : Inv (symEnv accts roles lt) w G) (pa : ∀ e ∈ w.ev, e.tape = 0) : ∃ X, Wk w s X :=
  wk_any hP h i pa
theorem wk_of {b G} (_ : P.own = b) (h : SimP (symEnv accts roles lt) w s) (i : Inv (symEnv accts roles lt) w G) (pa : pasv w.ev = true) : ∃ X, Wk w s X :=
  wk_any hP h i (pasv_tape pa)
end LedgerRules.Priv.DeliverySim
