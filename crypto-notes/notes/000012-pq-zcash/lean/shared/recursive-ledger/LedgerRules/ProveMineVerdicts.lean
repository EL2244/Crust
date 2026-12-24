import LedgerRules.AnchorWindowCoins
/-! The verdicts on prove and mine, on chains that the coalition helped to write. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Criterion.CoalitionObjects
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.DeliverySim
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s s' : CoreLeakView.S} {τ τ' : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
local notation "All2" => LedgerRules.Priv.All2
local notation "Cl" => LedgerRules.Priv.DeliverySim.Cl
local notation "Built" => LedgerRules.ChainCircuits.Built
open Mine
/-- the coin of form f is none, or no body of the coalition on the branch can have used it (l: the events so far) -/
def coinOk (s : CoreLeakView.S) (l : List Ev) (tip : Nat) (f : Form) : Bool := f.p.ext.coin == 0 || (s.t.chain tip).all (·.fs.all (·.p.me % 2 == 0)) ||
  f.p.ext.coin % 2 == 1 && l.all fun | .pressX p => p != coinOwner f.p.ext.coin | _ => true
theorem bg_pw {α β : Type} {R : α → β → Prop} {S S'} {l m} (h : BG R l m) (sy : ∀ {a b}, S' a b → S' b a) (p : m.Pairwise S')
    (k : ∀ a b a' b', R a b → R a' b' → S' b b' → S a a') : l.Pairwise S := by
  obtain ⟨z, a, q⟩ := h; replace p := (q.pairwise_iff sy).2 p; clear q
  induction a with
  | nil => exact .nil
  | cons x a ih => cases p with | cons u p => exact .cons (fun y my => let ⟨_, t, r⟩ := all2_l a y my; k _ _ _ _ x r (u _ t)) (ih p)
namespace Cw
variable (c : Cw accts roles g w s τ G)
include c
theorem zero {u k} (e : w.pack? u = some k) : (s.t.pack u).2 = 0 := by
  by_cases t : u ∈ w.taint
  · obtain ⟨_, _, q, _⟩ := c.sim.k.off u t; rw [q]
  · exact (c.sim.k.yes u k e ((c.sim.k.t.2 u).1 t)).1
theorem sig {r x} (h : w.plan? r = some x) (q : x.txid.isSome = true) (ex) :
    x.closed = true ∧ sigOk EE w (x.sigs ++ ex) (x.plan.au, x.plan.q.msg oo P) = true := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 q
  have sg := (c.sim.p.yes r x h).sg
  rw [hi] at sg
  obtain ⟨cl, _, D, dv⟩ := sg
  obtain ⟨_, _, _, _, b, _⟩ := c.built ⟨h, cl⟩
  refine ⟨cl, Bool.or_eq_true_iff.2 (b.au.imp (fun ⟨_, tau, au⟩ => ?_) fun ⟨_, _, au, y, tm⟩ => ?_)⟩
  · obtain ⟨_, e, m⟩ := device_some dv
    obtain ⟨z, mz, _, po⟩ := c.inv.plan r x h
    obtain ⟨a, ma, ea⟩ := (c.inv.born z mz).party
    cases (LedgerRules.ite_some e).2
    refine List.contains_iff_mem.2 (List.mem_append_left _ ((m _).2 ⟨by rw [au, tau]; exact .head _, .inr ⟨a, ma, ea.trans po.same.1.symm, ?_⟩⟩))
    rw [au, po.same.1, ← ea]; rfl
  · rw [Bool.not_eq_true', honestKey, au, tm]
    exact List.any_eq_false.2 fun a _ k => nomatch eq_of_beq (Bool.and_eq_true_iff.1 k).2
theorem v_prove (L : Blks accts roles w s) {r d tip fee dp help} (h : step EE w (.prove r d tip fee dp help) = some v)
    (bn : ∀ u a e ok, v.ev = .prove u r fee tip a e help ok :: w.ev → ∀ y ∈ (s.t.plan r).q.acts, y.spend = true → s.t.born a y.n ≠ []) : ∃ e, v.ev = e :: w.ev ∧ Vd g s e := by
  simp only [step] at h
  obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h
  replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
  generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
  have F : v.ev = .prove w.packs.length r fee tip a (tagEpoch _ na) help res.isSome :: w.ev := by
    cases res with
    | none => cases h; rfl
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h; rfl
  replace bn := bn _ _ _ _ F
  have key : why [((s.t.plan r).signed > 0, 1)] ((s.t.plan r).no :: CoreLeakView.provable g s r fee tip a :: help.map fun u => (s.t.pack u).2) = 0 ↔
      res.isSome = true := by
    simp only [why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff, or_false,
      decide_eq_true_eq, List.forall_mem_map]
    subst hr
    refine ⟨fun ⟨sg, no, pz, hp⟩ => ?_, fun e => ?_⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 fun e => c.sim.p.no r e no
      have q := (c.sim.p.yes r x hx).st.2.2.2.1.1 sg
      obtain ⟨hs, hh⟩ := Option.isSome_iff_exists.1 (mapM_isSome (g := w.pack?) fun u m =>
        Option.isSome_iff_ne_none.2 fun e => c.sim.k.no u e (hp u m))
      obtain ⟨k, st, pv, run⟩ := c.proves L ⟨hx, (c.sig hx q []).1⟩ t p pz
      obtain ⟨tb, rs, re⟩ := run ((diskOf w x.p d).2 ++ hs.flatMap (·.tab)) _
        (c.sig hx q (hs.flatMap fun k => ((cD lt P two Kc).claims k.pack).2.filter w.log.contains)).2
      obtain ⟨cl, re⟩ := Option.isSome_iff_exists.1 re
      exact Option.isSome_iff_exists.2 ⟨_, bind_in (Option.filter_eq_some_iff.2 ⟨hx, q⟩) (bind_in hh
        (bind_in (Option.map_eq_some_iff.2 ⟨_, pv, rfl⟩) (bind_in rs (bind_in re rfl))))⟩
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e
      obtain ⟨x, hx, e⟩ := bind_some e; obtain ⟨hs, hh, e⟩ := bind_some e; obtain ⟨_, pv, _⟩ := bind_some e
      obtain ⟨hx, q⟩ := Option.filter_eq_some_iff.1 hx
      obtain ⟨_, pv, _⟩ := Option.map_eq_some_iff.1 pv
      have m := (c.sim.p.yes r x hx).st
      exact ⟨m.2.2.2.1.2 q, m.1, c.of_prove L ⟨hx, (c.sig hx q []).1⟩ t p bn pv, fun u mu =>
        let ⟨k, _, e⟩ := all2_l (all2_mapM hh) u mu; c.zero e⟩
  exact ⟨_, F, fun _ e => by cases e; exact congrArg (fun b => some (some b)) (Bool.eq_iff_iff.2 (beq_iff_eq.trans key))⟩
theorem fits_iff {n vs ks cs} (A : All2 (fun u k => w.pack? u = some k ∧ (s.t.pack u).1.own = []) vs ks) {b : Blk Term} (bp : b ⊆ ks.map (·.pack)) :
    (∃ tb st, LedgerRules.Fits EE w n b (ks.flatMap (·.tab)) tb st cs (ks.flatMap (·.oks))) ↔
    (∃ st, apply oo P HH n.st b = .ok st) ∧ extOk w n (heads (c := cD lt P two Kc) b) = true := by
  refine ⟨fun ⟨_, _, ⟨_, _, a, _⟩, x, _⟩ => let ⟨z, e, _⟩ := Option.map_eq_some_iff.1 a; ⟨⟨z, Key.ok_of e⟩, x⟩, fun ⟨⟨st, a⟩, x⟩ => ?_⟩
  obtain ⟨tb, r⟩ := restrict_of (tab := ks.flatMap (·.tab)) (fs := b.flatMap (Pack.facts oo P)) fun f m => by
    obtain ⟨_, mk, m⟩ := List.mem_flatMap.1 m
    obtain ⟨k, mk', rfl⟩ := List.mem_map.1 (bp mk)
    obtain ⟨_, _, e⟩ := all2_r A k mk'
    obtain ⟨y, _, my⟩ := (c.inv.pack k (pack?_mem e.1)).cov.look m
    exact look_of_mem (List.mem_flatMap.2 ⟨k, mk', my⟩)
  refine ⟨tb, st, ⟨_, [], congrArg (Option.map _) (congrArg Except.toOption a), r, nofun⟩, x, List.all_eq_true.2 fun y m => ?_⟩
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
  obtain ⟨_, mk, mz⟩ := List.mem_flatten.1 mz
  obtain ⟨k, mk', rfl⟩ := List.mem_map.1 (bp mk)
  obtain ⟨_, _, e⟩ := all2_r A k mk'
  exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 (List.all_eq_true.1 (c.sim.k.yes _ k e.1 e.2).2.2 _ (List.mem_map_of_mem mz))).imp_right
    fun q => List.contains_iff_mem.2 (List.mem_flatMap.2 ⟨k, mk', List.contains_iff_mem.1 q⟩))
theorem win_iff {tip : Nat} {n L} {b : Blk Term} (t : w.nodes[tip]? = some n) (h : BG (FM w s) L b.flatten)
    (f : ∀ q ∈ (b.view oo P).pairs, P.fit two n.chain.length q) : (∃ hs, (HH).step oo n.st.hs n.chain.length (b.view oo P) = .ok hs) ↔
    (∀ y ∈ (b.view oo P).pairs, ∀ d ∈ dated y, d.2 ∉ ChainCircuits.setOf P two (DeliverySim.ar n).views d.1) ∧
    ((L.map (·.1)).flatMap CoreLeakView.words).Pairwise fun a b => ¬Clash two (n.chain.length / P.E) a b := by
  obtain ⟨_, N, _⟩ := c.sim.k.node tip n t
  have I := PrunedWindows.run_inv oo two c.d.ok (c.node t).1.spec.run c.dl.lag
  rw [← N.len.2.1] at f ⊢
  have st := fun z => PrunedWindows.step_winOf oo two c.d.ok (PrunedWindows.allFit_snoc two I.fit f) f (s' := z) c.dl.lag
  rw [N.st.1, I.st]
  refine (exists_congr st).trans ?_
  simp only [exists_eq_left, no_clash]
  exact and_congr_right' (bg_pair (S' := fun a b => ¬Clash two _ a b) (words_bg c h) (fun h k => h k.symm) fun _ _ _ _ a b => not_congr (clash_iff c a b)).symm
section
variable (hb : ClsInj w s)
include hb
omit c in
theorem one_iff (_ : Cw accts roles g w s τ G) {l k} (h : PM w s l k) (r : ∀ y ∈ l, Ix g s y) : CoreLeakView.oneAnc l = true ↔ Pack.one k = true := by
  rw [one_all, CoreLeakView.oneAnc, head_all (f := fun y : Form × Nat => y.2)]
  exact bg_all h fun _ x _ ⟨_, _, _, _, _, _, _, a⟩ => bg_all h fun _ y _ ⟨_, _, _, _, _, _, _, b⟩ =>
    ⟨fun e => Option.some.inj (a.symm.trans (e ▸ b)), fun e => (r _ x).2.symm.trans ((hb _ _ _ a (e ▸ b)).trans (r _ y).2)⟩
theorem known_iff {tip : Nat} {n y e} (t : w.nodes[tip]? = some n) (h : FM w s y e) (r : Ix g s y) :
    ((s.t.chain tip).any (·.cls = y.2)) = true ↔ ∃ an, (DeliverySim.ar n).ancs[e.2.1]? = some an ∧ an.word oo P = e.2.2 := by
  obtain ⟨_, _, _, _, _, _, _, a⟩ := h
  obtain ⟨p, N, _⟩ := c.sim.k.node tip n t
  simp only [Tab.chain, p, List.any_eq_true, List.mem_map, List.mem_reverse, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨u, m, rfl⟩, q⟩
    obtain ⟨d, m⟩ := List.getElem?_of_mem m
    obtain ⟨l, k⟩ := N.up d u m
    rw [← (rep c.sim.k hb l).1, show CoreLeakView.cls s u = y.2 from q, a] at k
    obtain ⟨an, k, q⟩ := Option.map_eq_some_iff.1 k.symm
    exact ⟨an, by rw [← q]; exact k, by rw [← q]⟩
  · rintro ⟨an, k, q⟩
    have := (List.getElem?_eq_some_iff.1 k).1; have := N.len
    have m := List.getElem?_eq_getElem (l := n.path) (i := n.chain.length - e.2.1) (by omega)
    obtain ⟨l, u⟩ := N.up _ _ m
    rw [show n.chain.length - (n.chain.length - e.2.1) = e.2.1 by omega, k, Option.map_some, q] at u
    exact ⟨_, ⟨_, List.mem_of_getElem? m, rfl⟩, (hb _ _ _ u a).trans r.2⟩
end
variable (L : BlkFresh accts roles w s)
include L
theorem ext_iff {tip : Nat} {n l} {b : Blk Term} (t : w.nodes[tip]? = some n) (h : BG (FM w s) l b.flatten) (ok : ∀ y ∈ l, coinOk s w.ev tip y.1 = true) :
    extOk w n (heads (c := cD lt P two Kc) b) = true ↔
    ((((s.t.chain tip).flatMap (·.fs) ++ l.map (·.1)).map (·.p.ext.coin)).filter (· > 0)).Nodup ∧
    ∀ y ∈ l, (y.1.p.ext.till = 0 ∨ n.chain.length ≤ y.1.p.ext.till) ∧ (y.1.p.ext.coin > 0 ∨ y.1.p.pub + y.1.fee ≥ 0) := by
  obtain ⟨ls, W⟩ := c.inv.node tip n t
  obtain ⟨Z, pl, H, ex, bg, _⟩ := c.cok2 L t
  have co : BG (fun (f : Form) (y : Head Term) => f.p.ext.coin = y.ext.coin) (l.map (·.1)) (heads (c := cD lt P two Kc) b) := by
    rw [heads_eq]; exact h.map fun _ _ r => (form_ok c r).2.2.1.2.1.symm
  have fs : (s.t.chain tip).flatMap (·.fs) = ((s.t.chain tip).flatMap fun k => k.fs.map (k.ep, ·)).map (·.2) := by simp [List.map_flatMap, Function.comp_def]
  have n1 : ((((s.t.chain tip).flatMap (·.fs)).map (·.p.ext.coin)).filter (· > 0)).Nodup := by
    rw [fs, List.map_map]
    refine List.pairwise_filter.2 (List.pairwise_map.2 (bg_pw (S' := fun y z => y.b.coin ≠ 0 → z.b.coin ≠ 0 → y.b.coin ≠ z.b.coin) bg
      (fun a u v e => a v u e.symm) ((H []).coins.imp fun a u _ => a u) fun _ _ _ _ a a' k u v => ?_))
    have := a.2.2.coin; have := a'.2.2.coin; simp only [Function.comp, decide_eq_true_eq] at *; omega
  have nd := W.coins_nodup
  rw [List.filter_congr (q := fun x => decide (x > 0)) fun x _ => by simp [Nat.pos_iff_ne_zero]] at nd
  replace nd : (((n.exec.map (·.head)).map (·.ext.coin)).filter (· > 0)).Nodup := by rw [List.map_map]; exact nd
  refine (ext_gen nd ?_).trans (and_congr ?_ ?_)
  · rw [heads_eq, List.forall_mem_map]; exact fun e m => let ⟨_, _, r⟩ := h.r e m; (form_ok c r).2.2.2
  · rw [List.map_append, ← (((bg_map co fun _ _ => id).append_left _).filter _).nodup_iff, coins_iff nd, coins_iff n1, fs, ex]
    simp only [List.forall_mem_map]
    refine forall_congr' fun y => imp_congr_right fun my => imp_congr_right fun nz => and_congr_left' (not_congr ?_)
    simp only [List.map_map, List.mem_map, Function.comp]
    refine ⟨fun ⟨z, mz, e⟩ => ?_, fun ⟨k, mf, e⟩ => let ⟨z, mz, r⟩ := bg.l k mf; ⟨z, mz, (r.2.2.coin.resolve_right fun q => nz (e ▸ q.1)).symm.trans e⟩⟩
    obtain ⟨k, mk, r⟩ := bg.r z mz
    refine ⟨k, mk, (r.2.2.coin.resolve_right fun ⟨_, q, u⟩ => ?_).trans e⟩
    have o := ok y my; rw [show z.b.coin = _ from e] at u
    simp only [coinOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at o
    obtain ⟨j, mj, mk⟩ := List.mem_flatMap.1 mk; obtain ⟨f, mf, rfl⟩ := List.mem_map.1 mk
    rcases o with (o | o) | o
    · exact nz o
    · have := o j mj f mf; dsimp only at q; omega
    · exact u.elim (by omega) fun u => by simpa using o.2 _ u
  · rw [heads_eq, List.forall_mem_map]
    refine (bg_all h fun y _ e r => ?_).symm
    obtain ⟨_, _, ⟨a, b, d⟩, _⟩ := form_ok c r
    rw [← a, ← b, ← d, ← (c.body r).num.2.1]; rfl
variable (hb : ClsInj w s)
include hb
theorem minable_iff {tip n ls} {b : Blk Term} (t : w.nodes[tip]? = some n) (A : BG (PM w s) ls b)
    (ix : ∀ y ∈ ls.flatten, Ix g s y)
    (src : ∀ e ∈ b.flatten, ∃ k, some k ∈ w.packs ∧ e ∈ ents k) (co : ∀ y ∈ ls.flatten, coinOk s w.ev tip y.1 = true) :
    CoreLeakView.minable g s tip ls = 0 ↔ (∃ st, apply oo P HH n.st b = .ok st) ∧ extOk w n (heads (c := cD lt P two Kc) b) = true := by
  have h := pm_flat A
  obtain ⟨AO, _, ht, rm⟩ := c.node t
  obtain ⟨_, N, _⟩ := c.sim.k.node tip n t
  have sp := AO.spec; rw [← N.st.1] at sp
  have ex : ∀ x, g.exp x = (HH).exp x := fun x => by
    show _ = P.exp two x; simp only [CoreLeakView.Dial.exp, Par.exp, c.dl.ep.1, c.dl.ep.2.2.1, c.dl.ep.2.2.2.1]
  have rl : ((ls.flatten.map (·.1)).map (·.p.acts.length + 1)).sum = (b.leaves ++ []).length := by
    rw [List.append_nil, Blk.leaves, List.length_flatMap, List.map_map]
    exact (bg_map h fun _ _ r => (form_ok c r).2.1.1).sum_nat
  have one := bg_all A fun l p _ r => c.one_iff hb r fun y m => ix y (List.mem_flatten.2 ⟨l, p, m⟩)
  have ix' : ∀ y ∈ ls.flatten, ∀ e, FM w s y e → e.1.x.toNat ≤ P.x e.2.1 := fun y m e r => by
    rw [(c.body r).num.1, ← c.x_eq]
    obtain ⟨_, _, _, _, _, _, _, a⟩ := r
    obtain ⟨k, p, q⟩ := Option.bind_eq_some_iff.1 a
    obtain ⟨_, _, q⟩ := Option.map_eq_some_iff.1 q
    rw [← q, ← (c.node p).2.2.1]; exact (ix y m).1
  simp only [CoreLeakView.minable, why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff,
    or_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, fold_win, nodup_iff, ht, c.dl.ep.1, c.dl.ep.2.2.2.1,
    c.dl.cap.1, c.dl.cap.2.1, c.dl.cap.2.2.2.2.2, true_and, ex, rl, one, List.forall_mem_map, c.ext_iff L t h co,
    sp.apply_iff c.d.ok c.law.toSound, N.len.2.1]
  constructor
  · rintro ⟨a, o, wn, k, x⟩
    have ft : ∀ y ∈ ls.flatten, ∀ e, FM w s y e → ∀ z : Term × Term, P.fit two n.chain.length (e.1.x.toNat, z) := fun y m e r _ =>
      let ⟨_, u, _⟩ := (c.known_iff hb t r (ix y m)).1 (k y m).2
      ⟨Nat.le_trans (ix' y m e r) (P.x_mono (N.len.2.1 ▸ sp.anc.le u)), (c.body r).num.1 ▸ (k y m).1⟩
    have bo : ∀ e ∈ b.flatten, BodyOk oo P HH (DeliverySim.ar n).ancs n.chain.length e := fun e me => by
      obtain ⟨y, my, r⟩ := h.r e me
      obtain ⟨⟨f1, f2, f3, f4⟩, _, ⟨_, _, f5⟩, _⟩ := form_ok c r
      exact ⟨f1, body_nodup c r ((c.body r).num.1 ▸ PrunedWindows.fit_idx two c.d.ok (ft y my e r (e.2.2, e.2.2)))
        ((List.pairwise_flatMap.1 wn.2).1 _ (List.mem_map_of_mem my)), f2, f3, (f5 ▸ (x.2 y my).1).imp_left fun z => UInt64.toNat_inj.1 z,
        ix' y my e r, (c.known_iff hb t r (ix y my)).1 (k y my).2, (c.body r).num.1 ▸ (k y my).1, f4⟩
    obtain ⟨hs, st⟩ := (c.win_iff t h fun q m => by
      obtain ⟨e, me, u, _⟩ := mem_view.1 m
      obtain ⟨y, my, r⟩ := h.r e me
      exact (u ▸ ft y my e r q.2 :)).2 ⟨fun q m d md z => by
        obtain ⟨e, me, u, mq⟩ := mem_view.1 m; obtain ⟨y, my, r⟩ := h.r e me; obtain ⟨p, mp, ep⟩ := src e me
        rcases c.old_back L t r mp ep (bo e me) mq (by rw [← u]; exact md) z with ⟨j, mj, i, mi, old⟩ | ⟨nz, j, mj, ej⟩
        · exact wn.1 j (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem my, mj⟩) i mi old
        · exact ((extOk_head ((c.ext_iff L t h co).2 x) (heads_eq b ▸ List.mem_map_of_mem me)).2.2.1 nz).1 j mj ej, wn.2⟩
    exact ⟨⟨_, ⟨a.1, a.2, o⟩, bo, hs, st, rfl⟩, x⟩
  · rintro ⟨⟨_, ⟨a1, a2, o⟩, k, hs, st, _⟩, x⟩
    rw [← N.len.2.1] at k
    have wn := (c.win_iff t h (N.len.2.1 ▸ (fits_of c.d.ok sp.anc (N.len.2.1 ▸ a1) a2 k).2.2)).1 ⟨hs, st⟩
    refine ⟨⟨a1, a2⟩, o, ⟨fun y my d md old => ?_, wn.2⟩, fun y my => ?_, x⟩
    · obtain ⟨q, mq, r⟩ := (words_bg c h).l y my; obtain ⟨d', md', u⟩ := all2_l (dated_rel r) d md
      exact wn.1 q mq d' md' (c.old_fwd L t u old)
    obtain ⟨e, me, r⟩ := h.l y my
    exact ⟨(c.body r).num.1 ▸ N.len.2.1 ▸ (k e me).age, (c.known_iff hb t r (ix y my)).2 (k e me).known⟩
theorem v_mine {tip vs} (ix : ∀ u, (s.t.pack u).1.own = [] → (s.t.pack u).2 = 0 → ∀ y ∈ CoreLeakView.ents s u, Ix g s y)
    (co : ∀ u ∈ vs, ∀ y ∈ CoreLeakView.ents s u, coinOk s w.ev tip y.1 = true) (h : step EE w (.mine tip vs) = some v) : ∃ e, v.ev = e :: w.ev ∧ Vd g s e := by
  have S := c.sim.k
  have vd : ∀ b ep fm ok, ((∀ u ∈ vs, (s.t.pack u).1.own = []) → (why [] (CoreLeakView.minable g s tip (vs.map (CoreLeakView.ents s)) :: vs.map fun u => (s.t.pack u).2) = 0 ↔ ok = true)) →
      Vd g s (.block b tip ep vs fm true ok) := fun b ep fm ok k => vd_of rfl (put?_ok ..) (by
    rw [beq_iff_eq]; split
    · next pu => exact k (by simpa using pu)
    · cases ok <;> simp [why])
  have h0 := h
  obtain ⟨n, t, h⟩ := bind_some h
  obtain ⟨_, mx, h⟩ := bind_some h
  split at h
  · cases h
    refine ⟨_, rfl, vd _ _ _ _ fun _ => ⟨fun z => ?_, nofun⟩⟩
    obtain ⟨_, q⟩ := Mine.mapM_of (f := w.pack?) (l := vs) fun u m => Option.ne_none_iff_exists'.1 fun e =>
      S.no u e ((why_zero.1 z).2 _ (.tail _ (List.mem_map.2 ⟨u, m, rfl⟩)))
    cases q.symm.trans ‹_ = none›
  rename_i ks hk
  have bp : List.Perm ((cD lt P two Kc).mkBlk n.chain (ks.map (·.pack))) (ks.map (·.pack)) := List.mergeSort_perm ..
  have key := fun ow : ∀ u ∈ vs, (s.t.pack u).1.own = [] => have A := PostAnswers.all2_and (all2_mapM hk) ow
    (c.minable_iff L hb t ⟨_, all2_map (all2_imp A fun _ _ e => (S.yes _ _ e.1 e.2).2.1.2.2.2.2), bp.symm⟩ (fun y m => by
      obtain ⟨_, ml, m⟩ := List.mem_flatten.1 m; obtain ⟨u, mu, rfl⟩ := List.mem_map.1 ml; obtain ⟨k, _, e⟩ := all2_l A u mu
      exact ix u e.2 (c.zero e.1) y m) (fun y m => by
      obtain ⟨_, ml, m⟩ := List.mem_flatten.1 m; obtain ⟨k, mk, rfl⟩ := List.mem_map.1 (bp.subset ml); obtain ⟨_, _, e⟩ := all2_r A k mk
      exact ⟨k, pack?_mem e.1, m⟩) fun y m => by
      obtain ⟨_, ml, m⟩ := List.mem_flatten.1 m; obtain ⟨u, mu, rfl⟩ := List.mem_map.1 ml; exact co u mu y m).trans
    (c.fits_iff (cs := ks.flatMap fun k => ((cD lt P two Kc).claims k.pack).2) A bp.subset).symm
  rcases add_cases c.inv t hk (Option.some.inj ((step_mine t (LedgerRules.guard_some.1 mx) hk).symm.trans h0)) with ⟨nf, ep, rfl⟩ | ⟨tb, st, fm, f, ev, _⟩
  · exact ⟨_, rfl, vd _ _ _ _ fun ow => ⟨fun z => (nf ((key ow).1 ((why_zero.1 z).2 _ (.head _)))).elim, nofun⟩⟩
  · exact ⟨_, ev, vd _ _ _ _ fun ow => ⟨fun _ => rfl, fun _ => why_zero.2 ⟨nofun, List.forall_mem_cons.2 ⟨(key ow).2 ⟨tb, st, f⟩,
      List.forall_mem_map.2 fun u m => let ⟨_, _, e⟩ := all2_l (all2_mapM hk) u m; c.zero e⟩⟩⟩⟩
end Cw
end LedgerRules.Criterion.CoalitionObjects
