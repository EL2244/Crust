import LedgerRules.VerdictNames
/-! The moves nop, reveal, send, serve, ask, credit, plan, join and press. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc
def still : Ev → Bool | .block .. | .credit .. | .deliver .. | .prove .. | .agg .. | .absorb .. | .offer .. => false | _ => true
def FrPacks (s u : CoreLeakView.S) : Prop := (u.t.nodes = s.t.nodes ∧ u.t.credits = s.t.credits ∧ u.t.inbox = s.t.inbox) ∧ u.t.packs = s.t.packs ∧ u.anc = s.anc
theorem still_fr {e} (h : still e = true) : FrPacks s (CoreLeakView.lowerEv g s e) := by
  have p : ∀ (u : CoreLeakView.S) k x n e o, FrPacks s u → FrPacks s (CoreLeakView.put? u k x n e o) := fun u k x n e o h => by unfold CoreLeakView.put?; split <;> exact h
  cases e <;> cases h
  all_goals simp only [CoreLeakView.lowerEv]; (repeat' split) <;> first | exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ | exact p _ _ _ _ _ _ ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
theorem put?_ok (s : CoreLeakView.S) (k x n e o) : (CoreLeakView.put? s k x n e o).ok.head? = some o := by unfold CoreLeakView.put?; split <;> rfl
theorem vd_of {e k b} (o : okOf e = some b) (q : (CoreLeakView.lowerEv g s e).ok.head? = some (some k)) (i : k = true ↔ b = true) : Vd g s e :=
  fun _ u => by cases o.symm.trans u; rw [q, Bool.eq_iff_iff.2 i]
theorem all2_map_eq {α β γ} {R : α → β → Prop} {f : α → γ} {k : β → γ} {l m} (h : All2 R l m) (e : ∀ a b, R a b → f a = k b) : l.map f = m.map k := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [List.map_cons, List.map_cons, ih, e _ _ a]
theorem all2_mem {α β} {R : α → β → Prop} {l m} (h : All2 R l m) : All2 (fun a b => a ∈ l ∧ R a b) l m := by
  induction h with
  | nil => exact .nil
  | cons a _ ih => exact .cons ⟨.head _, a⟩ (all2_imp ih fun _ _ x => ⟨.tail _ x.1, x.2⟩)
theorem all2_nodup {α β γ δ} {R : α → β → Prop} {f : α → γ} {k : β → δ} {l m} (h : All2 R l m)
    (e : ∀ a b a' b', R a b → R a' b' → (f a = f a' ↔ k b = k b')) : (l.map f).Nodup ↔ (m.map k).Nodup := by
  induction h with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, ih, List.mem_map]
    exact and_congr_left' (not_congr ⟨fun ⟨x, p, q⟩ => let ⟨y, u, r⟩ := all2_l t x p; ⟨y, u, (e _ _ _ _ r a).1 q⟩,
      fun ⟨y, p, q⟩ => let ⟨x, u, r⟩ := all2_r t y p; ⟨x, u, (e _ _ _ _ r a).2 q⟩⟩)
/-- the ledger takes the request -/
def Takes (g : CoreLeakView.Dial) (s : CoreLeakView.S) (tip : Nat) (ins : List (Acct × NRef)) (vs : List Nat) (pub : Int) (cap : Nat) (ext : LedgerRules.Ext) : Prop :=
  let is := ins.map fun x => (CoreLeakView.ref s x.2).1
  (∀ x ∈ ins, s.t.credited tip x.1 (CoreLeakView.ref s x.2) = true) ∧ (is.Nodup ∧ ∀ k ∈ is, CoreLeakView.spent s tip k = false) ∧
  cap + vs.sum + pub = ((is.map (·.v)).sum : Nat) ∧ cap ≤ g.MAX ∧ pub.natAbs ≤ g.MAX ∧ (∀ x ∈ vs, x ≤ g.MAX) ∧
  0 < ins.length + vs.length ∧ ins.length + vs.length ≤ g.maxN ∧ (ext.coin ≠ 0 ∨ ins ≠ [])
namespace Cv
variable (c : Cv accts roles g w s τ G)
include c
theorem out {m e} (ev : v.ev = e :: w.ev) (st : still e = true) (vd : Vd g s e) (ob : Obey g w s v (CoreLeakView.lowerEv g s e) m)
    (a : v.nodes = w.nodes ∧ v.credits = w.credits ∧ v.inbox = w.inbox) : Out g w s τ m v :=
  ⟨e, ev, vd, fun _ => ⟨ob, fun _ x => c.l.frame x a (still_fr st).1 (by
    simpa only [CoreLeakView.ents, Tab.pack, (still_fr (g := g) (s := s) st).2.1, (still_fr (g := g) (s := s) st).2.2] using c.l.idx)⟩⟩
theorem nm_of {i m} (e : noteAt w i = some m) : NM w s (CoreLeakView.ref s i).1 m ∧ (CoreLeakView.ref s i).2 = true :=
  have r := (c.sim.p.ref i).trans (by rw [e]; rfl); ⟨⟨i, Prod.ext rfl r, e⟩, r⟩
theorem key_of {n m a} (h : NM w s n m) (ma : a ∈ accts) (e : m.pk = pkT a.1 a.2) : n.key = some a := by
  cases k : n.key with
  | none => exact absurd (beq_iff_eq.2 ((c.pk_T ..).trans e.symm)) (List.find?_eq_none.1 ((c.uq.key n m h).1.trans k) a ma)
  | some b => rw [Key.pk_inj (lt := lt) (P := {}) (a := b) (b := a) ((c.key_pk h k).2.symm.trans e)]
theorem accept_iff {a : Acct} {ch m dk bx} : ((cD lt P two Kc).accept (keys _ EE a.1) dk ch bx (a, m)).1 = true ↔ (m.pk = pkT a.1 a.2 ∧
    ∃ l ∈ (arch oo P HH ch).leaves, m.cm oo ∈ l) ∧ (arch oo P HH ch).live oo P HH (mkA lt P a m) = true := by
  show accept oo P HH _ (pak oo box (.seed a.1) a.2) m = true ↔ _
  simp only [accept, c.d.ok.on, Bool.false_or, Bool.and_eq_true, beq_iff_eq, c.pk_T, List.any_eq_true, List.contains_iff_mem]
/-- a credited note is keyed and born on the branch -/
theorem cred {tip : Nat} {n a k m} (hn : w.nodes[tip]? = some n) (q : NM w s k m) (h : LedgerRules.credited w n a m = true) :
    k.key = some a ∧ s.t.born tip k ≠ [] := by
  simp only [LedgerRules.credited, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨y, my, ⟨rfl, e⟩, p⟩ := h
  cases beq_iff_eq.1 e
  obtain ⟨ma, n', _, _, h', _, ac, _⟩ := c.inv.credit y my
  obtain ⟨⟨pk, l, ml, lf⟩, _⟩ := c.accept_iff.1 ac
  obtain ⟨ls, wc⟩ := c.inv.node tip n hn
  obtain ⟨ls', _, sf, wc', _⟩ := wc.anc p
  cases h'.symm.trans wc'.node
  rw [(c.node h').2.1.arch.2.2] at ml
  obtain ⟨b, mb, rfl⟩ := List.mem_map.1 ml
  refine ⟨c.key_of q ma pk, (c.born hn q).1.2 ⟨_, ?_, lf⟩⟩
  rw [(c.node hn).2.1.arch.2.2]
  have : n'.chain <:+ n.chain := by rw [wc.chain_eq, wc'.chain_eq]; exact sf.map _
  exact List.mem_map_of_mem (List.mem_reverse.2 (this.subset (List.mem_reverse.1 mb)))

theorem v_nop (h : step EE w .nop = some v) : Out g w s τ .nop v := by
  cases h; exact c.out rfl rfl nofun trivial ⟨rfl, rfl, rfl⟩
theorem v_reveal {x} (h : step EE w (.reveal x) = some v) : Out g w s τ (.reveal x) v := by
  replace h := (ite_none h).2
  cases x <;> cases h <;> (try split) <;> exact c.out rfl rfl nofun trivial ⟨rfl, rfl, rfl⟩
theorem v_send {u rc} (h : step EE w (.send u rc) = some v) : Out g w s τ (.send u rc) v := by
  simp only [step] at h
  (repeat' split at h) <;> cases h <;> exact c.out rfl rfl nofun trivial ⟨rfl, rfl, rfl⟩
theorem v_serve {a d tip} (h : step EE w (.serve a d tip) = some v) : Out g w s τ (.serve a d tip) v := by
  replace h := bind_some h; obtain ⟨⟨p, q⟩, -, h⟩ := h
  replace h := bind_some h; obtain ⟨n, -, h⟩ := h
  cases h
  exact ⟨_, rfl, nofun, fun _ => ⟨trivial, fun _ x => c.l.frame x ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (idx_add (l := []) c.l (c.sim.k.len.2.1.trans c.sim.k.len.1.symm) nofun)⟩⟩
theorem v_ask {a i d tip pol rc} (h : step EE w (.ask a i d tip pol rc) = some v) : Out g w s τ (.ask a i d tip pol rc) v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, -, h⟩ := h
  cases h
  refine c.out rfl rfl (vd_of rfl (put?_ok ..) ?_) (fun n m t e k => (c.born t (c.nm_of e).1).2 (c.cred t (c.nm_of e).1 k).2) ⟨rfl, rfl, rfl⟩
  rw [c.credited hn]; cases Option.filter _ (noteAt w i) <;> rfl
theorem v_press {r rc} (h : step EE w (.press r rc) = some v) : Out g w s τ (.press r rc) v := by
  replace h := (ite_none h).2
  have k := fun b => (beq_iff_eq.trans (cl_iff c.sim.p r)).trans (c := b)
  split at h
  · cases h
    exact c.out rfl rfl (vd_of rfl (put?_ok ..) (k _ ⟨fun ⟨x, q⟩ => (nomatch (cl_filter.2 q).symm.trans ‹_ = none›), nofun⟩)) trivial ⟨rfl, rfl, rfl⟩
  · have cl := cl_filter.1 ‹_›
    dsimp only at h
    split at h <;> cases h
    · obtain ⟨_, _, _, _, B, _⟩ := c.built cl
      exact nomatch (B.sign (chk := fun _ => SReq.plain) c.d.ok rfl).symm.trans (Option.map_eq_none_iff.1 ‹_›)
    · exact c.out rfl rfl (vd_of rfl (put?_ok ..) (k _ ⟨fun _ => rfl, fun _ => ⟨_, cl⟩⟩)) trivial ⟨rfl, rfl, rfl⟩
theorem v_join {r hon hos ord} (h : step EE w (.join r hon hos ord) = some v) : Out g w s τ (.join r hon hos ord) v := by
  replace h := bind_some h; obtain ⟨_, u, h⟩ := h
  have u := LedgerRules.guard_some.1 u
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at u
  have jo := u.1.1.2
  simp only [joinOk, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, List.contains_eq_mem,
    decide_eq_true_eq, beq_iff_eq, List.length_eq_zero_iff, List.isEmpty_iff] at jo
  obtain ⟨rfl, rfl⟩ := jo.1.1.2.resolve_left nofun
  dsimp only at h
  generalize hy : (w.plan? r >>= _ : Option (PlanRec (cD lt P two Kc))) = y at h
  generalize hw : List.foldl _ w _ = w1 at h
  obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { w with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ w
  cases h
  refine c.out rfl rfl (vd_of rfl rfl ?_) trivial ⟨rfl, rfl, rfl⟩
  subst hy
  cases hx : w.plan? r with
  | none => exact ⟨fun e => (c.sim.p.no r hx (beq_iff_eq.1 e)).elim, nofun⟩
  | some x =>
    refine ⟨fun _ => ?_, fun _ => beq_iff_eq.2 (c.sim.p.yes r x hx).st.1⟩
    obtain ⟨b, hb, rfl, po⟩ := c.inv.plan r x hx
    cases po.opn (Bool.eq_false_iff.2 fun cl => by
      obtain ⟨e, a, d⟩ := po.ev cl
      have := u.2 e a
      cases e <;> simp_all [Ev.joins])
    obtain ⟨_, _, _, _, _, pt⟩ := (c.inv.born b hb).made
    obtain ⟨d, a, _, _, jn⟩ := part_inv (E := EE) pt
    obtain ⟨l, cl⟩ := draft_close (Au := box) (low := fun _ => 0) c.d.ok a
    have ac : LedgerRules.acts w [b.r] = d.acts.length := (c.inv.born b hb).acts.trans l.symm
    obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (cl (if ord.isEmpty then List.range (LedgerRules.acts w [b.r]) else ord) (by
      split
      · rw [ac]
      · have : ord.length = d.acts.length := by rcases jo.1.1.1.2 with (a | a) | a <;> simp_all
        exact ((List.subperm_of_subset List.nodup_range fun j m => jo.1.1.1.1 j (this ▸ List.mem_range.1 m)).perm_of_length_le
          (by simp [this])).symm))
    show Option.isSome (Option.bind (Core.join _ b.x.plan [] _) _) = true
    rw [jn, e]; rfl
theorem v_credit {a i d tip} (h : step EE w (.credit a i d tip) = some v) : Out g w s τ (.credit a i d tip) v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  dsimp only at h
  generalize e : Prod.fst (Option.getD _ _) = ok at h
  have key : ((CoreLeakView.ref s i).2 && s.t.inbox.any (fun x => x.1 = a && x.2.1.id = (CoreLeakView.ref s i).1.id && (s.t.node tip).path.contains x.2.2) &&
      (CoreLeakView.ref s i).1.key = some a && s.t.born tip (CoreLeakView.ref s i).1 != [] && !CoreLeakView.spent s tip (CoreLeakView.ref s i).1) = ok ∧ (ok = true →
      ∃ m, NM w s (CoreLeakView.ref s i).1 m ∧ (noteAt w i).filter (fun m => (inboxAt w a.1 n).contains (a, m)) = some m) := by
    subst e
    cases q : noteAt w i with
    | none => rw [c.sim.p.ref i, q]; exact ⟨rfl, nofun⟩
    | some m =>
      obtain ⟨nm, r⟩ := c.nm_of q
      have bx : (s.t.inbox.any fun x => x.1 = a && x.2.1.id = (CoreLeakView.ref s i).1.id && (s.t.node tip).path.contains x.2.2) =
          (inboxAt w a.1 n).contains (a, m) := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_inboxAt, (c.sim.k.node tip n hn).1]
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, true_and]
        exact ⟨fun ⟨y, my, ⟨p, t⟩, u⟩ => let ⟨_, z, o⟩ := c.l.bx.1 y my; ⟨_, u, p ▸ (c.id_iff z nm).1 t ▸ o⟩,
          fun ⟨j, u, o⟩ => let ⟨_, z, my⟩ := c.l.bx.2 _ o; ⟨_, my, ⟨rfl, (c.id_iff z nm).2 rfl⟩, u⟩⟩
      rw [r, bx, Option.filter_some]
      cases b : (inboxAt w a.1 n).contains (a, m) with
      | false => exact ⟨rfl, nofun⟩
      | true =>
        obtain ⟨_, j, _, o⟩ := mem_inboxAt.1 (List.contains_iff_mem.1 b)
        refine ⟨Bool.eq_iff_iff.2 (Iff.trans ?_ c.accept_iff.symm), fun _ => ⟨m, nm, rfl⟩⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, true_and, (c.born hn nm).1]
        exact ⟨fun ⟨⟨k, l⟩, u⟩ => ⟨⟨(c.key_pk nm k).2, l⟩, by simpa [(c.spent hn nm k).1] using u⟩, fun ⟨⟨k, l⟩, u⟩ =>
          have k := c.key_of nm (c.inv.inbox _ o) k; ⟨⟨k, l⟩, by simpa [(c.spent hn nm k).1] using u⟩⟩
  have hs : ∃ z, CoreLeakView.lowerEv g s (.credit a i tip ok) =
      CoreLeakView.put (if ok then { s with t.credits := (a, (CoreLeakView.ref s i).1.id, tip) :: s.t.credits } else s) z .nil ok := by
    rw [← key.1]; exact ⟨_, rfl⟩
  obtain ⟨z, hs⟩ := hs
  cases ok <;> cases h <;> refine ⟨_, rfl, vd_of rfl (by rw [hs]; rfl) .rfl, fun _ => ⟨trivial, ?_⟩⟩ <;> rw [hs] <;> intro _ x
  · exact c.l.frame x ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ c.l.idx
  · obtain ⟨m, nm, q⟩ := key.2 rfl
    refine ⟨c.l.blk, ?_, c.l.bx, ⟨c.l.tw.1, c.l.tw.2, c.l.tw.3⟩, c.l.idx⟩
    rw [q]
    exact ⟨List.forall_mem_cons.2 ⟨⟨_, m, nm, rfl, .head _⟩, fun y my => let ⟨_, _, p, t, u⟩ := c.l.cr.1 y my; ⟨_, _, p, t, .tail _ u⟩⟩,
      List.forall_mem_cons.2 ⟨⟨_, nm, .head _⟩, fun y my => let ⟨_, p, u⟩ := c.l.cr.2 y my; ⟨_, p, .tail _ u⟩⟩⟩

omit c in
theorem cast_sum {α} (f : α → Nat) (l : List α) : (l.map fun y => (f y : Int)).sum = ((l.map f).sum : Nat) := by
  induction l <;> simp [*]
omit c in
/-- folding does not change the verdict -/
theorem fold_iff {α} (l : List α) (F : α → Bool) (v : α → Nat) (tot : Int) (cap M k : Nat) (a : (∃ y ∈ l, F y = true) → tot ≤ M ∧ (k = 0 → ∃ y ∈ l, F y = false))
    (e : cap + ((l.map v).sum : Nat) = tot) : (tot - ((l.filter (!F ·)).map fun y => (v y : Int)).sum ≤ M ∧ (∀ y ∈ l.filter (!F ·), v y ≤ M) ∧
      0 < k + (l.filter (!F ·)).length) ↔ (cap ≤ M ∧ (∀ y ∈ l, v y ≤ M) ∧ 0 < k + l.length) := by
  have le : ∀ l : List α, ∀ y ∈ l, v y ≤ (l.map v).sum := fun l => by induction l <;> simp; rename_i ih; exact fun a m => by have := ih a m; omega
  rw [cast_sum]
  by_cases z : ∃ y ∈ l, F y = true
  · obtain ⟨t, p⟩ := a z; obtain ⟨y, m, _⟩ := z; have := List.length_pos_of_mem m
    refine iff_of_true ⟨by omega, fun y m => by have := le l y (List.mem_filter.1 m).1; omega, Nat.pos_of_ne_zero fun q => ?_⟩
      ⟨by omega, fun y m => by have := le l y m; omega, by omega⟩
    obtain ⟨y, m, f⟩ := p (by omega); have := List.length_pos_of_mem ((List.mem_filter (p := (!F ·))).2 ⟨m, by simp [f]⟩); omega
  · rw [List.filter_eq_self.2 fun y m => by simpa using fun f => z ⟨y, m, f⟩]; exact and_congr_left fun _ => by omega
omit c in
theorem plan_no (r p tip ins) (outs : List (Option Acct × Nat × Nat)) (pub : Int) (cap chg memo len ext hk tape ok) :
    ∃ no, (CoreLeakView.lowerEv g s (.plan r p tip ins outs pub cap chg memo len ext hk tape ok)).ok.head? = some (some (no == 0)) ∧
      (no = 0 ↔ Takes g s tip ins (outs.map (·.2.1)) pub cap ext) := by
  refine ⟨_, rfl, ?_⟩
  have z : (outs.zipIdx.map fun y => y.1.2.1) = outs.map (·.2.1) := zipIdx_fst (fun y : Option Acct × Nat × Nat => y.2.1) outs 0
  have fi := fold_iff outs.zipIdx (fun y => g.own && decide (PassiveNames.totK s ins pub ≤ g.MAX) && PassiveNames.toChg outs chg hk y.2 &&
    !(ins.isEmpty && (List.range outs.length).all (PassiveNames.toChg outs chg hk))) (·.1.2.1) (PassiveNames.totK s ins pub) cap g.MAX ins.length fun ⟨y, _, f⟩ => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_false, List.mem_range] at f
      refine ⟨f.1.1.2, fun k => ?_⟩; obtain ⟨j, l, t⟩ := f.2.resolve_left (by simp [List.length_eq_zero_iff.1 k])
      exact ⟨(outs[j], j), List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem l), by simp [t]⟩
  rw [← List.forall_mem_map (f := fun y : (Option Acct × Nat × Nat) × Nat => y.1.2.1) (l := outs.zipIdx) (P := (· ≤ g.MAX)), z, List.length_zipIdx] at fi
  simp only [Takes, why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff, or_false, List.length_map]
  refine and_congr List.all_eq_true (and_congr (by simp only [Bool.and_eq_true, nodup_iff, List.all_eq_true, Bool.not_eq_true']) ?_)
  simp only [Bool.and_eq_true (_ && _), Bool.and_eq_true (decide _) (decide _), decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ← List.length_pos_iff, List.length_map, List.length_zipIdx, List.length_append, List.all_eq_true, List.forall_mem_map, List.map_map (l := List.filter _ _)]
  simp only [List.forall_mem_map] at fi
  exact ⟨fun ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ => let ⟨x, y, z⟩ := (fi a).1 ⟨b, d, e⟩; ⟨by omega, x, c, y, z, f, by omega⟩,
    fun ⟨a, b, c, d, e, f, g⟩ => let ⟨x, y, z⟩ := (fi (by unfold PassiveNames.totK; omega)).2 ⟨b, d, e⟩; ⟨⟨⟨⟨⟨⟨by omega, x⟩, c⟩, y⟩, z⟩, f⟩, by omega⟩⟩
theorem takes_iff {tip : Nat} {n p z is} {q : Req (Note Term) Term} (hn : w.nodes[tip]? = some n)
    (A : All2 (fun (x : Acct × NRef) (y : Acct × Note Term) => (x.1 = y.1 ∧ x.1.1 = p) ∧ NM w s (CoreLeakView.ref s x.2).1 y.2 ∧
      (CoreLeakView.ref s x.2).1.key = some x.1 ∧ s.t.credited tip x.1 (CoreLeakView.ref s x.2) = true) is q.ins)
    (cap : q.memo.length ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) : Takes g s tip is (q.outs.map (·.2.1)) q.pub q.cap q.ext ↔
      (draft oo P ((ar n).live oo P HH) (ksOf oo EE p) ((n.chain.length - 1) / P.E) q z).isSome = true := by
  have nd := all2_nodup (f := fun x => (CoreLeakView.ref s x.2).1) (k := (·.2.cm oo)) A fun _ _ _ _ a b =>
    (c.uq.nm _ _ _ _ a.2.1 b.2.1).trans ⟨fun e => e ▸ rfl, Key.cm_inj⟩
  have sv : sumV (q.ins.map (·.2)) = ((is.map fun x => (CoreLeakView.ref s x.2).1.v).sum : Nat) := by
    rw [sumV, List.map_map, all2_map_eq (k := (·.2.v.toNat)) A fun _ _ a => (c.val a.2.1).1]; exact cast_sum ..
  have so : sumO q.outs = ((q.outs.map (·.2.1)).sum : Nat) := cast_sum ..
  have lv : (∀ x ∈ is, CoreLeakView.spent s tip (CoreLeakView.ref s x.2).1 = false) ↔ ∀ y ∈ q.ins, (ar n).live oo P HH ((ksOf oo EE p y.1).mkk oo P y.2) = true :=
    ⟨fun f y m => by
      obtain ⟨x, u, ⟨e, rfl⟩, a, b, _⟩ := all2_r A y m
      have := f x u; rw [(c.spent hn a b).1] at this; rw [← e]; exact Bool.not_eq_false' _ ▸ this,
    fun f x m => by
      obtain ⟨y, u, ⟨e, rfl⟩, a, b, _⟩ := all2_l A x m
      have := f y u; rw [← e] at this; rw [(c.spent hn a b).1, Bool.not_eq_false']; exact this⟩
  have ln := all2_len A
  have fi := fold_iff q.outs (bFold P q) (·.2.1) (bTot q) q.cap P.MAX.toNat q.ins.length fun ⟨y, _, f⟩ => by
    simp only [bFold, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, List.all_eq_false] at f
    refine ⟨f.1.1.2, fun k => ?_⟩; obtain ⟨z, m, t⟩ := f.2.resolve_left (by simp [List.length_eq_zero_iff.1 k])
    exact ⟨z, m, by simp [bFold, t]⟩
  rw [bTot, sv] at fi
  have gr : (bGr oo P q).isSome = true ↔ q.ext.coin ≠ 0 ∨ 0 < q.ins.length := by
    unfold bGr bLeast; split <;> cases q.ins <;> simp [*]
  have := (c.node hn).2.2.2; have := Nat.pow_le_pow_right (n := 2) (by omega) c.d.ok.d.2
  have := Nat.div_le_self (n.chain.length - 1) P.E; have := c.dl.win
  have it : ∀ {α β} {b : Bool} {o : Option α} {f : α → β}, (if b then o.map f else none).isSome = true ↔ b = true ∧ o.isSome = true := by
    intro _ _ b o _; cases b <;> simp
  rw [draft_eq, it, gr]
  simp only [Takes, bGuard, bW, bN, bTot, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map,
    List.map_map, Function.comp_def, nd, lv, sv, so, c.dl.cap.2.2.1, c.dl.cap.2.2.2.1, ← List.length_pos_iff, ln,
    List.length_map, List.length_nil, Nat.add_zero, UInt64.size, UInt64.toNat_zero]
  exact ⟨fun ⟨_, ⟨a, b⟩, d, e, f, k, l, m, o⟩ => let ⟨x, y, z⟩ := (fi (by omega)).2 ⟨e, k, l⟩; ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, x⟩, f⟩, decide_eq_true z⟩, m⟩, y⟩, a⟩, b⟩, by omega⟩, by omega⟩, by omega⟩, cap.1⟩, o⟩,
    fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d, e⟩, f⟩, l⟩, m⟩, k⟩, a⟩, b⟩, _⟩, _⟩, _⟩, _⟩, o⟩ => let ⟨x, y, z⟩ := (fi d).1 ⟨e, k, of_decide_eq_true l⟩
      ⟨fun x u => let ⟨_, _, t⟩ := all2_l A x u; t.2.2.2, ⟨a, b⟩, by omega, x, f, y, z, m, o⟩⟩
theorem v_plan {p d tip q tape} (h : step EE w (.plan p d tip q tape) = some v) (cap : q.len ≤ 32768 ∧ q.ext.coin + q.ext.till < 2 ^ 32) :
    Out g w s τ (.plan p d tip q tape) v := by
  replace h := bind_some h; obtain ⟨n, hn, h⟩ := h
  replace h := bind_some h; obtain ⟨_, u, h⟩ := h
  replace h := bind_some h; obtain ⟨outs, ho, h⟩ := h
  replace h := bind_some h; obtain ⟨chg, -, h⟩ := h
  have own : ∀ x ∈ q.ins, x.1.1 = p := by simpa using (Bool.and_eq_true_iff.1 (LedgerRules.guard_some.1 u)).2
  have ov : outs.map (·.2.1) = q.outs.map (·.2.1) := by
    rw [← zipIdx_fst (·.2.1) q.outs 0]
    exact (all2_map_eq (all2_mapM ho) fun _ _ e => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e; rfl).symm
  have ol : outs.length = q.outs.length := by simpa using congrArg List.length ov
  dsimp only at h
  generalize List.eraseDups (w.hkeys ++ _) = hk at h
  generalize e : List.map _ (outs.zip q.outs) = os at h
  have ev : os.map (·.2.1) = outs.map (·.2.1) := by
    rw [← e, ov, List.map_map, ← List.map_snd_zip (l₁ := outs) (Nat.le_of_eq ol.symm), List.map_map, List.map_snd_zip (Nat.le_of_eq ol.symm)]; rfl
  have vd : ∀ {r k ks b}, (Takes g s tip q.ins (outs.map (·.2.1)) q.pub q.cap q.ext ↔ b = true) →
      Vd g s (.plan r p tip q.ins os q.pub q.cap k q.memo q.len q.ext ks tape b) :=
    fun a => let ⟨_, x, y⟩ := plan_no (g := g) (s := s) ..; vd_of rfl x (beq_iff_eq.trans (y.trans (ev ▸ a)))
  split at h
  · cases h
    rename_i hi
    refine c.out rfl rfl (vd ⟨fun a => ?_, nofun⟩) trivial ⟨rfl, rfl, rfl⟩
    have := mapM_isSome (g := fun x : Acct × NRef => ((noteAt w x.2).filter (LedgerRules.credited w n x.1)).map fun m => (x.1, m))
      fun x m => Option.isSome_map.trans ((c.credited hn).symm.trans (a.1 x m))
    exact nomatch (congrArg Option.isSome hi).symm.trans this
  rename_i ins hi
  have key := c.takes_iff (p := p) (z := Env.coin EE (if tape = 0 then w.t else tape - 1) 0)
    (q := ⟨ins, outs, q.pub, q.cap, chg, (List.range q.len).map (Env.memo EE (2 * q.memo)), q.ext⟩) hn
    (all2_imp (all2_mem (all2_mapM hi)) fun x y ⟨mx, e⟩ => by
      obtain ⟨m, a, rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨b, k⟩ := Option.filter_eq_some_iff.1 a
      exact ⟨⟨rfl, own x mx⟩, (c.nm_of b).1, (c.cred hn (c.nm_of b).1 k).1, (c.credited hn).trans (congrArg Option.isSome a)⟩)
    (by simpa using cap)
  split at h <;> rename_i hp
  · cases h
    refine c.out rfl rfl (vd ⟨fun a => ?_, nofun⟩) trivial ⟨rfl, rfl, rfl⟩
    obtain ⟨_, e, _⟩ := part_some (low := fun _ => 0) (dk := ()) (co := fun i => Env.coin EE _ (2 * i)) c.d.ok (key.1 a)
    exact nomatch hp.symm.trans e
  · generalize hw : List.foldl _ _ _ = w1 at h
    obtain ⟨ns, rfl⟩ : ∃ ns, w1 = { ({ w with hkeys := hk } : World _) with names := ns } := hw ▸ fold_names (fun w x => ⟨_, rfl⟩) _ _
    cases h
    obtain ⟨_, a, _⟩ := part_inv (E := EE) hp
    exact c.out rfl rfl (vd ⟨fun _ => rfl, fun _ => key.2 (Option.isSome_iff_exists.2 ⟨_, a⟩)⟩) trivial ⟨rfl, rfl, rfl⟩
end Cv
end LedgerRules.Priv.DeliverySim
