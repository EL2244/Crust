import DevicePrivacy.LedgerRules.ViewPlaces
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Invariants of runs without a stolen disk: words stay inside Q until an au place or a seed shows otherwise (Tidy);
    words, proofs, signatures of the coalition are those of its view (Read). -/
set_option linter.unusedSectionVars false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Criterion.AccountWord
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low ar} {E : Env W} {w v : World (coreQ o P Hs low ar)} {Q : W → Prop}
structure Dut (o : Ops W) (P : Par) (Hs : Hist) (E : Env W) (Q : W → Prop) : Prop extends Op o P Hs Q where
  knows : ∀ K x, (∀ k ∈ K, Q k) → E.knows K x = true → Q x
  memo : ∀ a b, Q (E.memo a b)
  nseed : ∀ k, Q (E.nseed k)
  key : ∀ x r j, Q (key o x r j)
  coin : ∀ a b, Q (E.coin a b)
variable (E Q) in
structure TidyP (x : PlanRec (coreQ o P Hs low ar)) : Prop where
  plan : QP Q x.plan
  outs : ∀ m, some m ∈ x.outs → (dNote m).Cl Q
  party : ∃ a ∈ E.accts, a.1 = x.p
  au : x.plan.au = box.au o x.plan.tmp ∧ Q x.plan.au ∨ x.plan.au = box.au o (E.seed x.p)
  dr : x.plan.dr.au = box.au o (E.seed x.p) ∨ x.plan.dr.acts = []
  shut : x.closed = true → x.plan.dr.au = x.plan.au
  sigs : ∀ s ∈ x.sigs, s.1 = box.au o (E.seed x.p) ∧ Q s.2
variable (E Q w) in
structure Tidy : Prop where
  K : ∀ x ∈ w.K, Q x
  plans : ∀ x, some x ∈ w.plans → TidyP E Q x
  packs : ∀ k, some k ∈ w.packs → (dPP k.pack).Cl Q
  got : ∀ m ∈ w.got, (dNote m).Cl Q
  inbox : ∀ y ∈ w.inbox, (dNote y.2.1).Cl Q
theorem cl_rl {l} {d : Doc W} (h : d.Cl Q) : (Doc.cons (rl l) d).Cl Q := cl_cons.2 ⟨cl_map.2 fun r _ => by cases r <;> exact nofun, h⟩
section
variable (D : Dut o P Hs E Q) (h : Tidy E w Q)
include D
theorem dev_sigs {p s d ss} (e : device (coreQ o P Hs low ar) E p s = some (d, ss)) : ∀ y ∈ ss, y.1 = box.au o (E.seed p) ∧ Q y.2 := fun y m => by
  obtain ⟨_, p, q⟩ := device_some e
  have := ((q _).1 m).1
  cases (ite_some p).2; split at this
  · cases List.mem_singleton.1 this; exact ⟨rfl, D.toOp.hash⟩
  · cases this
include h
theorem Tidy.can {d : Doc W} (a : can E w.K d = true) : d.Cl Q := fun x hx => D.knows _ x h.K (can_iff.1 a x hx)
theorem Tidy.made {y m} (a : m ∈ madeBy w y) : (dNote m).Cl Q :=
  let ⟨_, _, p, _, q⟩ := mem_madeBy.1 a; D.toOp.made (h.plans _ (mem_plans.2 ⟨_, p⟩)).plan _ m q
theorem Tidy.note {j m} (a : noteAt w j = some m) : (dNote m).Cl Q := by
  cases j with
  | out r i =>
    obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 a
    exact (h.plans _ (mem_plans.2 ⟨_, p⟩)).outs m (List.mem_of_getElem? (Option.join_eq_some_iff.1 q))
  | chg r f =>
    obtain ⟨x, p, q⟩ := Option.bind_eq_some_iff.1 a
    exact D.toOp.made (h.plans _ (mem_plans.2 ⟨_, p⟩)).plan f m (List.mem_append_right _ (List.mem_of_head? (ite_some q).2))
  | got k => exact h.got m (List.mem_of_getElem? a)
theorem Tidy.newPlan {x} (n : NewPlan E w x) : TidyP E Q x := by
  cases n with
  | born e pa i k me al op sg =>
    obtain ⟨pl, e0, e3⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨d, e1, e2⟩ := Option.bind_eq_some_iff.1 e0
    rw [(Prod.mk.inj e3).1] at e2
    have k : ∀ y ∈ x.req.chg :: x.req.outs.map (·.1), Q y := fun y m => by
      obtain ⟨z, a⟩ := k y m
      cases z <;> cases (ite_some a).2
      · exact D.toOp.hash
      · exact D.knows _ _ h.K (ite_some a).1
    obtain ⟨a, b⟩ := D.toOp.draft (fun _ => D.key ..) (fun y m => let ⟨_, q⟩ := i y m; h.note D q)
      (fun y m => k _ (.tail _ (List.mem_map_of_mem m))) (k _ (.head _)) (fun y m => let ⟨_, _, q⟩ := me y m; q ▸ D.memo ..) e1
    obtain ⟨c1, c2, c3⟩ := D.toOp.close a e2
    exact ⟨c1, fun m q => D.toOp.made c1 0 m (List.mem_append_left _ (align_mem (al ▸ q))), pa, c3.imp_right (·.1.trans b),
      .inl (c2.trans b), (fun e => nomatch op.symm.trans e), sg ▸ nofun⟩
  | join m e ou p sg =>
    have t := h.plans _ m
    obtain ⟨pl, e1, e2⟩ := Option.map_eq_some_iff.1 e
    have hd := cl_hd.1 t.plan.1.1
    obtain ⟨c1, _, c3⟩ := D.toOp.close (by exact ⟨cl_hd.2 ⟨hd.1, hd.2.1, (cl_hd.1 (cl_sreq t.plan.2.1).1).2.2⟩, t.plan.1.2⟩) e1
    refine ⟨e2 ▸ D.toOp.shut c1, fun m q => ?_, p ▸ t.party, ?_, .inr (e2 ▸ rfl), fun _ => e2 ▸ rfl, sg ▸ p ▸ t.sigs⟩
    · obtain ⟨z, a, b⟩ := List.mem_map.1 (ou ▸ q)
      obtain ⟨m', rfl, rfl⟩ := Option.map_eq_some_iff.1 b
      exact t.outs _ a
    · rw [← e2, p]; exact c3.imp_right fun k => k.1.trans (t.dr.resolve_right k.2)
  | press m e a b p cl =>
    have t := h.plans _ m
    exact ⟨a ▸ t.plan, b ▸ t.outs, p ▸ t.party, a ▸ p ▸ t.au, a ▸ p ▸ t.dr, a ▸ cl ▸ t.shut, p ▸ dev_sigs D e⟩
theorem Tidy.newPack {k} (n : NewPack E w k) : (dPP k).Cl Q := by
  cases n with
  | prove m e =>
    obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
    exact (Prod.mk.inj e2).1 ▸ cl_pp.2 ⟨(D.toOp.prove (h.plans _ m).plan (fun _ => D.key ..) e1).1, cl_leaf (D.coin ..) fun _ _ => D.toOp.hash⟩
  | agg m e =>
    obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
    exact (Prod.mk.inj e2).1 ▸ cl_pp.2 ⟨cl_pack.2 fun x hx =>
      cl_pack.1 (D.toOp.agg (List.forall_mem_map.2 (List.forall_mem_map.2 fun k q => (cl_pp.1 (h.packs k (m k q))).1)) e1) x (List.mem_mergeSort.1 hx),
      cl_pT (List.forall_mem_map.2 fun k q => (cl_pp.1 (h.packs k (m k q))).2)⟩
  | offer a => exact h.can D a
  | serve e => cases e
theorem Tidy.emit {d F S B} (e : Emit E w d F S B) (au : ∀ p, Au d (box.au o (E.seed p)) → Q (box.au o (E.seed p)))
    (sd : ∀ p ∈ B, Q (E.seed p)) : d.Cl Q := by
  have ow : ∀ {ns}, Owed w ns → (Doc.list [.bag (ns.map dNote)]).Cl Q := fun a =>
    cl_cons.2 ⟨cl_map.2 fun m q => let ⟨_, k⟩ := a m q; h.made D k, cl_nil⟩
  have rel : ∀ t, (relW E t).Cl Q := fun _ => cl_w.2 (D.memo ..)
  cases e with
  | nil => exact cl_nil | num => exact cl_n | no => exact cl_rl cl_n
  | press _ m => exact cl_rl (h.plans _ m).plan.2.1
  | pressN a => exact cl_cons.2 ⟨h.can D a, cl_n⟩
  | pressX a _ e => exact cl_cons.2 ⟨h.can D a, cl_sigs fun s m => let ⟨x, y⟩ := dev_sigs D e s m
      ⟨x ▸ au _ (x ▸ .sig (.pressX (mem_sigs.2 m))), y⟩⟩
  | job0 => exact cl_rl (cl_cons.2 ⟨cl_n, cl_nil⟩)
  | @job _ x _ _ _ m =>
    refine cl_rl (cl_cons.2 ⟨cl_dl.2 fun s hs => ?_, cl_nil⟩)
    have : ∀ {y : Option (Pack W × List (Stp W))}, s ∈ (y.map (·.2)).getD [] → ∃ z, y = some z ∧ s ∈ z.2 :=
      fun {y} q => by cases y; cases q; exact ⟨_, rfl, q⟩
    obtain ⟨z, e, hs⟩ := this hs
    split
    · exact (D.toOp.prove (h.plans _ m).plan (fun _ => D.key ..) e).2 _ _ _ hs
    · exact cl_nil
  | send _ _ m a => exact cl_rl (cl_cons.2 ⟨cl_n, cl_cons.2 ⟨rel _, cl_cons.2 ⟨h.packs _ m, ow a⟩⟩⟩)
  | ask => exact cl_rl (cl_dl.2 fun _ _ => cl_n)
  | answer a => exact cl_map.2 fun f m => h.can D (a f m)
  | refused _ a => exact cl_cons.2 ⟨cl_n, cl_cons.2 ⟨h.can D a, cl_nil⟩⟩
  | block _ r b _ a =>
    refine cl_cons.2 ⟨cl_n, cl_cons.2 ⟨cl_list.2 fun d m => let ⟨_, e⟩ := r d m; e ▸ rel _, cl_cons.2 ⟨?_, ow a⟩⟩⟩
    rcases b with b | ⟨_, ks, m, rfl⟩
    · exact h.can D b
    · exact cl_dl.2 fun x z => by
        obtain ⟨_, q0, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 z); obtain ⟨k, q, rfl⟩ := List.mem_map.1 q0; exact (cl_pp.1 (h.packs k (m k q))).1
  | offer _ a => exact cl_cons.2 ⟨rel _, h.can D a⟩
  | note a => exact a.elim (h.can D) fun ⟨_, a⟩ => h.note D a
  | pk => exact cl_w.2 D.toOp.hash
  | pak => exact cl_cons.2 ⟨cl_w.2 D.toOp.hash, cl_cons.2 ⟨cl_w.2 (D.key ..), cl_nil⟩⟩
  | host => exact cl_cons.2 ⟨cl_w.2 (au _ .host), cl_cons.2 ⟨cl_w.2 (D.key ..), cl_cons.2 ⟨cl_w.2 (D.key ..), cl_cons.2 ⟨cl_w.2 (D.key ..), cl_nil⟩⟩⟩⟩
  | seed _ a => exact cl_cons.2 ⟨cl_w.2 (sd _ (.head _)), cl_map.2 fun m q => let ⟨y, k, e⟩ := a m q; e ▸ h.inbox y k⟩
  | nseed => exact cl_w.2 (D.nseed _)
  | @plan _ x m cl =>
    have t := h.plans _ m
    have a : Q x.plan.au := t.au.elim (·.2) fun e => e ▸ au _ (e ▸ .plan)
    exact cl_cons.2 ⟨cl_n, cl_cons.2 ⟨t.plan.plan a (t.shut cl ▸ a), cl_cons.2 ⟨cl_sigs fun s m => let ⟨x, y⟩ := t.sigs s m
      ⟨x ▸ au _ (x ▸ .sig (.plan (mem_sigs.2 m))), y⟩, cl_nil⟩⟩⟩
omit h
theorem run_tidy {ms} (r : run E (World.start _) ms = some w) (nd : noDisk w.ev.reverse = true)
    (au : ∀ d ∈ w.view, ∀ p, Au d (box.au o (E.seed p)) → Q (box.au o (E.seed p))) (sd : ∀ p ∈ w.bad, Q (E.seed p)) : Tidy E w Q := by
  revert au sd
  refine run_tr (I := fun w => (∀ d ∈ w.view, ∀ p, Au d (box.au o (E.seed p)) → Q (box.au o (E.seed p))) →
    (∀ p ∈ w.bad, Q (E.seed p)) → Tidy E w Q) rfl ?_ nd inv_start (fun _ _ => ⟨nofun, nofun, nofun, nofun, nofun⟩) r
  rintro w G _ - i ⟨u, e, d, F, S, B, rfl, p, m⟩ au sd
  have h := i (fun d q => au d (.tail _ (p.view ▸ q))) fun x q => sd x (show x ∈ u.bad from p.bad ▸ List.mem_append_right _ q)
  exact ⟨fun x q => (mem_emit.1 q).elim (h.emit D m (au _ (.head _)) (fun x q => sd x (show x ∈ u.bad from p.bad ▸ List.mem_append_left _ q)) x)
      fun q => h.K x (p.K ▸ q), fun x q => (p.plans x q).elim (h.plans x) (h.newPlan D), fun x q => (p.packs x q).elim (h.packs x) (h.newPack D),
    fun x q => (p.got x q).elim (h.got x) (h.can D), fun x q => (p.inbox x q).elim (h.inbox x) fun k => k.elim (h.can D) fun ⟨_, k⟩ => h.made D k⟩
end

variable (E w) in
structure Read : Prop where
  K : ∀ x, x ∈ w.K ↔ ∃ d ∈ w.view, x ∈ d.words
  KF : ∀ f, f ∈ w.KF.map Prod.fst ↔ ∃ d ∈ w.view, ∃ y, Ent d (dEnt y) ∧ f ∈ y.1.facts o P y.2.2
  KS : ∀ s, s ∈ w.KS ↔ ∃ d ∈ w.view, Sig d s
  au : ∀ d ∈ w.view, ∀ a, Au d a → (∃ y ∈ E.accts, a = box.au o (E.seed y.1)) ∨ ∃ t ∈ d.words, a = box.au o t
  bad : ∀ p ∈ w.bad, E.seed p ∈ w.K
  heard : ∀ y ∈ w.heard, y.2 < w.asks.length
  tidy : Tidy E w fun _ => True
theorem run_read (hv : P.vt.on = false) {ms} (r : run E (World.start _) ms = some w) (nd : noDisk w.ev.reverse = true) : Read E w := by
  refine run_tr (I := Read E) rfl ?_ nd inv_start ⟨by simp [World.start], by simp [World.start], by simp [World.start], nofun, nofun, nofun,
    nofun, nofun, nofun, nofun, nofun⟩ r
  rintro w G _ j i ⟨u, e, d, F, S, B, rfl, p, m⟩
  have D : Dut o P Hs E fun _ => True := ⟨⟨by simp, by simp, by simp, by simp, hv⟩, by simp, by simp, by simp, by simp, by simp⟩
  have vw : (u.emit e d).view = d :: w.view := congrArg (d :: ·) p.view
  have k := m.kind
  refine ⟨fun x => ?_, fun f => ?_, fun s => ?_, vw ▸ List.forall_mem_cons.2 ⟨fun a q => ?_, i.au⟩, fun x q => mem_emit.2 ?_, p.heard i.heard,
    fun _ _ => trivial, fun x q => (p.plans x q).elim (i.tidy.plans x) (i.tidy.newPlan D), fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  · simp only [mem_emit, p.K, i.K, vw, List.mem_cons, exists_eq_or_imp]
  · rw [show (u.emit e d).KF = _ from p.KF]
    simp only [List.map_append, List.mem_append, i.KF, vw, List.mem_cons, exists_eq_or_imp]
    refine or_congr_left ?_
    rcases k with ⟨⟨a, _⟩, rfl, _⟩ | ⟨_, _, k, a, b⟩ | ⟨a, rfl, _⟩
    · exact ⟨nofun, fun ⟨_, q, _⟩ => absurd q (a _)⟩
    · rw [b.elim id fun ⟨x, q, e1, e2⟩ => e1 ▸ e2 ▸ (j.pack x q).cov.1]; simp only [a]; exact List.mem_flatMap
    · exact ⟨nofun, fun ⟨_, q, _⟩ => absurd q (a _)⟩
  · rw [show (u.emit e d).KS = _ from p.KS]
    simp only [List.mem_append, i.KS, vw, List.mem_cons, exists_eq_or_imp]
    refine or_congr_left ?_
    rcases k with ⟨⟨_, a⟩, _, rfl⟩ | ⟨a, rfl, _⟩ | ⟨_, _, a, _⟩
    · exact ⟨nofun, fun q => absurd (.sig q) (a _)⟩
    · exact ⟨nofun, fun q => absurd (.sig q) (a _)⟩
    · exact (a s).symm
  · rcases k with ⟨⟨_, n⟩, _⟩ | ⟨n, _⟩ | ⟨_, _, _, k⟩
    · exact absurd q (n _)
    · exact absurd q (n _)
    · refine (k a q).elim .inl fun ⟨x, mx, tm, k⟩ => ?_
      have t := i.tidy.plans x mx; obtain ⟨y, my, e⟩ := t.party
      rcases k with rfl | ⟨s, ms, rfl⟩
      · exact t.au.elim (fun k => .inr ⟨_, tm, k.1⟩) fun k => .inl ⟨y, my, e ▸ k⟩
      · exact .inl ⟨y, my, e ▸ (t.sigs s ms).1⟩
  · rcases List.mem_append.1 (p.bad ▸ (show x ∈ u.bad from q)) with q | q
    · cases m <;> cases q
      · exact .inl (.head _)
      · contradiction
    · exact .inr (p.K ▸ i.bad x q)
end DevicePrivacy.LedgerRules.Criterion
