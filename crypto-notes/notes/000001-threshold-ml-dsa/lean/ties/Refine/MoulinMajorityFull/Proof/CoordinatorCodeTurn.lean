import Refine.MoulinMajorityFull.Proof.CoordinatorCodeLand
open MoulinMajority
open _root_.Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {j : Party G} {ρ : Rels} {A : coordinator.Coordinator} {h : Session G} [X : MoulinMajority.Rust.Ext]

theorem take_ref (law : Courses X ρ) (e : CoordinatorIs ρ A h) {p} (hp : At h.t p j) (d : Slice U8) :
    Ref X.toTables (A.take p d) (h.take j (bytes d.val)) fun r z => CoordinatorIs ρ r.2 z.2 ∧ Onward h z.2 ∧ TookIs h.t r.1 r.2 z.1 := by
  unfold Coordinator.take Session.take
  rw [goes_on, bind_tc_ok]
  have fl := e.round
  cases u : A.round <;> cases u' : h.round <;> rw [u, u'] at fl <;> cases fl
  · simp only [plain, bind_tc_ok, uncurry_apply_pair]
    exact ref_pure ((spec_ok _).2 ⟨by rw [← u]; exact e, ⟨rfl, .inl rfl⟩, _, rfl⟩)
  rename_i F M fl
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  refine ref_code (round_take_spec e.group fl hp d) ?_
  rintro ⟨r, F'⟩ k
  simp only [uncurry_apply_pair] at k ⊢
  rcases q : M.take h.t j (bytes d.val) with _ | _ | ⟨x, M'⟩ <;> rw [q] at k
  · obtain ⟨rfl, rfl⟩ := k
    simp only [plain, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false]
    exact ref_pure ((spec_ok _).2 ⟨by rw [← u]; exact e, ⟨rfl, .inl rfl⟩, _, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := k
    simp only [plain, bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, if_false, is_batch e.group, if_true]
    refine ref_pure (spec_mono (note_spec (by rw [← u]; exact e) hp d) fun r k => ?_)
    cases q : h.note j (bytes d.val) <;> rw [q] at k
    · exact ⟨by rw [k.2, ← u]; exact e, ⟨rfl, .inl rfl⟩, _, k.1⟩
    · obtain ⟨a, b, ⟨y, z⟩ | ⟨y, z⟩⟩ := k <;> refine ⟨a, ⟨b.2, .inl b.1⟩, ?_⟩ <;> simp only [Option.getD_some, y]
      exacts [z, ⟨_, z⟩]
  obtain ⟨rfl, fl', ef⟩ := k
  have px : M.taken j = false ∧ M.b.parts h.t j (bytes d.val) = some x ∧
      M' = { M with got := Function.update M.got j (some x), taken := Function.update M.taken j true } := by
    unfold Coordinator.Round.take at q
    split_ifs at q with tk
    obtain ⟨y, a, b⟩ := Option.map_eq_some_iff.1 (Option.some.inj q)
    cases b; exact ⟨by simpa using tk, a, rfl⟩
  simp only [plain, bind_tc_ok, uncurry_apply_pair, if_true]
  have lg : Ref X.toTables (match A.log with
      | none => ok (none, F')
      | some log => do
        let a ← replay.untagged (alloc.vec.Vec.deref F'.fields) A.quorum.val p d
        let log1 ← replay.Log.impl.sent log p a
        ok (some log1, F')) (h.log.mapM fun L => L.note j <$> compute (longHash (untagged x))) fun y z => y.2 = F' ∧
        Option.Rel (LogIs A.quorum.val h.t) y.1 z ∧ (∀ L ∈ z, L.sent.length = h.opened ∧ L.commons.length + 1 = h.opened) ∧
        (h.t.slots ≠ 0 → ∀ L ∈ y.1, L.fields = F.fields) := by
    have r := e.log; have ls := e.logs; have bg := e.begun (by simp [u']); have fs := e.fields
    generalize A.log = v, h.log = v' at r ls fs
    cases r with
    | none => exact ref_pure ((spec_ok _).2 ⟨rfl, .none, nofun, fun _ _ m => nomatch m⟩)
    | @some a L r =>
      have s := ls L rfl
      rw [Option.mapM_some, map_eq_pure_bind, map_eq_pure_bind, LawfulMonad.bind_assoc]
      refine ref_compute (computes_longHash _) ?_
      rw [pure_bind]
      refine ref_pure (spec_bind (ef ▸ untagged_spec e.group fl hp d px.2.1) fun y ey => ?_)
      refine spec_bind (log_sent_spec r (by intro z; simp [z] at s; omega) hp y) fun a' r' => (spec_ok _).2 ⟨rfl, .some (ey ▸ r'.1), ?_, fun z L m => by cases m; exact r'.2.trans (fs z a rfl F u)⟩
      rintro _ ⟨⟩; exact ⟨by simpa [Log.note] using s.1, s.2.2 (by simp [u'])⟩
  obtain ⟨sd, esd, hsd⟩ := spec_imp_exists (round_sends_spec e.group fl' hp)
  subst hsd
  rw [esd, bind_tc_ok]
  refine ref_bind (R := fun (y : Option coordinator.Round × Option replay.Log × coordinator.Round) z => y.1 = none ∧ y.2.2 = F' ∧
      Option.Rel (LogIs A.quorum.val h.t) y.2.1 z ∧ (∀ L ∈ z, L.sent.length = h.opened ∧ L.commons.length + 1 = h.opened) ∧
      (h.t.slots ≠ 0 → ∀ L ∈ y.2.1, L.fields = F.fields)) ?_ ?_
  · by_cases aw : M'.b.Awaits h.t j
    · rw [if_pos (decide_eq_true aw), if_pos aw, ← bind_pure (h.log.mapM _)]
      refine ref_bind lg ?_
      rintro ⟨o, F₂⟩ z k
      exact ref_pure ((spec_ok _).2 ⟨rfl, k⟩)
    · rw [if_neg (by simpa using aw), if_neg aw]
      exact ref_pure ((spec_ok _).2 ⟨rfl, rfl, e.log, fun L m => ⟨(e.logs L m).1, (e.logs L m).2.2 (by simp [u'])⟩, fun z L m => e.fields z L m F u⟩)
  rintro ⟨_, o, F₂⟩ z ⟨rfl, rfl, ho, ls, fs⟩
  simp only [bind_tc_ok, uncurry_apply_pair]
  have e' : CoordinatorIs ρ { A with round := some F₂, log := o } { h with log := z, round := some M' } :=
    ⟨e.group, e.whole, e.steps, .some fl', e.done, e.ready, e.last, e.opened, ho, e.inquiry, e.found, e.noted, e.failed, e.parties, e.small, e.silent, e.fresh,
      fun _ => e.begun (by simp [u']), by
        rintro _ ⟨⟩ lv
        obtain ⟨wd, bn, g⟩ := e.open' M u' lv
        rw [px.2.2]
        refine ⟨wd, bn, fun i m tk => ?_⟩
        by_cases c : i = j
        · simp [c]
        · simpa [c] using g i m (by simpa [c] using tk), fun L m => by have := ls L m; simp; omega,
      fun z L m F' m' => by cases m'; exact (fs z L m).trans ef.symm⟩
  refine ref_code (whole_spec fl') ?_
  rintro _ rfl
  by_cases wh : M'.owing h.t = []
  · simp only [wh, decide_true, if_true]
    intro l b rn cl
    refine spec_bind (land_ref law (A := { A with round := none, log := o }) (h := { h with log := z, round := none }) e' rfl rfl wh l b rn cl) ?_
    rintro ⟨r, A'⟩ k
    cases r <;> simp only [plain, bind_tc_ok, uncurry_apply_pair] <;> exact (spec_ok _).2 k
  · simp only [wh, decide_false, if_false, Bool.false_eq_true]
    exact ref_pure ((spec_ok _).2 ⟨e', ⟨rfl, .inl rfl⟩, rfl⟩)
theorem turn_ref (law : Courses X ρ) (e : CoordinatorIs ρ A h) : Ref X.toTables A.turn h.turn fun r z => CoordinatorIs ρ r.2 z.2 ∧ Onward h z.2 ∧
    match z.1 with | none => ∃ x, r.1 = .Err x | some none => r.1 = .Ok .Round | some (some u) => ∃ y, r.1 = .Ok y ∧ TurnIs y u := by
  have fin {A} {h : Session G} (e : CoordinatorIs ρ A h) : (if core.option.Option.is_some A.round then
        if core.option.Option.is_some A.steps then ok (.Ok .Round, A) else do
          let r ← core.option.Option.ok_or A.done End.NoRun; ok (r, { A with done := none })
      else do let r ← core.option.Option.ok_or A.done End.NoRun; ok (r, { A with done := none })) ⦃ (r : core.result.Result coordinator.Turn End × coordinator.Coordinator) =>
      let z := if h.round.isSome ∧ h.live then (some none, h) else (h.done.map some, { h with done := none })
      CoordinatorIs ρ r.2 z.2 ∧ (z.2.whole = h.whole ∧ z.2.t = h.t) ∧ match z.1 with
        | none => ∃ x, r.1 = .Err x | some none => r.1 = .Ok .Round | some (some u) => ∃ y, r.1 = .Ok y ∧ TurnIs y u ⦄ := by
    have lv : A.steps.isSome = h.live := by have := e.steps; cases u : A.steps <;> simp_all
    have e' : CoordinatorIs ρ { A with done := none } { h with done := none } := ⟨e.group, e.whole, e.steps, e.round, .none, e.ready, e.last, e.opened, e.log,
      e.inquiry, e.found, e.noted, e.failed, e.parties, e.small, e.silent, e.fresh, e.begun, e.open', e.logs, e.fields⟩
    have dn : (do let r ← core.option.Option.ok_or A.done End.NoRun; ok (r, { A with done := none })) ⦃ (r : core.result.Result coordinator.Turn End × coordinator.Coordinator) =>
        CoordinatorIs ρ r.2 { h with done := none } ∧ (h.whole = h.whole ∧ h.t = h.t) ∧ match h.done.map some with
        | none => ∃ x, r.1 = .Err x | some none => r.1 = .Ok .Round | some (some u) => ∃ y, r.1 = .Ok y ∧ TurnIs y u ⦄ := by
      have := e.done
      generalize A.done = v, h.done = v' at this e'
      cases this with
      | none => simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨e', ⟨trivial, trivial⟩, _, rfl⟩
      | some r => simp only [plain, bind_tc_ok]; exact (spec_ok _).2 ⟨e', ⟨trivial, trivial⟩, _, rfl, r⟩
    simp only [core.option.Option.is_some, rel_isSome e.round, lv]
    by_cases a : h.round.isSome = true <;> by_cases b : h.live = true
    · rw [if_pos a, if_pos b, if_pos ⟨a, b⟩]; exact (spec_ok _).2 ⟨e, ⟨rfl, rfl⟩, rfl⟩
    · rw [if_pos a, if_neg b, if_neg fun x => b x.2]; exact dn
    all_goals rw [if_neg a, if_neg fun x => a x.1]; exact dn
  have lv : A.steps.isSome = h.live := by have := e.steps; cases u : A.steps <;> simp_all
  have op := e.opened
  unfold Coordinator.turn Session.turn
  rw [goes_on, bind_tc_ok]
  simp only [plain, uncurry_apply_pair]
  by_cases c : h.opened = 0 ∧ h.live = true
  · rw [if_pos (by scalar_tac), if_pos (by simp [core.option.Option.is_some, lv, c.2]), if_pos c]
    have nf : h.round = none := by by_contra n; exact e.begun (Option.isSome_iff_ne_none.2 n) c.1
    refine ref_bind (run_on_ref law e nf none (by simp [c.1]) fun L m => by have := (e.logs L m).2.1; omega) ?_
    rintro ⟨r, A'⟩ ⟨ok', h'⟩ ⟨e', ew, -, k⟩
    cases r <;> obtain ⟨⟨⟩, et⟩ := k <;> simp only [plain, bind_tc_ok, uncurry_apply_pair] <;> refine ref_pure ?_
    · simp only [not_true, if_false]; exact spec_mono (fin e') fun r k => ⟨k.1, ⟨k.2.1.1.trans ew, et.imp k.2.1.2.trans k.2.1.2.trans⟩, k.2.2⟩
    · exact (spec_ok _).2 ⟨e', ⟨ew, .inl et.1⟩, _, rfl⟩
  · rw [if_neg c, pure_bind]
    refine ref_pure ?_
    simp only [not_true, if_false]
    by_cases a : A.opened = 0#usize
    · rw [if_pos a, if_neg fun b => c ⟨by scalar_tac, by simpa [core.option.Option.is_some, lv] using b⟩]
      exact spec_mono (fin e) fun r k => ⟨k.1, ⟨k.2.1.1, .inl k.2.1.2⟩, k.2.2⟩
    · rw [if_neg a]; exact spec_mono (fin e) fun r k => ⟨k.1, ⟨k.2.1.1, .inl k.2.1.2⟩, k.2.2⟩
omit X in
theorem silent_loop {a : alloc.sync.Arc quorum.Quorum} (hc : QuorumFits a.val t) (ow : alloc.vec.Vec Usize) {l : List (Party G)} (hl : l ⊆ t.partyList)
    (few : l.length ≤ 128) (eo : nats ow.val = l.map t.partyList.idxOf) (y : plan.Finding) (z : y.silent.val = []) :
    Coordinator.finding_on_loop ⟨0#usize, alloc.vec.Vec.len ow⟩ a ow y ⦃ r => toldOf r = { toldOf y with silent := l.map G.point } ⦄ := by
  have ln : ow.val.length = l.length := by simpa [nats] using congrArg List.length eo
  unfold Coordinator.finding_on_loop
  refine Plan.span_loop _ (fun k r => toldOf r = { toldOf y with silent := (l.take k).map G.point }) _ _ _ y (by simp) (by simp [toldOf, z, nats]) ?_ ?_
  · intro k it it' r _ hk nx hr
    have hk : k.val < l.length := by simpa [ln] using hk
    have sl : r.silent.val.length = k.val := by simpa [toldOf, nats, hk.le] using congrArg (·.silent.length) hr
    simp only [Coordinator.finding_on_loop.body, nx, plain, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    have at' : At t p l[k.val] := by
      have : p.val = t.partyList.idxOf l[k.val] := by simpa [nats, hp, ln, hk] using congrArg (·[k.val]?) eo
      rw [At, this]; exact List.getElem?_idxOf (hl (List.getElem_mem _))
    refine spec_bind (Out.point hc at') fun x ex => ?_
    step as ⟨v, hv⟩
    simp only [toldOf, Told.mk.injEq] at hr ⊢
    refine ⟨hr.1, hr.2.1, ?_, hr.2.2.2⟩
    rw [hv, List.take_succ_eq_append_getElem hk, List.map_append, ← hr.2.2.1]; simp [nats, ex]
  · intro it r nx hr
    simp only [Coordinator.finding_on_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
    simpa [ln] using hr
omit X in
theorem owing_sub (h : Session G) : h.owing.Sublist h.t.partyList := by
  unfold Session.owing; split <;> first | exact List.filter_sublist | exact List.nil_sublist _
theorem finding_ref {K} (law : Replays X K) (e : CoordinatorIs ρ A h) (late : Bool) :
    Ref X.toTables (A.finding late) (h.finding K late) fun r z => toldOf r.1 = z.1 ∧ CoordinatorIs ρ r.2 z.2 ∧ z.2.whole = h.whole ∧ z.2.t = h.t := by
  unfold Coordinator.finding Coordinator.finding_on Session.finding
  obtain ⟨ow, eow, eo⟩ := spec_imp_exists (owing_spec e)
  rw [eow, bind_tc_ok]
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  have em : ow.val.isEmpty = decide (h.owing = []) := by
    have := congrArg List.length eo
    cases q : h.owing <;> cases q' : ow.val <;> simp_all [nats]
  refine ref_code (P := fun A₁ => A₁ = { A with failed := ⟨h.failed ∨ h.owing ≠ []⟩ }) ?_ ?_
  · have := e.failed
    split_ifs with c <;> simp only [plain, bind_tc_ok, spec_ok]
    · simp [em] at c; simp [c, ← this]
    · simp [em] at c; simp [c]
  rintro _ rfl
  rw [goes_on, bind_tc_ok, show ∀ f, ({ A with failed := f } : coordinator.Coordinator).owing = A.owing from fun _ => rfl, eow, bind_tc_ok]
  unfold Coordinator.impl.found
  rw [LawfulMonad.bind_assoc]
  refine ref_code nothing_spec fun y z => ?_
  simp only [plain, bind_tc_ok, uncurry_apply_pair, is_batch e.group, if_true]
  have fd : Ref X.toTables (match A.inquiry with
      | none => ok A.found
      | some inquiry => replay.Inquiry.finding replay.InTurn.Insts.Moulin_majority_fullReplaySides inquiry ())
      (h.inquiry.elim (pure h.found) (·.finding h.t K)) fun y z => toldOf y = z ∧ z.silent = [] := by
    have r := e.inquiry
    generalize A.inquiry = v, h.inquiry = v' at r
    cases r with
    | none => exact ref_pure ((spec_ok _).2 ⟨e.found, e.silent⟩)
    | some r => exact inquiry_finding_ref law e.group r
  refine ref_bind fd ?_
  rintro f _ ⟨rfl, sl⟩
  have e' : CoordinatorIs ρ { A with steps := none, round := none, done := none, ready := none, opened := 0#usize, log := none, inquiry := none
                                     found := y, failed := ⟨h.failed ∨ h.owing ≠ []⟩ }
      { h with failed := h.failed ∨ h.owing ≠ [], found := {}, inquiry := none, live := false, round := none, done := none
               ready := none, log := none, opened := 0 } :=
    ⟨e.group, e.whole, rfl, .none, .none, .none, e.last, rfl, .none, .none, z, e.noted, rfl, e.parties, ⟨by simp, by simp⟩, rfl, nofun, nofun, nofun, nofun, fun _ _ m => nomatch m⟩
  refine ref_pure ?_
  cases late
  · exact (spec_ok _).2 ⟨by simp, e', rfl, rfl⟩
  · refine spec_bind (silent_loop e.group ow (owing_sub h).subset ((owing_sub h).length_le.trans e.group.few) eo f (by simpa [toldOf, nats] using sl))
      fun r er => (spec_ok _).2 ⟨by simp [er, sl], e', rfl, rfl⟩
end Refine.MoulinMajorityFull.Coordinator
