import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRun
open MoulinMajority
open _root_.Rust moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {ρ : Rels} {A : coordinator.Coordinator} {h : Session G}

def TookIs (t : MoulinMajority.Task G) (r : core.result.Result (Option (alloc.vec.Vec link.Reply)) End) (A : coordinator.Coordinator) : Took → Prop
  | .waits => r = .Ok none
  | .error => ∃ e, r = .Err e
  | .replies l => ∃ v, r = .Ok (some v) ∧ (l = [] ∧ v.val = [] ∨ v.val.length = t.partyList.length ∧ A.readers.start.val = 0 ∧
      A.readers.end.val ≤ t.partyList.length ∧ l = ((t.partyList.map G.point).zip (v.val.map replyOf)).take A.readers.end.val)
def Taken {T : Type} (ρ : Rels) (A : coordinator.Coordinator) (h : Session G) (waits : T) (r : core.result.Result T End × coordinator.Coordinator) : Option (Took × Session G) → Prop
  | none => r.1 = .Err .NoRun ∧ r.2 = A
  | some (y, h') => CoordinatorIs ρ r.2 h' ∧ (h'.t = h.t ∧ h'.whole = h.whole) ∧ (y = .waits ∧ r.1 = .Ok waits ∨ y = .error ∧ r.1 = .Err .BadMessage)
theorem contains_eq (s : Slice Usize) (x : Usize) : core.slice.Slice.contains core.cmp.PartialEqUsize s x = ok (decide (x ∈ s.val)) := by
  unfold core.slice.Slice.contains
  induction s.val with
  | nil => rfl
  | cons a l ih =>
    rw [List.anyM]
    by_cases e : x = a
    · simp [e, liftFun2, core.cmp.impls.PartialEqUsize.eq]; rfl
    · simp [e, liftFun2, core.cmp.impls.PartialEqUsize.eq, ih]
theorem goes_on (A : coordinator.Coordinator) : A.end_with_batch = ok A := by
  simp [coordinator.Coordinator.end_with_batch, channel.Flag.raised_apart]
theorem is_batch (e : QuorumFits c t) : c.kind.is_batch = ok true := by
  obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := e.batch.form <;> rw [e.is.kind] <;> simp [kindOf, task.Kind.is_batch]
theorem CoordinatorIs.«prefix» (e : CoordinatorIs ρ A h) : h.t.partyList <+: h.whole.partyList := e.whole.2.elim (· ▸ List.prefix_rfl) (· ▸ after_olds _)
theorem At.up {T : MoulinMajority.Task G} {p} (hp : At t p j) (u : t.partyList <+: T.partyList) : At T p j := by
  obtain ⟨r, e⟩ := u
  rw [At, ← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hp).1]; exact hp
theorem readers_spec (hc : QuorumFits c t) {F M} (fl : RoundIs c t F M) : wire.readers F.fields.deref ⦃ s => c.places s ⦃ rd =>
    rd.start.val = 0 ∧ rd.end.val ≤ t.partyList.length ∧ M.b.readers t = t.partyList.take rd.end.val ⦄ ⦄ := by
  refine spec_mono (Out.readers hc _ (b := M.code.b) (by simpa using fl.code.fields) (by simpa using fl.code.reads)) fun s es => ?_
  refine spec_mono (Out.places hc s) fun rd ⟨a, b, z⟩ => ?_
  rw [partiesOn, es, Cf.readers_code] at z
  have pre : M.b.readers t <+: t.partyList ∧ M.b.readers t ≠ [] := by
    have ne {u : MoulinMajority.Task G} (o : ByteBlame.Road.Batch u) : u.partyList ≠ [] := by
      obtain ⟨S, key, K, rfl⟩ := o.form
      obtain ⟨j, m⟩ := o.1.2.1; exact List.ne_nil_of_mem (Linking.Keep.mem_olds.2 m)
    rw [Out.readers_eq]; split_ifs
    · exact ⟨after_olds t, ne ⟨Task.Ok.after hc.ok hc.batch.1, by obtain ⟨S, key, ⟨K, _ | k, w⟩, rfl⟩ := hc.batch.form <;> rfl⟩⟩
    · exact ⟨List.prefix_rfl, ne hc.batch⟩
  have s0 : rd.start.val = 0 := by
    obtain ⟨x, L, e⟩ := List.exists_cons_of_ne_nil pre.2
    have h0 : t.partyList[0]? = some x := by obtain ⟨r, u⟩ := pre.1; rw [← u, e]; rfl
    have h1 : t.partyList[rd.start.val]? = some x := by
      have := congrArg (·[0]?) (e ▸ z)
      simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_take] at this
      split_ifs at this; exact this.symm
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 h1).1 (Finset.sort_nodup _ _)).1 (h1.trans h0.symm)
  exact ⟨s0, b, by rw [z, s0, List.drop_zero]⟩
theorem note_spec (e : CoordinatorIs ρ A h) {p} (hp : At h.t p j) (d : Slice U8) : A.note p d ⦃ r => Taken ρ A h none r (h.note j (bytes d.val)) ⦄ := by
  obtain ⟨ix, mem, lt⟩ := At.idx e.group hp
  have few := e.group.few
  have nl : h.noted.length ≤ 128 := (e.parties.2.subperm e.parties.1).length_le.trans few
  have nl' : A.noted.val.length = h.noted.length := by simpa [nats] using congrArg List.length e.noted
  have inj : p ∈ A.noted.val ↔ j ∈ h.noted := by
    have : p ∈ A.noted.val ↔ p.val ∈ nats A.noted.val := by simp [nats, UScalar.eq_equiv]; exact ⟨fun m => ⟨p, m, rfl⟩, fun ⟨a, m, q⟩ => (UScalar.eq_of_val_eq q) ▸ m⟩
    rw [this, e.noted, ← ix, List.mem_map]
    exact ⟨fun ⟨a, m, q⟩ => (List.idxOf_inj (e.parties.1 m)).1 q ▸ m, fun m => ⟨j, m, rfl⟩⟩
  unfold Coordinator.note Session.note
  simp only [contains_eq, bind_tc_ok]
  by_cases m : j ∈ h.noted
  · rw [if_pos (by simpa [alloc.vec.Vec.deref] using inj.2 m), if_pos m]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg (by simpa [alloc.vec.Vec.deref] using fun x => m (inj.1 x)), if_neg m]
  step as ⟨v, hv⟩
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  have sm := e.small.2
  rw [← e.found] at sm
  refine spec_bind (blame_spec e.whole.1 (hp.up e.prefix) d A.found (by simp [toldOf, nats] at sm; omega)) fun f ef => ?_
  rw [e.found] at ef
  have nt : nats v.val = (h.noted ++ [j]).map h.t.partyList.idxOf := by rw [hv, List.map_append, ← e.noted]; simp [nats, ix]
  have st : h.noted ++ [j] ⊆ h.t.partyList ∧ (h.noted ++ [j]).Nodup :=
    ⟨List.append_subset.2 ⟨e.parties.1, by simpa using mem⟩, List.nodup_append.2 ⟨e.parties.2, by simp, by simpa using fun a u (q : a = j) => m (q ▸ u)⟩⟩
  have bl : (blame h.whole j (bytes d.val) h.found).blamed.length + (blame h.whole j (bytes d.val) h.found).disputes.length ≤ 128 + (h.noted ++ [j]).length ∧
      (blame h.whole j (bytes d.val) h.found).silent = [] := by
    have := e.small.2; have := e.silent; unfold blame; dsimp only; split <;> simp <;> first | omega | exact ⟨by omega, this⟩
  have fl := e.round; have bg := e.begun
  generalize A.round = u, h.round = u' at fl bg
  cases fl with
  | none =>
    simp only [plain, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨⟨e.group, e.whole, rfl, .none, .none, .none, e.last, e.opened, .none, e.inquiry, ef, nt, rfl, st, ⟨e.small.1, bl.1⟩, bl.2, nofun,
      nofun, nofun, nofun, fun _ _ m => nomatch m⟩, ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  | @some F M fl =>
    simp only [plain, bind_tc_ok, uncurry_apply_pair]
    have tl : F.taken.val.length = h.t.partyList.length := by simp [fl.code.taken]
    step as ⟨x, back, _, hback⟩
    have fl' : RoundIs A.quorum.val h.t { F with taken := back true } { M with taken := Function.update M.taken j true } :=
      have up {a : Party G} (u : M.taken a = true) : Function.update M.taken j true a = true := by simp [Function.update_apply, u]
      ⟨⟨fl.code.group, fl.code.fields, fl.code.few, by
          show (back true).val = h.t.partyList.map (Function.update M.taken j true)
          rw [← map_update _ hp]; erw [← fl.code.taken]; simp [hback],
        fl.code.count, fl.code.gathered, fun i q u => ⟨(fl.code.got i q u).1, up (fl.code.got i q u).2.1, (fl.code.got i q u).2.2⟩, fl.code.speaks, fl.code.tabled,
        fl.code.reads, fl.code.once⟩, fl.shape, fun i q u => ⟨(fl.got i q u).1, up (fl.got i q u).2.1, (fl.got i q u).2.2⟩⟩
    refine spec_bind (whole_spec fl') fun w hw => ?_
    subst hw
    by_cases wh : Round.owing h.t { M with taken := Function.update M.taken j true } = []
    · simp only [wh, decide_true, if_true]
      exact (spec_ok _).2 ⟨⟨e.group, e.whole, rfl, .none, .none, .none, e.last, e.opened, .none, e.inquiry, ef, nt, rfl, st, ⟨e.small.1, bl.1⟩, bl.2, nofun,
        nofun, nofun, nofun, fun _ _ m => nomatch m⟩, ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩⟩
    · simp only [wh, decide_false, if_false, Bool.false_eq_true]
      exact (spec_ok _).2 ⟨⟨e.group, e.whole, rfl, .some fl', .none, .none, e.last, e.opened, .none, e.inquiry, ef, nt, rfl, st, ⟨e.small.1, bl.1⟩, bl.2, nofun,
        fun _ => bg rfl, fun _ _ => nofun, nofun, fun _ _ m => nomatch m⟩, ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
theorem owing_spec (e : CoordinatorIs ρ A h) : A.owing ⦃ r => nats r.val = h.owing.map h.t.partyList.idxOf ⦄ := by
  unfold Coordinator.owing Session.owing
  simp only [channel.Flag.raised_apart, bind_tc_ok, Bool.false_eq_true, if_false]
  have a := e.inquiry; have b := e.round
  generalize A.inquiry = u, h.inquiry = u' at a
  generalize A.round = v, h.round = v' at b
  cases a with
  | some a => exact inquiry_owing_spec e.group a
  | none => cases b with
    | none => exact (spec_ok _).2 rfl
    | some b => exact round_owing_spec e.group b
theorem take_show_spec (e : CoordinatorIs ρ A h) {p} (hp : At h.t p j) (d : Slice U8) :
    A.take_disclosure p d ⦃ r => Taken ρ A h () r (h.takeDisclosure j (bytes d.val)) ⦄ := by
  unfold Coordinator.take_disclosure Session.takeDisclosure
  have a := e.inquiry
  cases u : A.inquiry <;> cases u' : h.inquiry <;> rw [u, u'] at a <;> cases a
  · exact (spec_ok _).2 ⟨rfl, rfl⟩
  · rename_i B I a
    refine spec_bind (inquiry_take_spec e.group a hp d) ?_
    rintro ⟨r, B'⟩ k
    simp only [uncurry_apply_pair, Option.bind_some, spec_ok] at k ⊢
    cases q : I.take h.t j (bytes d.val) <;> rw [q] at k
    · obtain ⟨rfl, rfl⟩ := k; exact ⟨rfl, by rw [← u]⟩
    · obtain ⟨rfl, k⟩ := k
      have no : h.live = false := by
        have := e.steps; cases q : A.steps <;> rw [q] at this; exacts [this, nomatch u'.symm.trans this.2.2.2.2.2.2.2.1]
      exact ⟨⟨e.group, e.whole, by have := e.steps; cases q : A.steps <;> rw [q] at this; exacts [this, nomatch no.symm.trans this.1], e.round, e.done, e.ready, e.last, e.opened, e.log, .some k, e.found, e.noted, e.failed, e.parties, e.small, e.silent,
        e.fresh, e.begun, e.open', e.logs, e.fields⟩, ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
theorem noted_empty (e : CoordinatorIs ρ A h) : A.noted.val.isEmpty = decide (h.noted = []) := by
  have : A.noted.val.length = h.noted.length := by simpa [nats] using congrArg List.length e.noted
  rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← List.length_eq_zero_iff, this, List.length_eq_zero_iff]
theorem take_complaint_spec (e : CoordinatorIs ρ A h) {p} (hp : At h.t p j) (d : Slice U8) :
    A.take_complaint p d ⦃ r => Taken ρ A h () r (h.takeComplaint j (bytes d.val)) ⦄ := by
  unfold Coordinator.take_complaint Session.takeComplaint
  rw [goes_on, bind_tc_ok]
  have op := e.opened
  by_cases z : h.opened = 0
  · rw [if_pos (by scalar_tac), if_pos z]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg (by scalar_tac), if_neg z]
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  simp only [is_batch e.group, bind_tc_ok, if_true]
  refine spec_bind (Out.quorum_len e.group) fun n hn => ?_
  have := (At.idx e.group hp).2.2
  rw [if_neg (by scalar_tac), show core.option.Option.is_some A.inquiry = h.inquiry.isSome from rel_isSome e.inquiry]
  by_cases iq : h.inquiry.isSome = true
  · rw [if_pos iq, if_pos iq]; exact take_show_spec e hp d
  · rw [if_neg iq, if_neg iq]
    have rn : core.option.Option.is_none A.round = h.round.isNone := by
      have := e.round; revert this; cases A.round <;> cases h.round <;> intro u <;> first | rfl | cases u
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, rn, noted_empty e]
    by_cases shut : h.round.isNone ∧ h.noted = []
    · rw [if_pos shut, if_pos shut.1, if_pos (decide_eq_true shut.2)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_neg shut, show ∀ (a b : Result (core.result.Result Unit End × coordinator.Coordinator)), (if h.round.isNone = true then
      (if decide (h.noted = []) = true then a else b) else b) = b from fun a b => by
        split_ifs with u v <;> first | rfl | exact (shut ⟨u, of_decide_eq_true v⟩).elim]
    obtain ⟨ix, mem, -⟩ := At.idx e.group hp
    have pre (n) : j ∈ h.t.partyList.take n ↔ p.val < n := by rw [List.mem_take_iff_idxOf_lt mem, ix]
    refine bind_at (fun y => y = (A.round, decide (∃ F ∈ h.round, F.taken j ∧ j ∉ F.b.readers h.t))) ?_ ?_
    · have fl := e.round
      cases u : A.round <;> cases u' : h.round <;> rw [u, u'] at fl <;> cases fl
      · exact (spec_ok _).2 (by simp)
      rename_i F M fl
      refine spec_bind (readers_spec e.group fl) fun s es => spec_bind es fun rd ⟨r0, _, r2⟩ => ?_
      refine bind_at (· = decide (j ∉ M.b.readers h.t)) (by rw [if_neg (by scalar_tac), r2]; simp [pre]) ?_
      rintro _ rfl
      have tl : F.taken.val.length = h.t.partyList.length := by simp [fl.code.taken]
      rw [if_pos (by scalar_tac)]
      simp only [LawfulMonad.bind_assoc]
      step as ⟨b3, e3⟩
      have : b3 = M.taken j := by
        have := congrArg (·[p.val]?) fl.code.taken
        simp only [List.getElem?_map, show h.t.partyList[p.val]? = some j from hp, List.getElem?_eq_getElem (show p.val < F.taken.val.length by omega)] at this
        rw [e3]; exact Option.some.inj this
      subst this
      cases q : M.taken j <;> simp [q]
    rintro _ rfl
    simp only [uncurry_apply_pair]
    refine spec_bind (quorum_is_helper_spec e.group.is (Out.small e.group) p) fun hb ehb => ?_
    have kp : hb = decide (j ∉ h.t.signers) := by
      have : j ∈ h.t.signers ↔ p.val < h.t.signers.card := by
        obtain ⟨r, er⟩ := after_olds h.t
        rw [← pre, ← h.t.after_old, ← Linking.Keep.mem_olds, ← er, List.take_left' (show h.t.afterCommit.partyList.length = _ from Finset.length_sort _)]
      rw [ehb, decide_eq_decide, this]; omega
    subst kp
    by_cases c : j ∉ h.t.signers ∧ ∃ F ∈ h.round, F.taken j ∧ j ∉ F.b.readers h.t
    · rw [if_pos c, if_pos (decide_eq_true c.1), if_pos (decide_eq_true c.2)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    rw [if_neg c, show ∀ (a b : Result (core.result.Result Unit End × coordinator.Coordinator)), (if decide (j ∉ h.t.signers) = true then
      (if decide (∃ F ∈ h.round, F.taken j ∧ j ∉ F.b.readers h.t) = true then a else b) else b) = b from fun a b => by
        split_ifs with u v <;> first | rfl | exact (c ⟨of_decide_eq_true u, of_decide_eq_true v⟩).elim]
    refine spec_bind (note_spec e hp d) ?_
    rintro ⟨r, A'⟩ k
    cases q : h.note j (bytes d.val) <;> rw [q] at k
    · obtain ⟨rfl, rfl⟩ := k; simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨rfl, rfl⟩
    · obtain ⟨a, b, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩ := k <;> simp only [plain, bind_tc_ok, uncurry_apply_pair]
      exacts [(spec_ok _).2 ⟨a, b, .inl ⟨y, rfl⟩⟩, (spec_ok _).2 ⟨a, b, .inr ⟨y, rfl⟩⟩]
theorem take_last_spec (e : CoordinatorIs ρ A h) {p} (hp : At h.t p j) (d : Slice U8) :
    A.take_last p d ⦃ r => Taken ρ A h () r (h.takeLast j (bytes d.val)) ⦄ := by
  unfold Coordinator.take_last Session.takeLast
  simp only [plain, bind_tc_ok]
  refine spec_bind (Out.quorum_len e.group) fun n hn => ?_
  have := (At.idx e.group hp).2.2
  rw [if_neg (by scalar_tac)]
  simp only [alloc.vec.Vec.is_empty, Coordinator.impl.failed, channel.Flag.raised, bind_tc_ok, noted_empty e, e.failed]
  by_cases shut : h.noted = [] ∧ h.failed = true
  · rw [if_pos shut, if_pos (decide_eq_true shut.1), if_pos shut.2]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg shut, show ∀ (a b : Result (core.result.Result Unit End × coordinator.Coordinator)), (if decide (h.noted = []) = true then
    (if h.failed = true then a else b) else b) = b from fun a b => by
      split_ifs with u v <;> first | rfl | exact (shut ⟨of_decide_eq_true u, v⟩).elim]
  refine spec_bind nothing_spec fun y z => ?_
  have none₀ : y.cheaters.val.length + y.pairs.val.length = 0 := by
    have a := congrArg (·.blamed.length) z; have b := congrArg (·.disputes.length) z
    simp [toldOf, nats] at a b; simp [a, b]
  refine spec_bind (blame_spec e.whole.1 (hp.up e.prefix) d y (by omega)) fun f ef => ?_
  rw [z] at ef
  rw [← ef]
  by_cases c : (toldOf f).disputes = []
  · rw [if_pos c, if_pos (by simpa [toldOf] using c)]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  rw [if_neg c, if_neg (by simpa [toldOf] using c)]
  have first : A.note p d = ({ A with failed := ⟨true⟩ } : coordinator.Coordinator).note p d ∨ h.noted ≠ [] := or_iff_not_imp_right.2 fun n => by
    have : A.noted.val = [] := by simpa [not_not.1 n] using noted_empty e
    unfold Coordinator.note
    simp [contains_eq, alloc.vec.Vec.deref, this, channel.Flag.raise]
  simp only [channel.Flag.raise, channel.Flag.raised_apart, bind_tc_ok, Bool.false_eq_true, if_false]
  rw [show ∀ (a b : Result (core.result.Result Unit End × coordinator.Coordinator)), (h.noted = [] → a = b) →
      (if decide (h.noted = []) = true then a else b) = b from fun a b u => by split_ifs with v; exacts [u (of_decide_eq_true v), rfl]]
  swap; · intro n; rw [← first.resolve_right (not_not.2 n)]
  refine spec_bind (note_spec e hp d) ?_
  rintro ⟨r, A'⟩ k
  cases q : h.note j (bytes d.val) <;> rw [q] at k
  · obtain ⟨rfl, rfl⟩ := k; simp only [plain, bind_tc_ok, uncurry_apply_pair]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  · obtain ⟨a, b, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩ := k <;> simp only [plain, bind_tc_ok, uncurry_apply_pair]
    exacts [(spec_ok _).2 ⟨a, b, .inl ⟨y, rfl⟩⟩, (spec_ok _).2 ⟨a, b, .inr ⟨y, rfl⟩⟩]
theorem found_spec (e : CoordinatorIs ρ A h) : Coordinator.impl.found A ⦃ y A' => toldOf y = h.found ∧ CoordinatorIs ρ A' { h with found := {} } ⦄ := by
  unfold Coordinator.impl.found
  refine spec_bind nothing_spec fun y z => ?_
  simp only [plain, bind_tc_ok, uncurry_apply_pair]
  exact (spec_ok _).2 ⟨e.found, e.group, e.whole, e.steps, e.round, e.done, e.ready, e.last, e.opened, e.log, e.inquiry, z, e.noted, e.failed, e.parties,
    ⟨e.small.1, by simp⟩, rfl, fun _ => rfl, e.begun, e.open', e.logs, e.fields⟩
end Refine.MoulinMajorityFull.Coordinator
