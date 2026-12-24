import Refine.MoulinMajority.Proof.Coordinator.AuditAt
import Refine.MoulinMajority.Proof.Coordinator.Tail
import Refine.MoulinMajority.Proof.Coordinator.Took
open Common MoulinMajority MoulinMajority.ByteBlame
/-! # A round before the commit point -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes}
  {AtF : Batcher → Here G → Course G → Prop} {at' : ℕ → Party G} {s : Preparer} {ms : Messages} {w : Words G}
  {l : Link G} {h : ByteBlame.RoundLog G} {r : Broadcast G} {m : Party G → ByteBlame.Parts G}

theorem Chain.last {k} (c : Chain X key z t i parts h k l r) : ∀ e ∈ h.getLast?, e.2.2.2 = r := by
  cases c with
  | start => nofun
  | next _ _ e _ _ =>
    rw [earlyRound_eq, roundOn] at e
    split_ifs at e
    cases e; simp
/-- The steps do not fail before the third reply. -/
theorem Chain.flies {k} (hb : Road.Batch t) (c : Chain X key z t i parts h k l r) (hn : h.length < 2) (x y) : ∃ s k', k x y = .send s k' := by
  have two : ∃ s k', afterFirst t i = .send s k' ∧ ∀ x y, ∃ s' k'', k' x y = .send s' k'' := by
    obtain ⟨S, key, K, rfl⟩ | ⟨S, key, K, k, w, rfl⟩ := kinds hb
    · refine ⟨_, _, rfl, fun x y => ?_⟩
      simp only [Task.receivers, if_true]
      exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl, fun _ _ => ⟨_, _, rfl⟩⟩
  obtain ⟨s, k', e, f⟩ := two
  obtain ⟨s', u⟩ := c.ends.flies
  unfold stepsAfter at u
  rw [member_eq] at u
  match h, hn with
  | [], _ => cases u; exact ⟨_, _, e⟩
  | [a], _ =>
    change (afterFirst t i).after [] = _ at u
    rw [after_nil, e] at u; cases u; exact f x y
theorem column_le (hn : t.partyList.length ≤ 128) (h : ByteBlame.RoundLog G) (e φ) {v : List (alloc.vec.Vec U8)} (x : owned v = column t h e φ) : v.length ≤ 128 := by
  have := congrArg List.length x
  rw [owned, List.length_map, column] at this
  cases y : h[e]? <;> simp only [y, Option.elim, List.length_map, List.length_nil] at this <;> omega
/-- The sum of the rounded masks in round 3. -/
theorem rounded_spec {u : Preparer} (R : Round X key z t parts l h r u) (h2 : h.length = 2) {cuts : Slice wire.Cut} (hc : CutsAre l cuts.val m)
    {ps : Slice Usize} (hp : nats ps.val = placesOf t (t.rounders.sort (· ≤ ·))) {vec} (hv : FormIs vec (true, 2816 * t.candidates)) (v r') :
    wire.sum field.Fq.Insts.Moulin_coreFieldScalar cuts ps 4#usize 0#usize vec ⦃ x =>
      HoldsQ x.val (2816 * t.candidates) (ofQ ((typed t (h ++ [(l, m, v, r')])).roundingSum t)) ⦄ := by
  obtain rfl := R.task
  have ok := roundOk_session R.sound R.attempts
  obtain ⟨f2, np⟩ := (places R.batch).2.2.1
  rw [← h2, ← R.n, ← R.fields_eq] at np
  rw [show l.task.rounds.getD 2 [] = l.fields by rw [R.fields_eq, R.n, h2]] at f2
  refine spec_mono (sum_spec side_q ok hc f2 rfl (fun _ => rfl) hp (n := 2) rfl (v := 0) rfl rfl hv) fun x hx => holdsIn_q.1 (hx.congr fun k _ => ?_)
  have e : ∀ j ∈ l.task.rounders.sort (· ≤ ·), MoulinMajority.unpack [(true, 2816 * l.task.candidates)] (entryOf (m j) 2) = ((m j).body l.task j).toCoordinator := fun j hj => by
    have P := hc.parted j (List.mem_append_left _ (Auditing.rounder ((mem_sort _).1 hj)))
    rw [body_told P (by rwa [R.n, h2] at np), P.told ok f2 rfl hj]; rfl
  show _ = (typed l.task (h ++ [(l, m, v, r')])).roundingSum l.task k
  simp only [RoundLog.roundingSum, typed_snoc, Field.senders]
  rw [List.getElem?_append_right (by simp [typed, h2]), List.map_congr_left e, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  simp [typed, h2, half, skip, Form.span, Finset.sum_apply, Prod.snd_sum]
  rfl
theorem early_spec (R : Round X key z t parts l h r s) (hl : Logged X key z t parts s h) (hk : Keeps t s h) {fields : Slice wire.Field}
    (hf : FieldsLike l fields.val) {cuts : alloc.vec.Vec wire.Cut} (hc : CutsAre l cuts.val m)
    (ha : l.n = 3 → Auditing t l m h r ∧ Audit.DithersAre s.follower.early.dithers t l.sid l.ditherSalt ∧ l.ditherSalt ≠ []) :
    coordinator.Preparing.early (X := X.ext) (either X) s fields cuts ⦃ e =>
      let word := wordAt X key l h r (z l.n) m; let v := viewOn l h m word; let h' : ByteBlame.RoundLog G := h ++ [(l, m, v, (tookAt X l v).2.1)]
      e.2.follower = s.follower ∧ e.2.replies = s.replies ∧ e.2.due = s.due ∧ Logged X key z t parts e.2 h' ∧
      match roundOn X l h r m word with
      | .found y => ∃ f, e.1 = .Err (.Found f) ∧ Tells t f y
      | .disclose .. => e.1 = .Err .Disclose
      | .reply .. => ∃ out, e.1 = .Ok out ∧ ReplyIs t out v ∧ Keeps t e.2 h' ⦄ := by
  obtain rfl := R.task
  have hw := R.sound.max
  have hn := R.n
  have lk : l.n < 17 := by have := R.early; unfold Road.lockAt at this; split at this <;> omega
  have dl : s.digests.val.length = h.length := by simpa using congrArg List.length hl.digests
  have sz := R.sound.olds_le
  obtain ⟨p, hp⟩ := hf
  obtain ⟨p0, ⟨p1, -⟩, -⟩ := places R.batch
  unfold coordinator.Preparing.early
  step as ⟨round, er⟩
  have er : round.val = h.length + 1 := by simpa [dl] using er
  rw [hl.task.unsealed]
  refine spec_bind (keep_spec (l := { l with picks := p }) (roundOk_session R.sound R.attempts) (batch_new R.batch) hp (m := m) hc
    (fun x => ?_) _ _ _ ⟨column_le sz _ _ _ hl.nonces, column_le sz _ _ _ hl.seeds, column_le sz _ _ _ hl.commitments⟩) ?_
  · show 2 ≤ l.fields.length
    rw [R.fields_eq]
    rcases x with x | x
    · rw [show l.n = 0 by omega, p0]; rfl
    · rwa [show l.n = 1 by omega]
  rintro ⟨_, v, v1, v2, dg⟩ ⟨rfl, k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4
  simp only [uncurry_apply_pair, prepare.Prepare.impl.early, bind_tc_ok]
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun v3 e3 => ?_
  generalize hword : wordAt X key l h r (z l.n) m = word
  generalize hv : viewOn l h m word = vw
  have task : BatchTaskIs { s.task with sealed := false } l.task parts :=
    ⟨hl.task.batch, hl.task.group, hl.task.attempts, hl.task.extra, hl.task.audits, hl.task.params, hl.task.few, hl.task.parts, rfl⟩
  have log (v6 d) : Logged X key z l.task parts
      { s with task := { s.task with sealed := false }, nonces := v, seeds := v1, commitments := v2, digests := v3, rounded := v6, desk := d }
      (h ++ [(l, m, vw, (tookAt X l vw).2.1)]) := by
    refine ⟨task, hl.onKey, hl.strings, ?_, ?_, ?_, ?_⟩
    · rw [column_snoc, k1, hl.nonces]; simp only [er, Nat.add_eq_right]
    · rw [column_snoc, k2, hl.seeds]; simp only [er, Nat.add_eq_right]
    · rw [column_snoc, k3, hl.commitments]; simp only [er, Nat.reduceEqDiff]; rfl
    · simp only [e3, List.map_append, hl.digests, List.map_singleton, k4]
  have go (v6 : alloc.vec.Vec U32) (d1 : 3 ≤ h.length → HoldsQ v6.val (2816 * l.task.candidates) (ofQ ((typed l.task h).roundingSum l.task)))
      (d2 : 2 ≤ h.length → HoldsQ v6.val (2816 * l.task.candidates) (ofQ ((typed l.task (h ++ [(l, m, vw, (tookAt X l vw).2.1)])).roundingSum l.task)))
      (n1 : ¬ (l.n = 3 ∧ falseSeeds X l h m ≠ [])) (n2 : ¬ (l.n = 3 ∧ ¬ Audited X l h r m)) :
      tail X { s with task := { s.task with sealed := false }, nonces := v, seeds := v1, commitments := v2, digests := v3, rounded := v6 }
        fields cuts round ⦃ e => e.2.follower = s.follower ∧ e.2.replies = s.replies ∧ e.2.due = s.due ∧
          Logged X key z l.task parts e.2 (h ++ [(l, m, vw, (tookAt X l vw).2.1)]) ∧
        match roundOn X l h r m word with
        | .found y => ∃ f, e.1 = .Err (.Found f) ∧ Tells l.task f y
        | .disclose .. => e.1 = .Err .Disclose
        | .reply .. => ∃ out, e.1 = .Ok out ∧ ReplyIs l.task out vw ∧ Keeps l.task e.2 (h ++ [(l, m, vw, (tookAt X l vw).2.1)]) ⦄ := by
    refine spec_mono (tail_spec (r := r) ⟨R.batch, R.sound, rfl, R.n, R.attempts, R.early, task, R.onKey, R.strings, R.group, R.own, R.params, R.fields,
      R.audit, R.last, R.coordinator⟩ er ⟨p, hp⟩ hc d1) ?_
    rintro ⟨e, _⟩ ⟨d, rfl, he⟩
    refine ⟨rfl, rfl, rfl, log v6 d, ?_⟩
    simp only [hword, hv] at he
    unfold roundOn
    simp only [if_neg n1, if_neg n2]
    by_cases sq : l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task fun j => (m j).body l.task j
    · simp only [if_pos sq] at he ⊢; exact he
    · simp only [if_neg sq] at he ⊢
      obtain ⟨out, a, b, c⟩ := he
      exact ⟨out, a, b, fun x => d2 (by simp at x; omega), c _⟩
  by_cases r3 : round = 3#usize
  · rw [if_pos r3]
    have h2 : h.length = 2 := by have := congrArg UScalar.val r3; simp at this; omega
    have := R.sound.attempts_le; have := R.sound.audits_le
    refine spec_bind hl.task.group.rounders_spec fun v4 e4 => ?_
    have a1 := hl.task.attempts; have a2 := hl.task.audits
    simp only [rounding.candidates, show dist.COORDINATES = 2816#usize by unfold dist.COORDINATES; rfl]
    refine spec_bind (Usize.add_spec (by omega)) fun i2 ei2 => spec_bind (Usize.mul_spec (by simp; omega)) fun i3 ei3 => ?_
    refine spec_bind (values_q_spec i3) fun v5 e5 => ?_
    refine spec_bind (rounded_spec R h2 (cuts := cuts.deref) (by rw [deref_val]; exact hc) (by rw [deref_val]; exact e4)
      (by rwa [show 2816 * l.task.candidates = i3.val by rw [ei3, ei2, a1, a2]; rfl]) vw (tookAt X l vw).2.1) fun v6 e6 => ?_
    exact go v6 (by omega) (fun _ => e6) (by omega) (by omega)
  rw [if_neg r3]
  have n3 : h.length ≠ 2 := fun x => r3 (UScalar.eq_of_val_eq (by simp; omega))
  have d2 : 2 ≤ h.length → HoldsQ s.rounded.val (2816 * l.task.candidates) (ofQ ((typed l.task (h ++ [(l, m, vw, (tookAt X l vw).2.1)])).roundingSum l.task)) := fun x => by
    rw [dy_snoc (by omega)]; exact hk.rounded (by omega)
  by_cases r4 : round = 4#usize
  swap
  · rw [if_neg r4]
    have : l.n ≠ 3 := fun x => ‹¬ round = 4#usize› (UScalar.eq_of_val_eq (by simp; omega))
    exact go s.rounded hk.rounded d2 (fun x => this x.1) fun x => this x.1
  rw [if_pos r4]
  have h3 : l.n = 3 := by have := congrArg UScalar.val r4; simp at this; omega
  obtain ⟨A, D, nu⟩ := ha h3
  have au : AuditIs s.follower.early.audit l.task r := R.last (by omega) ▸ R.audit (by omega)
  rw [findings_default, bind_tc_ok]
  refine spec_bind (A.false_seeds hl.task.group au (nonces := v.deref) (seeds := v1.deref) (by rw [deref_val, k1, if_neg (by omega), List.append_nil, hl.nonces])
    (by rw [deref_val, k2, if_neg (by omega), List.append_nil, hl.seeds]) (cuts := cuts.deref) (by rw [deref_val]; exact hc)) fun v4 e4 => ?_
  have sub : falseSeeds X l h m ⊆ l.task.partyList := fun j hj => Auditing.rounder ((mem_sort _).1 (List.mem_of_mem_filter hj))
  refine spec_bind (hl.task.group.points_spec (ps := v4.deref) (fun j hj => List.mem_append_left _ (sub hj)) (by rw [deref_val]; exact e4)) fun v5 e5 => ?_
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ v5) fun b eb => ?_
  have em : b = true ↔ falseSeeds X l h m = [] := by
    rw [eb, List.isEmpty_iff, ← List.length_eq_zero_iff, ← nats_length, e5, List.length_map, List.length_eq_zero_iff]
  have n2 : ¬ (l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task fun j => (m j).body l.task j) := fun x => by omega
  by_cases bt : b = true
  · rw [if_pos bt]
    have f0 := em.1 bt
    refine spec_bind (A.passes hl.task.group au D nu (opened := s.rounded.deref) (by rw [deref_val]; exact hk.rounded (by omega))
      (cuts := cuts.deref) (by rw [deref_val]; exact hc)) fun b2 e2 => ?_
    by_cases b2t : b2 = true
    · rw [if_pos b2t]; exact go s.rounded hk.rounded d2 (fun x => x.2 f0) fun x => x.2 (e2.1 ‹_›)
    · rw [if_neg b2t]
      refine (spec_ok _).2 ⟨rfl, rfl, rfl, log _ _, ?_⟩
      unfold roundOn
      simp only [if_neg n2, if_neg (show ¬ (l.n = 3 ∧ falseSeeds X l h m ≠ []) from fun x => x.2 f0),
        if_pos (show l.n = 3 ∧ ¬ Audited X l h r m from ⟨h3, mt e2.2 ‹_›⟩)]
  · rw [if_neg bt]
    refine (spec_ok _).2 ⟨rfl, rfl, rfl, log _ _, ?_⟩
    unfold roundOn
    simp only [if_neg n2, if_pos (show l.n = 3 ∧ falseSeeds X l h m ≠ [] from ⟨h3, mt em.2 ‹_›⟩)]
    exact ⟨_, rfl, tells_names hl.task.group e5 sub rfl rfl rfl⟩
theorem reply_three {H : Here G} (hb : Beside H l h) : H.reply 3 = h[2]?.elim {} (·.2.2.2) := by
  rw [Here.reply, hb.past, List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h[2]? <;> rfl
theorem cutAll_parted {cuts} (hc : CutsAre l cuts m) (j) (hj : j ∈ l.task.partyList) : Parted l j (m j) :=
  hc.parted j (List.mem_append_left _ hj)
theorem Logged.move {s' : Preparer} (u : Logged X key z t parts s h) (e : s' = { s with follower := s'.follower, replies := s'.replies, ended := s'.ended }) :
    Logged X key z t parts s' h := by
  rw [e]; exact ⟨u.task, u.onKey, u.strings, u.nonces, u.seeds, u.commitments, u.digests⟩
theorem failed_back (T : Type) (a : coordinator.Failure) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
    T (core.convert.FromSame coordinator.Failure) (.Err a) = .ok (.Err a) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem is_early_eq (p : Batcher) : prepare.Prepare.is_early (either X) p = .ok (p.stage matches .Early _) := by
  unfold prepare.Prepare.is_early; cases p.stage <;> rfl
theorem least_keeps (so : Sound t) (hi : t.partyList.head? = some i) : i ∈ t.signers := by
  have := so.keepers_ge
  rw [← mem_sort (· ≤ ·), keepers_sort]
  obtain ⟨L, e⟩ := List.head?_eq_some_iff.1 hi
  rw [e, show #t.signers = (#t.signers - 1) + 1 by omega]; simp
theorem turn_early (S : Setting X key z t i parts AtF at') {k H} (h0 : s.due.val = []) (hc : Chain X key z t i parts h k l r)
    (hb : Beside H l h) (hf : AtF s.follower H (.early k)) (hl : Logged X key z t parts s h) (hk : Keeps t s h) (hr : Replied t s h)
    (hw : Hears t ms w) : coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ e =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w (noted e) (.early k l h r) ⦄ := by
  obtain ⟨E, W, -, st, ht, hp, lk, -⟩ := S.follows.early _ _ _ hf
  have C := hc.ends
  have L := C.link
  obtain rfl := L.task
  have so := S.sound
  have mx := so.max
  have B : Road.Batch l.task := by obtain ⟨K, e⟩ := S.batch; exact ⟨so.task, by rw [e]⟩
  have nw := batch_new B
  have hn : H.l.n = h.length := hb.link.n.trans L.count
  have home : l.task.committee = key.committee := by obtain ⟨K, e⟩ := S.batch; rw [e]; rfl
  have ro := home ▸ S.committee
  have tr : l.task.attempts ≠ 0 := so.attempts_ne.2 (by obtain ⟨K, e⟩ := S.batch; rw [e]; unfold kindOf; dsimp only; split <;> simp)
  have fl : FieldsAre { l with picks := H.l.picks } s.follower.early.ch.fields.val := hb.link.picked.fieldsAre rfl W.1.fields
  have gr : GroupIs s.follower.early.ch.group l.task := ht ▸ E.ch.group
  have ea : l.n < Road.lockAt l.task := by rw [← hb.link.n]; unfold Road.lockAt; simpa using lk
  have au (x : 3 ≤ h.length) := reply_three hb ▸ ht ▸ E.audit (hn ▸ x)
  have la (x : h.length = 3) : r = h[2]?.elim {} (·.2.2.2) := by
    rw [List.getElem?_eq_getElem (by omega)]
    exact (hc.last _ (by rw [List.getLast?_eq_getElem?, show h.length - 1 = 2 by omega]; exact List.getElem?_eq_getElem (by omega))).symm
  have R : Round X key z l.task parts l h r s := ⟨B, so, rfl, L.count, L.attempts, ea, hl.task, hl.onKey, hl.strings, gr, hp ▸ ht ▸ E.task, ht ▸ E.params,
    ⟨_, fl⟩, fun x => (au x).1, la, hk.coordinator⟩
  have ok : RoundOk l := roundOk_session so L.attempts
  have nc := R.fields_eq ▸ (words B ea.le).1
  have rl : s.replies.val.length = h.length := hr.length_eq
  have dl : s.digests.val.length = h.length := by simpa using congrArg List.length hl.digests
  have lt : h.length < 17 := by split at lk <;> omega
  unfold coordinator.Preparing.turn coordinator.Preparing.group prepare.Prepare.impl.early channel.Channel.impl.fields
  simp only [bind_tc_ok]
  refine spec_bind (to_vec_any _ field_clone _) fun fields ef => ?_
  rw [deref_val] at ef
  have ie : prepare.Prepare.is_early (either X) s.follower = Result.ok true := (is_early_eq _).trans (congrArg _ st)
  rw [group_clone, bind_tc_ok, ie, bind_tc_ok]
  refine spec_bind (take_spec (l := { l with picks := H.l.picks }) (roundOk_session so L.attempts) nc (by rw [deref_val, ef]; exact fl) gr (S := l.task.partyList)
    ⟨by rw [deref_val]; exact hl.task.group.old, fun j a => so.task.1 (mem_olds.1 a), sort_nodup _ _, List.length_pos_iff.1 (by have := so.olds_pos; omega), nw⟩ hw) fun c hc' => ?_
  change if (formal l w).Nonempty then ∃ f, c = .Err (.Found f) ∧ Tells l.task f (formal l w)
    else ∃ cuts : alloc.vec.Vec wire.Cut, c = .Ok cuts ∧ CutsAre l cuts.val (cutAll l w) at hc'
  unfold BatchRound
  by_cases fm : (formal l w).Nonempty
  · rw [if_pos fm] at hc'
    obtain ⟨y, rfl, hy⟩ := hc'
    simp only [core.result.Result.Insts.CoreOpsTry.branch, failed_back, bind_tc_ok, if_pos fm]
    exact (spec_ok _).2 ⟨y, rfl, hy _ ro, rfl, .inr ⟨hl.task, by simp only [noted]; omega, by simp only [noted]; omega⟩⟩
  rw [if_neg fm] at hc'
  obtain ⟨cuts, rfl, hc'⟩ := hc'
  have P := cutAll_parted hc'
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_true, if_neg fm, earlyRound_eq]
  generalize cutAll l w = m at hc' P
  refine spec_bind (early_spec R hl hk ⟨_, by rw [deref_val, ef]; exact fl⟩ hc' fun n3 => ?_) ?_
  · have h3 : h.length = 3 := L.count ▸ n3
    have F := C.chron.each 0 _ (List.getElem?_eq_getElem (by omega))
    have sa := E.salt (by omega)
    refine ⟨⟨B, so, rfl, n3, L.attempts, ?_, ?_, P, _, List.getElem?_eq_getElem (by omega), F.task, F.count, F.attempts, F.parted⟩,
      ⟨hb.link.rid ▸ E.session (by omega), hb.link.nu ▸ sa.1, ht ▸ E.widths⟩, fun x => by rw [← hb.link.nu] at x; simp [x] at sa⟩
    · rw [← hb.link.audited, (au h3.ge).2, la h3]
    · rw [la h3]; exact (au h3.ge).1.card.1
  rintro ⟨e, s1⟩ ⟨f1, f2, f3, lg, he⟩
  dsimp only at f1 f2 f3 lg he
  rw [uncurry_apply_pair]
  have wf := word_fits R m
  generalize hword : wordAt X key l h r (z l.n) m = word at *
  have ses (x : l.n ≠ 0) : bytes s.follower.early.ch.session.val = l.sid := hb.link.rid ▸ E.ch.session (hb.link.n ▸ x)
  have dis (s' : Preparer) (l₁) (e1 : s' = { s1 with follower := s'.follower, ended := true }) (n2 : 2 ≤ l.n)
      (e2 : l₁ = l ∨ l₁ = (tookAt X l (viewOn l h m word)).1) (e3 : s'.follower.early.ch.session = s.follower.early.ch.session) :
      Discloses X key z l.task i parts s' l₁ (h ++ [(l, m, viewOn l h m word, (tookAt X l (viewOn l h m word)).2.1)]) := by
    refine ⟨lg.move (by rw [e1]), ⟨h, k, l, r, m, hc, P, n2, hb.link.n ▸ lk, by rw [hword], hword ▸ e2⟩, ?_, ?_⟩
    · rw [List.dropLast_concat, Replied, e1]; dsimp only; rw [f2]; exact hr
    · rw [e3, ses (by omega)]
      rcases e2 with rfl | rfl
      · rfl
      · simp [tookAt, show l.n ≠ 0 by omega]
  have four (n1 : ¬ (l.n = 3 ∧ falseSeeds X l h m ≠ [])) (v c) : ∀ y ∈ (h ++ [(l, m, v, c)])[3]?, (h ++ [(l, m, v, c)]).length = 4 →
      falseSeeds X y.1 ((h ++ [(l, m, v, c)]).take 3) y.2.1 = [] := by
    intro y hy h4
    have h3 : h.length = 3 := by simpa using h4
    rw [← h3, List.getElem?_concat_length] at hy
    cases hy
    rw [← h3, List.take_left' rfl]
    exact not_not.1 fun x => n1 ⟨L.count.trans h3, x⟩
  unfold roundOn at he ⊢
  dsimp only at he ⊢
  by_cases c1 : l.n = 2 ∧ ¬ (typed l.task h).SquaresOk l.task fun j => (m j).body l.task j
  · simp only [if_pos c1] at he ⊢
    subst he
    simp only [failed_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, dis _ _ rfl c1.1.ge (.inl rfl) (congrArg (·.early.ch.session) f1), four (by omega) _ _⟩
  by_cases c2 : l.n = 3 ∧ falseSeeds X l h m ≠ []
  · simp only [if_neg c1, if_pos c2] at he ⊢
    obtain ⟨y, rfl, hy⟩ := he
    simp only [failed_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, hy _ ro, rfl, .inl ⟨_, _, dis _ _ rfl (by omega) (.inl rfl) (congrArg (·.early.ch.session) f1)⟩⟩
  by_cases c3 : l.n = 3 ∧ ¬ Audited X l h r m
  · simp only [if_neg c1, if_neg c2, if_pos c3] at he ⊢
    subst he
    simp only [failed_back, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, rfl, dis _ _ rfl (by omega) (.inl rfl) (congrArg (·.early.ch.session) f1), four c2 _ _⟩
  have er := earlyRound_eq X key l h r (z l.n) m
  rw [hword, roundOn, if_neg c1, if_neg c2, if_neg c3] at er
  simp only [if_neg c1, if_neg c2, if_neg c3] at he ⊢
  obtain ⟨out, rfl, ho, kp⟩ := he
  have cu := formed_cuts ok (short_session so L.attempts) (fun j hj => P j (parties_olds nw ▸ hj)) wf
    ((typed l.task h).gives l.task (l.n + 1) fun j => (m j).body l.task j) l.party
  rw [formedAll_eq nc] at cu
  change (l.cut (viewOn l h m word).common ((viewOn l h m word).own l.party)).isSome ∧ (viewOn l h m word).common.length < 2 ^ 32 ∧ _ at cu
  generalize viewOn l h m word = v at *
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 cu.1
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := took_alike (X := X) hb.link nw tr hx
  simp only [bind_tc_ok]
  refine spec_bind (shared_spec out (by rw [← bytes_length, ho.1]; exact cu.2.1) mx) fun y ey => ?_
  rw [f1]
  refine spec_bind (S.follows.round _ _ _ y.deref v.common _ x hf (by rw [deref_val, ey, ho.1]; rfl) t1) ?_
  rintro ⟨e, p⟩ he
  have sp : H.SpentAt X x ↔ l.n = 2 ∧ ¬ Served (X.gOf "audit" [(tookAt X l v).1.sid, (tookAt X l v).2.2.word]) l.task.audits l.task.candidates 0 := by
    rw [Here.SpentAt, hb.link.n, ht, t2]
    exact ⟨fun a => ⟨a.1, t4 a.1 ▸ a.2.2⟩, fun a => ⟨a.1, tr, (t4 a.1).symm ▸ a.2⟩⟩
  simp only [t3, sp] at he
  rw [uncurry_apply_pair]
  have stop (n2 : 2 ≤ l.n) (u : (∃ a, e = .Err a) ∧ (H.l.n ≠ 0 → p.early.ch.session = s.follower.early.ch.session)) :
      ∃ a, e = .Err a ∧ CoordinatorAt X key z l.task i parts AtF { s1 with follower := p, ended := true }
        (.discloses (tookAt X l v).1 (h ++ [(l, m, v, (tookAt X l v).2.1)])) :=
    have ⟨⟨a, e⟩, u⟩ := u; ⟨a, e, rfl, dis _ _ rfl n2 (.inr rfl) (u (by rw [hb.link.n]; omega)), four c2 _ _⟩
  by_cases c4 : l.n = 2 ∧ ¬ Served (X.gOf "audit" [(tookAt X l v).1.sid, (tookAt X l v).2.2.word]) l.task.audits l.task.candidates 0
  · simp only [if_pos c4] at he ⊢
    obtain ⟨a, rfl, u⟩ := stop c4.1.ge he
    exact (spec_ok _).2 ⟨rfl, u⟩
  simp only [if_neg c4] at he ⊢
  cases g : k (tookAt X l v).2.1 (tookAt X l v).2.1.list with
  | fail =>
    rw [g] at he
    obtain ⟨a, rfl, u⟩ := stop (by by_contra c; obtain ⟨_, _, u⟩ := hc.flies B (by have := L.count; omega) _ _; rw [g] at u; cases u) he
    exact (spec_ok _).2 ⟨rfl, u⟩
  | done => rw [g] at he; exact he.elim
  | ask q => exact q.elim
  | send sm k' =>
    rw [g] at he
    obtain ⟨H', T, -, he⟩ := he
    have ch := hc.next P er (fun n2 => not_not.1 fun x => c4 ⟨n2, x⟩) g
    have z0 : (H.linkAt X x v.common).attempts = 0 := hb.link.attempts.trans L.attempts
    have be : Beside (H'.sent' sm) (tookAt X l v).1 (h ++ [(l, m, v, (tookAt X l v).2.1)]) :=
      ⟨(t5 z0).same (Took.same T sm) z0, by show H'.past = _; rw [T.past, t3, hb.past]; simp⟩
    split_ifs at he
    · obtain ⟨⟨o, rfl⟩, a1, κ, a2, a3⟩ := he (by
        rw [hb.link.party, L.party]
        exact least_keeps so S.least)
      obtain ⟨-, -, -, ne, -, -, -, n16, -⟩ := S.follows.late _ _ _ a3 nofun
      have n15 : 16 ≤ h.length + 1 := by
        rw [be.link.n] at n16
        change l.n + 1 = _ at n16
        have := L.count
        split at n16 <;> omega
      have ie : prepare.Prepare.is_early (either X) p = Result.ok false := (is_early_eq p).trans (congrArg _ (Bool.eq_false_iff.2 ne))
      simp only [ie, bind_tc_ok, Bool.false_eq_true, if_false]
      refine (spec_ok _).2 ⟨out, rfl, ho, rfl, f3 ▸ h0, ch, _, be, .inr ⟨κ, a2, a3, ⟨kp.1, kp.2⟩, lg.task, lg.onKey, rfl, ?_, by simpa using n15, ?_⟩⟩
      · have := congrArg List.length lg.digests
        simp only [List.length_map, List.length_append, List.length_singleton] at this
        exact this ▸ n15
      · rw [List.getElem?_append_left (by omega)]; exact a1 ▸ (au (by omega)).1
    · obtain ⟨o, rfl, -, -, a3⟩ := he
      obtain ⟨-, -, -, ye, -⟩ := S.follows.early _ _ _ a3
      have ie : prepare.Prepare.is_early (either X) p = Result.ok true := (is_early_eq p).trans (congrArg _ ye)
      simp only [ie, bind_tc_ok, if_true, reply_clone]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [f2]; omega)) fun rs ers => (spec_ok _).2
        ⟨out, rfl, ho, rfl, f3 ▸ h0, ch, _, be, .inl ⟨a3, lg.move rfl, ⟨kp.1, kp.2⟩, ?_⟩⟩
      show List.Forall₂ _ rs.val _
      rw [ers, f2]; exact List.rel_append hr (.cons ho .nil)
end Refine.Moulin.Coordinator
