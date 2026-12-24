import Refine.MoulinHelped.Proof.Batch.Steps
import Refine.MoulinHelped.Proof.Prepare.Early
open Common Refine.Moulin MoulinHelped
/-! # Sending a message of a batch before the commit point, and the commit -/
noncomputable section
namespace Refine.Helped.Prep
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Circ
open Refine.Helped.Plain (sent_l word_spec)
variable {G : Setup} {X : Tables} {role : Role} {P : Type} {inst : prepare.Program P} {s : prepare.Prepare P} {H : Here G} {key : KeyInfo}
  {e : prepare.Early}

/-- The parts that no round changes while the batch runs. -/
structure Same (s s' : prepare.Prepare P) : Prop where
  (key : s'.key = s.key) (share : s'.share = s.share) (shareQ : s'.share_q = s.share_q) (draw : s'.draw = s.draw)
theorem early_sent (h : EarlyBut X role e H) (S : Outgoing G (PartyState G)) {e' : prepare.Early} (ht : BatchTaskIs e'.task H.l.task H.l.parts)
    (hp : e'.params = e.params) (hs : e'.seeds = e.seeds) (hd : e'.dithers = e.dithers) (ha : e'.audit = e.audit) : EarlyBut X role e' (H.sent' S) :=
  ⟨ht, hp ▸ h.params, h.early, hs ▸ h.seeds, h.seedsSized, hd ▸ h.session, hd ▸ h.salt, hd ▸ h.widths, h.named, h.keyed, h.dith, ha ▸ h.audit, h.long⟩
theorem length_flat {α : Type} {l : List α} {f : α → Bytes} {n : ℕ} (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = n * l.length := by
  rw [List.length_flatMap, List.map_congr_left h]; simp [Nat.mul_comm]
theorem sized_sent (he : EarlyIs X role e H) (hb : IsBatch H.l.task key) (h0 : H.l.n ≠ 0) (hn : H.l.n < lockAt H.l.task) {S : Outgoing G (PartyState G)}
    (hs : S.step = .other) : (H.sent' S).Sized X := fun f hf hm hk => by
  obtain ⟨a1, a2, a3, -, a5, -, a7, a8, -⟩ := sent_l H hs
  rw [a5, Plain.fields_at he] at hf
  rcases (rounds_facts hb _ hn).2.2.2.2.2 h0 f hf hk with ⟨n1, rfl⟩ | ⟨n3, rfl⟩
  · simp only [Here.entryAt, entryShape, a3, n1, one_ne_zero, if_false, if_true, routeOf, reduceCtorEq, shapeSize, a1, a2]
    rw [length_flat (n := 192) fun _ _ => by simp [Stream.read]]; simp
  · obtain ⟨hA, e⟩ := he.audit (by omega)
    have sz := he.seedsSized
    rw [a2] at hm
    rw [if_pos ((mem_sort _).1 hm)] at sz
    simp only [Here.entryAt, entryShape, a3, n3, routeOf, reduceCtorEq, shapeSize, a1, a7, a8, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    rw [length_flat (n := 64) fun c hc => ?_, length_sort, e, hA.card.1]; · simp
    have : c < H.seeds.length := by rw [sz.1]; exact mem_range.1 (hA.card.2 (e ▸ (mem_sort _).1 hc))
    rw [List.getD_eq_getElem _ _ this]; exact sz.2 _ (List.getElem_mem _)
theorem key_field {g : group.Group} {l : Link G} (hg : GroupIs g l.task) (hn : l.n = 1) {c : wire.Field} (hc : FieldIs l c (.toCoordinator l.task.partyList []))
    (n : Usize) (en : n.val = (partyList l.task).length) : prepare.Prepare.send_loop ⟨0#usize, n⟩ g c ⦃ c' => FieldIs l c' (.octets l.task.partyList) ⦄ := by
  have sz := hg.sound.size_le
  have cm : channel.COMMITMENT.val = 192 := by unfold channel.COMMITMENT; rfl
  have l0 := hc.entry.length_eq
  unfold prepare.Prepare.send_loop
  refine span_loop _ (fun k (c' : wire.Field) => c' = { c with entry := c'.entry } ∧ c'.entry.val.length = n.val ∧ ∀ p (h : p < c'.entry.val.length)
      (h' : p < (partyList l.task).length), ShapesAre c'.entry.val[p].val (if p < k then [.inr (192 * (l.task.partners (partyList l.task)[p]).length)] else []))
    _ _ _ _ (by simp) ⟨rfl, by omega, fun p h h' => (List.forall₂_iff_get.1 hc.entry).2 p h h'⟩ (fun k it it' c' _ hk e I => ?_) fun it it' c' e I => ?_
  · obtain ⟨q, ln, I⟩ := I
    have e0 : c'.entry.val[k.val].val = [] := by have := I k.val (by omega) (by omega); rw [if_neg (by omega)] at this; exact List.forall₂_nil_right_iff.1 this
    unfold prepare.Prepare.send_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨v, back, hv, hback⟩
    refine spec_bind (hg.partners_spec (List.getElem_mem (show k.val < (partyList l.task).length by omega)) (hg.sound.placeOf_at _).symm) fun v1 h1 => ?_
    have lp : v1.val.length = (l.task.partners (partyList l.task)[k.val]).length := by simpa [nats, placesOf] using congrArg List.length h1
    have lb : v1.val.length ≤ 256 := by
      rw [lp]; exact ((hg.sound.partners_nodup.1.subperm partners_sub).length_le).trans sz
    step as ⟨i2, h2⟩; step as ⟨v2, h3⟩
    refine spec_bind (push_eq v v2 (by rw [hv, e0]; simp)) fun v3 h4 => (spec_ok _).2 ⟨_, rfl, by rw [q], by simp [hback, ln], fun p h h' => ?_⟩
    simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_set]
    split
    · next c => subst c; rw [if_pos (by omega), h4, hv, e0]; exact .cons (by rw [← lp, ← cm]; show OctetsIs _ _; simpa [h2] using h3) .nil
    · have := I p (by simpa [hback] using h) h'
      simpa only [show p < k.val + 1 ↔ p < k.val by omega] using this
  · obtain ⟨q, ln, I⟩ := I
    unfold prepare.Prepare.send_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [q]
    refine ⟨hc.route, trivial, hc.senders, List.forall₂_iff_get.2 ⟨by dsimp only; omega, fun p h h' => ?_⟩, hc.targets, hc.given⟩
    have := I p h h'; rw [if_pos (by omega)] at this
    simpa [entryShape, hn] using this
theorem flies_sent (he : EarlyIs X role e H) (hb : IsBatch H.l.task key) (h0 : H.l.n ≠ 0) (hn : H.l.n < lockAt H.l.task) {S : Outgoing G (PartyState G)}
    (hs : S.step = .other) (h : ∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ S.echo) : Flies role (H.sent' S) := by
  obtain ⟨a1, a2, a3, -, a5, -⟩ := sent_l H hs
  refine ⟨roundOk_session he.ch.group.sound he.early.2.1 (.inl hb.new), fun r _ => ⟨h0, he.keyed r⟩, by rw [a5]; exact h, fun _ w x m => ?_⟩
  rw [a5, Plain.fields_at he] at m; exact absurd m ((rounds_facts hb _ hn).2.1 w x)
/-- The message of the program leaves, in round 2 with the commitments to the session keys and the coordinator's string. -/
theorem send_spec (he : EarlyIs X role s.early H) (hb : IsBatch H.l.task key) (h0 : H.l.n ≠ 0) (hn : H.l.n < lockAt H.l.task)
    {S : Outgoing G (PartyState G)} {m} (hs : S.step = .other) (hp : PartIs X role (H.sent' S) (S.body H.own) (programFields H.l) m) (hq : S.spread = false)
    (hr : role = .live → (H.sent' S).ReadsBack X) (hc : ∀ f ∈ H.l.fields, isTagged f → ∀ j ∈ f.sources H.l.task H.l.party, j ∈ S.echo) :
    prepare.Prepare.send (X := X.ext) inst s m ⦃ z => bytes z.1.val = sentAt X role (H.sent' S) (S.body H.own) ∧ Same s z.2 ∧ z.2.stage = s.stage ∧
      z.2.early.audit = s.early.audit ∧ Waiting' X role key z.2.early (H.sent' S) ⦄ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := sent_l H hs
  obtain ⟨f0, -, -, f1, -⟩ := rounds_facts hb _ hn
  rw [← Plain.fields_at he] at f0 f1
  have rd := Plain.round_at he
  have fl := flies_sent he hb h0 hn hs hc
  have ch' : ChannelIs role true 0 s.early.ch (H.sent' S) := he.ch.sending ..
  have fin : ∀ (m' : alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) (tk : committee.Task) (lt), BatchTaskIs tk H.l.task H.l.parts →
      PartIs X role (H.sent' S) (S.body H.own) H.l.fields m' →
      (do let (v, c) ← channel.Channel.send (X := X.ext) s.early.ch m'
          ok (v, { s with early := { s.early with ch := c, task := tk }, late := lt })) ⦃ z =>
        bytes z.1.val = sentAt X role (H.sent' S) (S.body H.own) ∧ Same s z.2 ∧ z.2.stage = s.stage ∧ z.2.early.audit = s.early.audit ∧
        Waiting' X role key z.2.early (H.sent' S) ⦄ := fun m' tk lt ht hm' => by
    have mi : MessageIs X role (H.sent' S) (H.sent' S).l.last m' := PartIs.message X (a5 ▸ hm')
    refine spec_bind (ch'.send_spec fl (fun _ => sized_sent he hb h0 hn hs) mi) fun ⟨v, c⟩ ⟨q1, q2⟩ => (spec_ok _).2 ?_
    dsimp only at q2; subst q2
    refine ⟨q1, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, early_sent he.toEarlyBut S ht rfl rfl rfl rfl, hb, ?_, ⟨mi, a5 ▸ f0⟩, fl, hr, hq, hn⟩
    rw [show keysStand role (H.sent' S) = true by simp [keysStand, a3, h0]]; exact ch'.fields _ _
  obtain ⟨fields, entries⟩ := m
  unfold prepare.Prepare.send
  simp only [Std.uncurry_apply_pair]
  by_cases n1 : H.l.n = 1
  swap
  · have : ¬ s.early.ch.round = 2#usize := by scalar_tac
    simp only [if_neg this, bind_tc_ok, Std.uncurry_apply_pair]
    exact fin _ _ _ he.task (by rwa [programFields, if_neg n1] at hp)
  have r2 : s.early.ch.round = 2#usize := UScalar.eq_of_val_eq (by rw [rd, n1]; rfl)
  rw [programFields, if_pos n1] at hp
  have ln : fields.val.length ≤ 8 ∧ entries.val.length ≤ 8 := by
    have := fl.ok.few; have l := hp.lengths; rw [a5] at this
    simp only [List.length_dropLast] at l; omega
  simp only [if_pos r2, he.task.unsealed, Bool.false_eq_true, if_false, bind_tc_ok, Std.uncurry_apply_pair, Std.lift, Moulin.secret_deref, Moulin.secret_new, empty_eq]
  refine spec_bind he.ch.group.olds_spec fun v hv => spec_bind (plain_spec (l := (H.sent' S).l) (f := .toCoordinator H.l.task.partyList []) he.ch.group rfl rfl
    (by rw [deref_val]; exact hv) fun _ _ => .nil) fun c hc' => spec_bind he.ch.group.size_spec fun n en =>
    spec_bind (key_field (l := (H.sent' S).l) he.ch.group n1 hc' n en) fun c1 hc1 => spec_bind he.ch.session_keys_spec fun keys hk =>
    spec_bind (push_eq _ _ (by omega)) fun fields2 g2 => ?_
  have tail : ∀ (y : alloc.vec.Vec U8), (role ≠ .follower → bytes y.val = (H.sent' S).entryAt X (S.body H.own) (.octets H.l.task.partyList)) →
      (do let entries2 ← alloc.vec.Vec.push entries y
          let v2 ← pack.Vector.bytes 64#usize
          let f ← wire.Field.plain s.early.ch.group .Word (Std.Array.empty Usize).to_slice (Array.make 1#usize [v2]).to_slice
          let fields4 ← alloc.vec.Vec.push fields2 f
          let entries4 ← alloc.vec.Vec.push entries2 (alloc.vec.Vec.new U8)
          let (v, c) ← channel.Channel.send (X := X.ext) s.early.ch (fields4, entries4)
          ok (v, { s with early := { s.early with ch := c, task := { s.early.task with sealed := false } }, late := s.late })) ⦃ z =>
        bytes z.1.val = sentAt X role (H.sent' S) (S.body H.own) ∧ Same s z.2 ∧ z.2.stage = s.stage ∧ z.2.early.audit = s.early.audit ∧
        Waiting' X role key z.2.early (H.sent' S) ⦄ := fun y hy => by
    refine spec_bind (push_eq _ _ (by omega)) fun e2 k2 => ?_
    step as ⟨v2, h2⟩
    refine spec_bind (word_spec (l := (H.sent' S).l) he.ch.group (f := .word 64) rfl fun _ => ⟨rfl, h2⟩) fun f hf =>
      spec_bind (push_eq _ _ (by simp [g2]; omega)) fun f4 g4 => spec_bind (push_eq _ _ (by simp [k2]; omega)) fun e4 k4 => ?_
    have T := he.task
    refine fin (f4, e4) _ _ ⟨T.batch, T.group, T.attempts, T.extra, T.audits, T.params, T.few, T.parts, rfl⟩ ?_
    rw [f1 n1]
    simpa [a1] using (hp.push hc1 (fun r _ => hy r) (m' := (fields2, e2)) g2 k2).push hf (fun _ m => by simp [Field.senders] at m) (m' := (f4, e4)) g4 k4
  step as ⟨b1, hb1⟩
  have runs : role ≠ .follower → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64 := fun r j hj => he.ch.runs_length r hj
  have en' : role ≠ .follower → commitmentsAt X H.l.task H.l.sid H.l.party (bytes (show alloc.vec.Vec U8 from keys).val) =
      (H.sent' S).entryAt X (S.body H.own) (.octets H.l.task.partyList) := fun r => by
    rw [hk, if_pos ⟨r, rfl⟩]; exact commitments_entry (H := H.sent' S) n1 (runs r) _ _
  split
  · next c =>
    refine tail _ fun r => ?_
    have k0 : (show alloc.vec.Vec U8 from keys).val = [] := List.isEmpty_iff.1 (hb1 ▸ c)
    have : H.l.task.partners H.l.party = [] := by
      have := congrArg List.length hk
      rw [k0, if_pos ⟨r, rfl⟩, length_flat (runs r)] at this
      exact List.eq_nil_of_length_eq_zero (by have : 0 = 64 * _ := this; omega)
    rw [← en' r, commitmentsAt, this]; rfl
  · next c =>
    have r : role ≠ .follower := fun r => c (by
      rw [if_neg fun a => a.1 r] at hk
      rw [hb1]; exact List.isEmpty_iff.2 (List.map_eq_nil_iff.1 hk))
    refine spec_bind (key_commitments_spec he.ch.group _ he.ch.member (he.ch.me_eq r) (by
      have := congrArg List.length hk
      rw [if_pos ⟨r, rfl⟩, length_flat (runs r), bytes_length] at this
      rw [deref_val]; exact this.ge)) fun v3 h3 => tail v3 fun _ => ?_
    rw [h3, deref_val, he.ch.session h0]; exact en' r
/-- The commit point: the echo leaves, and a party that holds no output ends. -/
theorem commit_spec (he : EarlyIs X role s.early H) (hb : IsBatch H.l.task key) (h0 : H.l.n ≠ 0) {S : Outgoing G (PartyState G)}
    (hs : S.step matches .commit) (hf : H.l.fields = [.echo "locked" H.l.task.partyList (H.l.task.holders.sort (· ≤ ·))]) (h1 : S.lists = false)
    (h2 : H.l.party ∈ H.l.task.holders → S.echo = H.l.task.parties) (o : prepare.Outputs) :
    prepare.Prepare.commit (X := X.ext) inst s o ⦃ z => Same s z.2 ∧ z.2.early.audit = s.early.audit ∧ z.2.early.task = s.early.task ∧
      z.2.early.params = s.early.params ∧ ∃ v, bytes v.val = sentAt X role (H.sent' S) (S.body H.own) ∧
      if role ≠ .follower ∧ H.l.party ∉ H.l.task.holders then z.1 = .Done none v ∧ z.2.stage = s.stage
      else z.1 = .Send v ∧ z.2.stage = .Committed o ∧ ChannelIs role false 0 z.2.early.ch (H.sent' S) ∧ Waits X role z.2.early.ch (H.sent' S) ∧
        Flies role (H.sent' S) ⦄ := by
  have T := he.ch.group.sound
  obtain ⟨body, echo, lists, spread, step, u, v⟩ := S
  cases step <;> simp at hs
  generalize eS : (⟨body, echo, lists, spread, .commit, u, v⟩ : Outgoing G (PartyState G)) = S at *
  have a5 : (H.sent' S).l.fields = H.l.fields := by rw [← eS]; rfl
  have a4 : (H.sent' S).l.picks = [] := by rw [← eS]; rfl
  have fl : Flies role (H.sent' S) := ⟨roundOk_session T he.early.2.1 (.inl hb.new), fun r _ => ⟨h0, he.keyed r⟩, fun f m _ j hj => by
      rw [a5, hf, List.mem_singleton] at m; subst m
      obtain ⟨j1, j2⟩ := List.mem_filter.1 hj
      have : H.l.party ∈ H.l.task.holders := (mem_sort _).1 (List.mem_of_mem_erase (of_decide_eq_true j2))
      show j ∈ S.echo; rw [h2 this]; exact mem_olds.1 j1,
    fun _ w x m => by rw [a5, hf] at m; simp at m⟩
  have ch' : ChannelIs role false 0 _ (H.sent' S) := (he.ch.sending (S.body H.own) S.echo S.lists S.spread S.step).erase
  unfold prepare.Prepare.commit
  simp only [erase_eq, Moulin.secret_new, Std.lift, bind_tc_ok, empty_eq]
  refine spec_bind (echo_spec (l := (H.sent' S).l) he.ch.group (w := "locked") (F := []) (by rw [a4]; decide +kernel) .nil) fun f hf' =>
    spec_bind (message_one X (role := role) (H := H.sent' S) (b := (H.sent' S).l.last) (a5.trans hf) hf' fun _ _ => by simp [Here.entryAt, echo_entry, MoulinHelped.pack])
      fun p hp => spec_bind (ch'.send_spec fl (fun _ => sized_of_values fun f m => by rw [a5, hf, List.mem_singleton] at m; subst m; simp) hp)
      fun ⟨v, c⟩ ⟨q1, q2⟩ => ?_
  dsimp only at q2; subst q2
  have ch2 := ch'.fields p.1 p.2
  have go : ∀ (c : ¬ (role ≠ .follower ∧ H.l.party ∉ H.l.task.holders)) (sd), (ok (.Send v, { s with
      early := { s.early with ch := { s.early.ch with session_keys := alloc.vec.Vec.new U8, fields := p.1, listed := p.2 }, seeds := sd },
      stage := .Committed o }) : Result (moulin_majority.Step (Option sign.Batch) × prepare.Prepare P)) ⦃ z => Same s z.2 ∧ z.2.early.audit = s.early.audit ∧
      z.2.early.task = s.early.task ∧ z.2.early.params = s.early.params ∧ ∃ v, bytes v.val = sentAt X role (H.sent' S) (S.body H.own) ∧
      if role ≠ .follower ∧ H.l.party ∉ H.l.task.holders then z.1 = .Done none v ∧ z.2.stage = s.stage
      else z.1 = .Send v ∧ z.2.stage = .Committed o ∧ ChannelIs role false 0 z.2.early.ch (H.sent' S) ∧ Waits X role z.2.early.ch (H.sent' S) ∧
        Flies role (H.sent' S) ⦄ := fun c sd =>
    (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, v, q1, (if_neg c).mpr ⟨rfl, rfl, ch2, ⟨hp, by rw [a5, hf]; simp⟩, fl⟩⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind ch2.is_party fun b eb => ?_
  by_cases r : role = .follower
  · rw [eb, if_neg (by simp [r])]; exact go (fun c => c.1 r) _
  rw [eb, if_pos (by simpa using r)]
  refine spec_bind (position_last _ _) fun i hi => ?_
  have inn : i.val < (nats s.early.ch.group.holders.val).length ↔ H.l.party ∈ H.l.task.holders := by
    rw [hi, deref_val, lastAt_lt, he.ch.group.holders]
    show s.early.ch.me.val ∈ _ ↔ _
    rw [he.ch.me_eq r, placeOf_mem he.ch.member, mem_sort]
  have le : i.val ≤ (nats s.early.ch.group.holders.val).length := by
    rw [hi, deref_val]; rcases lastAt_aux (nats s.early.ch.group.holders.val) s.early.ch.me.val _ _ with a | a
    · exact a.1.le
    · exact a.1.le
  simp only [nats, List.length_map] at inn le
  split
  · next c =>
    have : H.l.party ∉ H.l.task.holders := fun k => by have := inn.2 k; scalar_tac
    exact (spec_ok _).2 ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, v, q1, (if_pos ⟨r, this⟩).mpr ⟨rfl, rfl⟩⟩
  · next c => exact go (fun k => k.2 (inn.1 (by scalar_tac))) _
end Refine.Helped.Prep
