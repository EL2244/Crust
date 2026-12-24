import Refine.Gyre.Proof.StepApi
import Refine.Gyre.Proof.Links
import Refine.Gyre.Proof.Wire
/-! # The small steps of a member: counts, topics, tags, shown shares, openings, challenges and requests

Each lemma says which fields of the Rust member change and how the reply reads, against `Gyre.Party.Member`. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust
open _root_.Gyre
variable [X : gyre.Ext] {O : Party.Oracles}

/-- What a member needs to tag, show and open: its links, batch, view and record read as those of `y` and `r`. -/
structure Talks (O : Party.Oracles) (x : member.Member) (y : Party.Member) (r : Party.Run) (p : Bool) : Prop where
  (links : LinksIs O x.links y r p) (sid : bytes x.shape.session.val = y.batch.sid) (view : bytes x.view.val = r.view)
  (who : committee x.task.committee = y.task.who) (f : x.shape.f.val = y.batch.f) (small : x.task.committee.f.val ≤ 64)
  (fsmall : y.batch.f ≤ 64)
  (members : r.members.length ≤ 128 ∧ ∀ i ∈ r.members, 1 ≤ i ∧ i ≤ 128 ∧ i ≤ x.task.committee.keys.val.length)

theorem tb_vec_from_read {T : Type} (s : alloc.vec.Vec T) (a : Usize) (hl : a.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ t => t.val = s.val.drop a.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨a⟩ s.slice hl) fun _ h => h.1
theorem tb_slice_to_read {T : Type} (s : Slice T) (b : Usize) (hl : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨b⟩ ⦃ t => t.val = s.val.take b.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨b⟩ s hl) fun _ h => h.1
@[simp] theorem tb_branch_ok {T E : Type} (x : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = .ok (.Continue x) := rfl
@[simp] theorem tb_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = .ok (.Break (.Err e)) := rfl
@[simp] theorem tb_residual_err (T : Type) (e : message.Abort) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame message.Abort)
      (.Err e) = .ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem zeros64 : Rust.bytes (Array.repeat 64#usize 0#u8).val = Party.zeros 64 := by rfl
/-- A member that has passed its test talks as `y` and `r`. -/
theorem talks_mk {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (hb : Base O keyed x y)
    (hj : Joined x y) (hl : LinksIs O x.links y r p) (hv : bytes x.view.val = r.view) : Talks O x y r p := by
  have hv' := hb.valid.1
  obtain ⟨f1, fT, Tn, n128, -⟩ := hv'
  have hwho : committee x.task.committee = y.task.who := hb.task.who.symm
  rw [← hwho] at fT Tn n128 f1
  have lim : ∀ i ∈ r.members, 1 ≤ i ∧ i ≤ 128 ∧ i ≤ x.task.committee.keys.val.length := by
    intro i hi
    have h1 := hj.within i (hl.listed i hi)
    rw [← hwho] at h1
    simp only [Party.Committee.all, Party.upTo, List.mem_range'_1] at h1
    have : (committee x.task.committee).keys.length = x.task.committee.keys.val.length := by simp [committee, strings]
    omega
  refine ⟨hl, hj.shape.sid, hv, hwho, hj.shape.f, by simpa [committee] using (by omega : (committee x.task.committee).f ≤ 64),
    by rw [hj.f, ← hwho]; omega, ?_, lim⟩
  have hnd : r.members.Nodup := hl.rising.imp (fun h => ne_of_lt h)
  rw [← List.toFinset_card_of_nodup hnd]
  calc r.members.toFinset.card ≤ (Finset.Icc 1 128).card :=
        Finset.card_le_card fun i hi => by
          rw [List.mem_toFinset] at hi; have := lim i hi; simp only [Finset.mem_Icc]; omega
    _ = 128 := by simp
/-- A running member that has passed its test talks as `y` and `r`. -/
theorem talks_of {keyed : Bool} {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (hi : Inv O keyed x y)
    (hp : y.phase = .running r) (hl : LinksIs O x.links y r p) (hv : bytes x.view.val = r.view) : Talks O x y r p := by
  obtain ⟨hb, hph⟩ := hi
  unfold Phase at hph; rw [hp] at hph
  exact talks_mk hb hph.1 hl hv
omit X in
theorem opened_length {y : Party.Member} {r : Party.Run} {kind : ℕ} {w : List Fq} {b : Bytes} {u : List Fq}
    (e : y.opened O r kind w b = some u) : u.length = w.length := by
  unfold Party.Member.opened at e
  revert e
  cases Party.parties b 0 r.members with
  | none => simp [Bind.bind, Option.bind]
  | some base =>
    simp only [Bind.bind, Option.bind]
    split_ifs
    · simp
    · cases Party.Member.proofs r b (1 + y.task.who.f + y.task.who.f * Party.packedLen w.length) with
      | none => simp
      | some l =>
        simp only
        cases List.mapM (fun k => Party.unpack b (1 + y.task.who.f + k * Party.packedLen w.length) w.length) (List.range y.task.who.f) with
        | none => simp
        | some v =>
          simp only
          split_ifs
          · intro e; simp only [Option.some.injEq] at e; rw [← e]; simp [Party.through]
          · simp
@[step] theorem count_is (x : member.Member) (kind : U8) :
    member.Member.count x kind ⦃ v => bytes v.val = byte kind :: Party.word x.seen.val ⦄ := by
  unfold member.Member.count
  simp only [lift, bind_tc_ok]
  have big := Rust.usize_big
  refine spec_mono (extend_spec _ _ ?_) fun v hv => ?_
  · simp [alloc.slice.Slice.into_vec, Array.make, core.num.U32.to_le_bytes, Std.Array.to_slice]; omega
  · rw [hv, Rust.bytes_append, show (core.num.U32.to_le_bytes x.seen).to_slice.val = (core.num.U32.to_le_bytes x.seen).val by simp,
      Rust.u32_to_le]
    rfl
theorem count_spec : CountSpec := count_is
theorem topic_is (x : member.Member) (kind : U8) :
    member.Member.topic x kind ⦃ t => t.kind = kind ∧ t.session = x.shape.session ∧
      t.view = if kind.val = 7 then Array.repeat 64#usize 0#u8 else x.view ⦄ := by
  unfold member.Member.topic
  split
  · rename_i h; simp [h, message.ON_VOTE]
  · rename_i h; simp only [spec_ok, true_and]; rw [if_neg]; intro e; apply h; exact UScalar.eq_of_val_eq (by simpa [message.ON_VOTE] using e)
theorem topic_spec {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (h : Talks O x y r p) (kind : U8) :
    member.Member.topic x kind ⦃ t => TopicIs t y r kind.val ⦄ := by
  refine spec_mono (topic_is x kind) fun t ⟨h1, h2, h3⟩ => ⟨by rw [h1], by rw [h2, h.sid], ?_⟩
  rw [h3]
  split
  · exact zeros64
  · exact h.view
/-- Tags on a statement, which the member remembers. -/
@[step] theorem vouch_spec (hA : Answers O) {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (h : Talks O x y r p)
    (out : alloc.vec.Vec U8) (kind : U8) (body : Array U8 64#usize) (hout : out.val.length < 2 ^ 31) :
    member.Member.vouch x out kind body ⦃ x' o => ∃ st : Array U8 64#usize,
      bytes st.val = y.statement O r kind.val (bytes body.val) ∧
      bytes o.val = bytes out.val ++ (y.vouch O r kind.val (bytes body.val)).1 ∧
      x' = { x with stated := some st, earlier := x.stated } ⦄ := by
  unfold member.Member.vouch
  refine spec_bind (topic_spec h kind) fun t ht => spec_bind (on_statement hA ht body) fun st hst => ?_
  refine spec_bind (links_tags_spec hA h.links out st hout h.members.1) fun o ho => ?_
  rw [spec_ok]
  exact ⟨st, hst, by rw [ho, vouch_tags, hst], rfl⟩
@[step] theorem echo_spec (hA : Answers O) {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (h : Talks O x y r p)
    (kind : U8) :
    member.Member.echo x kind ⦃ o x' => ∃ st : Array U8 64#usize,
      bytes st.val = y.statement O r kind.val (Party.zeros 64) ∧ bytes o.val = (y.echo O r kind.val).1 ∧
      x' = { x with stated := some st, earlier := x.stated } ⦄ := by
  unfold member.Member.echo
  simp only [lift, bind_tc_ok]
  refine spec_bind (vouch_spec hA h _ kind _ (by simp [alloc.slice.Slice.into_vec, Array.make])) fun p hp => ?_
  rcases p with ⟨x', o⟩
  obtain ⟨st, hst, ho, hx⟩ := hp
  show (ok (o, x') : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨st, by rw [hst, zeros64], ?_, hx⟩
  rw [ho, zeros64]; simp [alloc.slice.Slice.into_vec, Array.make, Party.Member.echo, message.TAGS]; rfl
@[step] theorem show_spec (hW : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool}
    (h : Talks O x y r p) (kind : U8) (shares : field.Shares) (v : List Fq) (hv : Holds shares.val v) (hl : v.length < 2 ^ 24)
    (next : member.Stage) :
    member.Member.show x kind shares next ⦃ o x' => ∃ st : Array U8 64#usize,
      bytes st.val = y.statement O r kind.val (O.digest 19 (Party.pack v)) ∧
      bytes o.val = 5 :: Party.pack v ++ (y.vouch O r kind.val (O.digest 19 (Party.pack v))).1 ∧
      x' = { x with stated := some st, earlier := x.stated, stage := next, «local» := shares } ⦄ := by
  unfold member.Member.show
  have big := Rust.usize_big
  refine spec_bind (ct.open_slice_spec _ _) fun _ _ => ?_
  simp only [lift, bind_tc_ok]
  have hv' : Holds (((alloc.vec.Vec.deref shares).val.drop (0#usize).val).take ((alloc.vec.Vec.len shares).val - (0#usize).val)) v := by
    simpa using hv
  have pl : Party.packedLen v.length ≤ 2 ^ 26 := by unfold Party.packedLen; omega
  refine spec_bind (pack_spec _ _ 0#usize (alloc.vec.Vec.len shares) v (by simp) (by simp) hv' (by simp [alloc.slice.Slice.into_vec, Array.make]; omega))
    fun ret1 h1 => ?_
  have l1 : ret1.val.length = 1 + Party.packedLen v.length := by
    have := congrArg List.length h1; simp [alloc.slice.Slice.into_vec, Array.make, Party.pack] at this; simpa [Party.pack, Nat.add_comm] using this
  refine spec_bind (tb_vec_from_read ret1 1#usize (by simp; omega)) fun s2 h2 => ?_
  refine spec_bind (hA.digest message.OF_BODY s2) fun body hb => ?_
  refine spec_bind (vouch_spec hA h ret1 kind body (by omega)) fun p hp => ?_
  rcases p with ⟨x', o⟩
  obtain ⟨st, hst, ho, hx⟩ := hp
  have e2 : Rust.bytes s2.val = Party.pack v := by
    rw [h2]; simp only [Rust.bytes_drop, h1]; simp [alloc.slice.Slice.into_vec, Array.make]
  have eb : Rust.bytes body.val = O.digest 19 (Party.pack v) := by rw [hb, e2]; simp only [message.OF_BODY]; rfl
  show (ok (o, { x' with stage := next, «local» := shares }) : Result _) ⦃ _ ⦄
  rw [spec_ok]
  refine ⟨st, by rw [hst, eb], ?_, by rw [hx]⟩
  rw [ho, h1, eb]; simp [alloc.slice.Slice.into_vec, Array.make, message.SHARES]; rfl
@[step] theorem draw_spec (hA : Answers O) (x : member.Member) :
    member.Member.draw x ⦃ c x' => ExtIs c (O.challenge (bytes x.view.val)) ∧ ∃ v : Array U8 64#usize,
      bytes v.val = O.view (bytes x.view.val) 14 (Party.pack (List.ofFn (O.challenge (bytes x.view.val)))) ∧ x' = { x with view := v } ⦄ := by
  unfold member.Member.draw
  refine spec_bind (hA.challenge x.view) fun c hc => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (packed_spec c.to_slice _ (by rw [to_slice_val]; exact hc) (by simp)) fun v hv => ?_
  refine spec_bind (hA.view x.view message.CHALLENGE (alloc.vec.Vec.deref v)) fun a ha => ?_
  rw [spec_ok]
  refine ⟨hc, a, ?_, rfl⟩
  rw [ha, deref_val, hv]; simp only [message.CHALLENGE]; rfl
@[step] theorem complain_spec (x : member.Member) :
    member.Member.complain x ⦃ o x' => bytes o.val = [3] ∧ x' = { x with stage := .Complained } ⦄ := by
  unfold member.Member.complain
  simp [lift, Array.make, alloc.slice.Slice.into_vec, message.COMPLAINT]
  rfl
@[step] theorem requested_spec {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool} (h : Talks O x y r p)
    (body : Slice U8) (i : Usize) :
    member.Member.requested x body i ⦃ res => match res with
      | .Ok q => ∃ m, Party.request (bytes body.val) i.val r.members y.batch.f = some m ∧ RequestIs q m ∧ ReqOk r.members y.batch.f m
      | .Err e => e = .Malformed ∧ Party.request (bytes body.val) i.val r.members y.batch.f = none ⦄ := by
  unfold member.Member.requested
  have hm : (alloc.vec.Vec.deref x.links.members).val.length < 2 ^ 31 := by
    have := congrArg List.length h.links.members; have := h.members.1; simp [nats] at *; omega
  have hn : nats (alloc.vec.Vec.deref x.links.members).val = r.members := by simpa using h.links.members
  refine spec_bind (request_read_spec body i _ x.shape.f hm (by have := h.fsmall; rw [h.f]; omega)) fun o ho => ?_
  rw [hn, h.f] at ho
  cases o with
  | none =>
    cases e : Party.request (bytes body.val) i.val r.members y.batch.f with
    | none => simp [core.option.Option.ok_or]
    | some m => rw [e] at ho; cases ho
  | some q =>
    cases e : Party.request (bytes body.val) i.val r.members y.batch.f with
    | none => rw [e] at ho; cases ho
    | some m => rw [e] at ho; simp only [core.option.Option.ok_or, spec_ok]; cases ho with | some hq => exact ⟨m, rfl, hq, request_ok e⟩
/-- The parts of the wanted blocks, for the last message of a delivery alone. -/
@[step] theorem parts_spec (hW : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} {r : Party.Run}
    (h : Talks O x y r true) (hlast : x.last = y.last) (v : List Fq) (hv : Holds x.local.val v) (hl : v.length < 2 ^ 24)
    (q : links.Request) (m : Party.Request) (hq : RequestIs q m) (hok : ReqOk r.members y.batch.f m) :
    member.Member.parts x q ⦃ o => bytes o.val = y.answerParts O r v m ⦄ := by
  unfold member.Member.parts
  simp only [lift, bind_tc_ok]
  have hq128 : ∀ i ∈ r.members, i ≤ 128 := fun i hi => (h.members.2 i hi).2.1
  unfold Party.Member.answerParts
  rw [← hlast]
  split
  · refine spec_mono (links_parts_spec hW hA h.links _ (alloc.vec.Vec.deref x.local) v (by simpa using hv) q m hq hok x.shape.f h.f
      x.view h.view hl hq128 h.members.1 (by simp [alloc.slice.Slice.into_vec, Array.make])) fun o ho => ?_
    rw [ho]
    simp [alloc.slice.Slice.into_vec, Array.make, message.PARTS]
    rfl
  · simp [alloc.slice.Slice.into_vec, Array.make, message.PARTS]; rfl
/-- A robust opening of the shares shown last. The view takes in the opened values. -/
@[step] theorem opened_spec (hW : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} {r : Party.Run} {p : Bool}
    (h : Talks O x y r p) (kind : U8) (w : List Fq) (hw : Holds x.local.val w) (hl : w.length < 2 ^ 24) (body : Slice U8)
    (hb : body.val.length < 2 ^ 60) :
    member.Member.opened x kind body ⦃ res x' => match y.opened O r kind.val w (bytes body.val) with
      | none => res = .Err .TooFew ∧ x' = x
      | some o => ∃ vals : alloc.vec.Vec U32, ∃ v : Array U8 64#usize, res = .Ok vals ∧ Holds vals.val o ∧
          bytes v.val = O.view r.view 6 (Party.pack o) ∧ x' = { x with view := v } ⦄ := by
  unfold member.Member.opened
  have hq128 : ∀ i ∈ r.members, i ≤ 128 := fun i hi => (h.members.2 i hi).2.1
  have hkeys : ∀ i ∈ r.members, 1 ≤ i ∧ i ≤ x.task.committee.keys.val.length := fun i hi => ⟨(h.members.2 i hi).1, (h.members.2 i hi).2.2⟩
  refine spec_bind (topic_spec h kind) fun t ht => ?_
  refine spec_bind (links_open_spec hW hA h.links x.task.committee h.who t kind.val ht body (alloc.vec.Vec.deref x.local) w
    (by simpa using hw) hb hl hq128 h.small hkeys) fun o ho => ?_
  cases e : y.opened O r kind.val w (bytes body.val) with
  | none =>
    rw [e] at ho; cases ho
    simp [core.option.Option.ok_or, tb_branch_err, tb_residual_err]
  | some u =>
    rw [e] at ho
    cases ho with
    | some hv =>
      rename_i vals
      simp only [core.option.Option.ok_or, tb_branch_ok, bind_tc_ok]
      have hu : u.length < 2 ^ 24 := by
        rw [opened_length e]; exact hl
      refine spec_bind (packed_spec (alloc.vec.Vec.deref vals) u (by simpa using hv) (by omega)) fun pk hpk => ?_
      refine spec_bind (hA.view x.view message.OPENED (alloc.vec.Vec.deref pk)) fun a ha => ?_
      rw [spec_ok]
      refine ⟨vals, a, rfl, hv, ?_, rfl⟩
      rw [ha, deref_val, hpk, h.view]; simp only [message.OPENED]; rfl
/-- A signature on one of the last two statements. -/
@[step] theorem attest_spec (hA : Answers O) (x : member.Member) (y : Party.Member) (hs : named x.stated = y.stated)
    (he : named x.earlier = y.earlier) (me : Option task.Identity) (body : Slice U8) :
    member.Member.attest x me body ⦃ res => outcome (fun v : alloc.vec.Vec U8 => bytes v.val) res =
      y.attest O (me.map (caller x)) (bytes body.val) ⦄ := by
  unfold member.Member.attest Party.Member.attest
  cases me with
  | none => simp [core.option.Option.ok_or, outcome, abort]; rfl
  | some id =>
    simp only [core.option.Option.ok_or, tb_branch_ok, bind_tc_ok, Option.map_some]
    have big := Rust.usize_big
    split
    · rename_i h
      have : body.val.length ≠ 65 := by intro e; simp [bne_iff_ne] at h; exact h (by scalar_tac)
      rw [if_pos (.inl (by simpa using this))]; exact (spec_ok _).2 rfl
    rename_i h
    have hl : body.val.length = 65 := by simp [bne_iff_ne] at h; scalar_tac
    step as ⟨k, hk⟩
    have hh : (bytes body.val).head? = some (byte k) := by
      rw [hk, Rust.bytes, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
    split
    · rename_i h1
      have : byte k ≠ 13 := fun e => by
        simp only [bne_iff_ne, ne_eq, message.ATTEST] at h1
        exact h1 (UScalar.eq_of_val_eq (congrArg Fin.val e))
      rw [if_pos (.inr (by rw [hh]; simpa using this))]; exact (spec_ok _).2 rfl
    rename_i h1
    have hk13 : byte k = 13 := by
      simp only [bne_iff_ne, ne_eq, message.ATTEST, Decidable.not_not] at h1; rw [h1]; rfl
    rw [if_neg (by simp [hl, hh, hk13])]
    refine spec_bind (digest_at_spec body 1#usize (by simp [hl])) fun d hd => ?_
    have ed : bytes d.val = (bytes body.val).tail := by
      rw [hd, Party.cut, List.take_of_length_le (by simp [hl])]; simp
    have ne (o : Option (Array U8 64#usize)) : core.cmp.PartialEq.ne.trait_default (core.option.Option.Insts.CoreCmpPartialEqOption
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) o (some d) ⦃ c =>
          c = true ↔ named o ≠ some (bytes body.val).tail ⦄ := by
      obtain ⟨c, ec, hc⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) (fun a b => array_eq a b) o (some d))
      simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ec, bind_tc_ok, spec_ok, hc, ← ed]
      cases o <;> simp [named, bytes_arr_inj]
    have sign : (task.Identity.sign_under id message.STATEMENT d x.hedge >>= fun v => alloc.vec.Vec.extend_from_slice core.clone.CloneU8
        (alloc.slice.Slice.into_vec (Array.make 1#usize [message.ATTESTED]).to_slice) v.deref >>= fun r =>
          ok (core.result.Result.Ok r : core.result.Result _ message.Abort)) ⦃ res => outcome (fun v : alloc.vec.Vec U8 => bytes v.val) res =
        .ok (14 :: (caller x id).sign O "gyre/statement" (bytes body.val).tail) ⦄ := by
      refine spec_bind (identity_sign_spec id _ d x.hedge hA) fun v hv => ?_
      rw [statement_bytes, identity_sign_eq, ed] at hv
      have lv : v.val.length = 4627 := by rw [← Rust.bytes_length, hv]; exact identity_sign_length hA ..
      refine spec_bind (Rust.extend_spec _ _ (by simp [alloc.slice.Slice.into_vec, Array.make, lv]; omega)) fun r hr => (spec_ok _).2 ?_
      simp [outcome, hr, hv, caller, alloc.slice.Slice.into_vec, Array.make, message.ATTESTED]; rfl
    refine spec_bind (ne x.stated) fun c1 h1 => ?_
    rw [hs] at h1
    split
    · rename_i e1
      refine spec_bind (ne x.earlier) fun c2 h2 => ?_
      rw [he] at h2
      split
      · rename_i e2
        rw [if_pos ⟨h1.1 e1, h2.1 e2⟩]; exact (spec_ok _).2 rfl
      · rename_i e2
        rw [if_neg fun c => e2 (h2.2 c.2)]; simp only [lift, bind_tc_ok]; exact sign
    · rename_i e1
      rw [if_neg fun c => e1 (h1.2 c.1)]; simp only [lift, bind_tc_ok]; exact sign
end Refine.Gyre
