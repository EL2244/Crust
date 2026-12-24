import Refine.MoulinUnaided.Proof.ChannelCode
import Refine.MoulinUnaided.Proof.Gather
/-! # src/session.rs: the two drivers, for any session whose steps meet its specification -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_unaided moulin_mpc Classical
variable [X : Ext] {S σ C A B A' B' : Type} (chan : S → channel.Channel) (set : S → channel.Channel → S)
  (Is : S → Chan → σ → List Field → Prop) (I : session.Session S C A B) (O : Calls) (spec : Session σ A' B') (ctx : C)
  (RA : A → A' → Prop) (RB : B → B' → Prop)

/-- What a step leaves. -/
def Left (s : S) (ch : Chan) (st : σ) : session.Next → Next → Prop
  | .Round R, .round r => RoundIs R ch r ∧ Is s ch st r.fields
  | .Store x R, .store y r => bytes (alloc.vec.Vec.val x) = y ∧ RoundIs R ch r ∧ Is s ch st r.fields
  | .Last R, .last r => RoundIs R ch r ∧ (¬ ch.party → Is s ch st r.fields)
  | .Done, .done => if ch.party then I.party_result s ⦃ x => Ends RA x.1 (spec.atParty st) ⦄
      else I.coordinator_result s ⦃ x => Ends RB x.1 (spec.atCoordinator st) ⦄
  | _, _ => False
structure Meets : Prop where
  lens : ∀ s, I.channel s = ok (chan s, set s)
  get : ∀ s c, chan (set s c) = c
  back : ∀ s, set s (chan s) = s
  keep : ∀ s ch st fs c, Is s ch st fs → Is (set s c) ch st fs ∧ Is (set s c) ch.sent st fs
  first : ∀ s ch st fs, Is s ch st fs → ch.task ≠ none → fs ≠ []
  step : ∀ s ch st L l, Is s ch st l.fields → ChannelIs (chan s) (ch.absorb O l) → LandedIs L l → l.Formed ch →
    I.step s ctx L ⦃ r => match spec.step (ch.absorb O l) st l with
      | .error a => r.1 = .Err a
      | .ok (n, ch', st') => ∃ N, r.1 = .Ok N ∧ ChannelIs (chan r.2) ch' ∧ ch'.party = ch.party ∧
          Left Is I spec RA RB r.2 ch' st' N n ⦄
  hand : ∀ s ch st (g : Gather) (sums : Slice U64), Is s ch st g.fields → ChannelIs (chan s) ch → g.parties = ch.parties → nats sums.val = g.products →
    ¬ ch.party → Hands g (spec.handOut ch st g.products) ∧
      I.hand_out s sums ⦃ v => List.Forall₂ (fun x y => Holding x.val y) v.val (spec.handOut ch st g.products) ⦄
  served : ∀ s ch st fs, Is s ch st fs → ChannelIs (chan s) ch → ch.party → I.served s ctx = ok true := by intros; rfl

omit X in
theorem branch_ok {T E} (a : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result T E) = ok (.Continue a) := rfl
omit X in
theorem branch_err {T E} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
    ok (.Break (.Err e)) := rfl
omit X in
theorem residual_err {T E} (e : E) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
omit X in
theorem ok_bind {ε α β} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
omit X in
theorem err_bind {ε α β} (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl
theorem check_eq (a : Abort) (b : Bool) : error.check a b = ok (if b then .Ok () else .Err a) := by
  cases b <;> simp [error.check, ct.open]
theorem due_some {T} (a : T) : error.due (some a) = ok (.Ok a) := rfl
theorem due_none {T} : error.due (none : Option T) = ok (.Err .OutOfTurn) := rfl
/-- The steps of the question mark. -/
theorem asks : (∀ {T E} (a : T), core.result.Result.Insts.CoreOpsTry.branch (.Ok a : core.result.Result T E) = ok (.Continue a)) ∧
    (∀ {T E} (e : E), core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e))) ∧
    (∀ {T E} (e : E), core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      (core.convert.FromSame E) (.Err e) = ok (.Err e)) ∧ (∀ {T} (a : T), error.due (some a) = ok (.Ok a)) ∧
    (∀ {T}, error.due (none : Option T) = ok (.Err .OutOfTurn)) ∧ (∀ {T} (o : Option T), core.option.Option.take o = (o, none)) ∧
    (false = true) = False :=
  ⟨branch_ok, branch_err, residual_err, due_some, due_none, fun _ => rfl, Bool.false_eq_true⟩

variable {chan set Is I O spec ctx RA RB} (w : Wide) (hO : Answers O)
include w hO
theorem replies_spec {g : Gather} {handed L} {v : alloc.vec.Vec (alloc.vec.Vec U8)} (hL : LandedIs L (g.landed handed))
    (hv : owned v.val = (g.parties.places .all).map fun j => g.fields.zipIdx.flatMap fun (f, i) => g.own handed j i f)
    (hh : Hands g handed) (short : ∀ x ∈ v.val, x.val.length ≤ 2 ^ 60) :
    session.Replies.of L v ⦃ t => ∀ j, session.Replies.to t j ⦃ y => bytes y.val = g.reply handed O j.val ⦄ ⦄ := by
  have hp : PartiesAre L.parties g.parties := ⟨hL.parties, hL.fine⟩
  have hc : bytes L.common.val = (g.landed handed).common.flatten := by simpa [Gather.landed] using hL.common
  have hs := hL.short
  unfold Wide at w
  unfold session.Replies.of channel.Landed.impl.parties channel.Landed.all_common
  simp only [bind_tc_ok]
  refine spec_bind (Pₘ := fun t : alloc.vec.Vec U8 => bytes t.val = if 0 < g.parties.new then (g.landed handed).thinned O else []) ?_
    fun t ht => spec_bind (to_vec_spec _) fun c hc' => (spec_ok _).2 fun j => ?_
  · split
    · exact spec_mono (thinned_spec w hL hO rfl) fun y hy => by rw [hy, if_pos (by rw [← hp.new]; scalar_tac)]
    · exact (spec_ok _).2 (by rw [if_neg (by rw [← hp.new]; scalar_tac)]; rfl)
  have lt : t.val.length ≤ 2 ^ 60 + 64 := by
    rw [← List.length_map (f := byte), show t.val.map byte = _ from ht]
    split_ifs
    · have : ∀ (fs : List Field) (cs : List Bytes) (p : Field × Bytes → Bool),
          (((fs.zip cs).filter p).flatMap (·.2)).length ≤ cs.flatten.length := fun fs cs p => by
        induction fs generalizing cs with
        | nil => simp
        | cons f fs ih => cases cs with
          | nil => simp
          | cons c cs => have := ih cs; by_cases e : p (f, c) <;> simp [e] at this ⊢ <;> omega
      have := this (g.landed handed).fields (g.landed handed).common
      simp only [Landed.thinned, Landed.toward, Landed.restHash, List.length_append]
      exact Nat.add_le_add ((this _).trans hs) (by simp [Gather.landed, Calls.digest])
    · simp
  have lc : c.val.length ≤ 2 ^ 60 := by
    rw [hc', ← List.length_map (f := byte)]; simpa using show (bytes L.common.val).length ≤ _ from hc ▸ hs
  unfold session.Replies.to session.Replies.impl.common session.Replies.impl.private Gather.reply
  refine spec_bind (Pₘ := fun s : Slice U8 => s.val.length ≤ 2 ^ 60 + 64 ∧ bytes s.val = if ¬ g.parties.IsNew j.val then
    (g.landed handed).common.flatten else if 0 < g.parties.new then (g.landed handed).thinned O else []) ?_
    fun s hs => spec_bind (to_vec_spec _) fun b hb => ?_
  · have := hp.signers
    split <;> refine (spec_ok _).2 ⟨by simp; omega, ?_⟩
    · rw [if_neg (not_not.2 (by unfold Parties.IsNew; scalar_tac))]; simpa using ht
    · rw [if_pos (by unfold Parties.IsNew; scalar_tac)]; simpa [hc'] using hc
  have hl : v.val.length = (g.parties.places .all).length := by simpa [owned] using congrArg List.length hv
  refine spec_bind (Pₘ := fun s : Slice U8 => s.val.length ≤ 2 ^ 60 ∧
    bytes s.val = g.fields.zipIdx.flatMap fun (f, i) => g.own handed j.val i f) ?_
    fun x hx => spec_mono (extend_spec b x (by rw [hb]; omega)) fun y hy => by rw [hy, hb, ← hs.2, ← hx.2]; simp [bytes]
  dsimp only
  split
  · have hj : j.val < v.val.length := by scalar_tac
    rw [vec_at _ hj, bind_tc_ok]
    refine (spec_ok _).2 ⟨by simpa using short _ (by simp [hj]), ?_⟩
    have := congrArg (·[j.val]?) hv
    simpa [owned, hj, Parties.places, show j.val < g.parties.signers.length + g.parties.new by simpa [hl, Parties.places] using hj] using this
  · have hj : g.parties.signers.length + g.parties.new ≤ j.val := by
      have : v.val.length ≤ j.val := by scalar_tac
      simpa [hl, Parties.places] using this
    step as ⟨s, hs⟩
    refine ⟨by simp [hs], ?_⟩
    rw [hs, eq_comm]
    have : bytes (List.slice 0 0 c.val) = [] := by simp [List.slice, bytes]
    refine Eq.trans (List.flatMap_eq_nil_iff.2 ?_) (by simpa using this.symm)
    rintro ⟨f, i⟩ hf
    have hf := (List.mem_zipIdx hf).2.2 ▸ List.getElem_mem _
    have n : j.val ∉ g.parties.places f.dst := by cases f.dst <;> simp [Parties.places] <;> omega
    unfold Gather.own
    cases e : f.route <;> simp only [if_neg n]
    have := congrArg List.length (hh f hf _ _ e)
    have := ((hL.fields.fine f hf).2.2.2.2 _ _ e).2.1
    exact if_neg (by simp [Gather.landed] at *; omega)

variable (m : Meets chan set Is I O spec ctx RA RB)
include m
theorem Meets.advance {s st} (h : PartyIs chan Is ⟨some s⟩ (some st)) (y : Slice U8) : session.advance I s ctx y ⦃ r =>
    Ends (StepIs RA) r.1 (Party.round O spec (some st) (bytes y.val)).1 ∧ ∃ b, session.goes_on r.1 = ok b ∧
      PartyIs chan Is ⟨if b then some r.2 else none⟩ (Party.round O spec (some st) (bytes y.val)).2 ⦄ := by
  cases h with
  | some h =>
  obtain ⟨hc, hp, ha, hi⟩ := h
  unfold session.advance
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (receive_spec w hO hc hp ha (m.first _ _ _ _ hi) y) fun ⟨r, c⟩ hr => ?_
  simp only [Party.round]
  rcases e : st.ch.receive O st.waiting (bytes y.val) with a | ⟨l, ch⟩ <;> simp only [e] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]; exact (spec_ok _).2 ⟨rfl, _, rfl, .none⟩
  obtain ⟨L, hr, hL, hf, rfl, hF, hc'⟩ := hr
  obtain rfl : r = _ := hr
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
  refine spec_bind (m.step _ _ _ L l (hf ▸ (m.keep _ _ _ _ c hi).1) ((m.get ..).symm ▸ hc') hL hF) fun ⟨r, s'⟩ hr => ?_
  simp only [ok_bind]
  rcases e' : spec.step (st.ch.absorb O l) st.state l with a | ⟨n, ch', st'⟩ <;> simp only [e'] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]; exact (spec_ok _).2 ⟨rfl, _, rfl, .none⟩
  obtain ⟨N, hr, hc, hq, hl⟩ := hr
  obtain rfl : r = _ := hr
  have hp' : ch'.party := hq ▸ hp
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
  cases N <;> cases n <;> simp only [Left] at hl <;> simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair]
  · refine spec_bind (send_spec w hO hc hp' hl.1) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
    have live : PartyIs chan Is ⟨some (set s' c')⟩ (some ⟨ch'.sent, st', _⟩) :=
      .some ⟨(m.get ..).symm ▸ h1, hp', (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hl.2).2⟩
    cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3
    · exact (spec_ok _).2 ⟨trivial, _, rfl, live⟩
    · exact (spec_ok _).2 ⟨h3, _, rfl, live⟩
  · refine spec_bind (send_spec w hO hc hp' hl.2.1) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
    cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3 <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
    · exact (spec_ok _).2 ⟨rfl, _, rfl, .none⟩
    · exact (spec_ok _).2 ⟨⟨hl.1, h3⟩, _, rfl,
        .some ⟨(m.get ..).symm ▸ h1, hp', (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hl.2.2).2⟩⟩
  · exact spec_bind (message_spec w hO hc hp' hl.1) fun v hv => (spec_ok _).2 ⟨hv, _, rfl, .none⟩
  · rw [if_pos hp'] at hl
    refine spec_bind hl fun ⟨r, s''⟩ hr => ?_
    cases r <;> cases e : spec.atParty st' <;> simp only [e, Ends] at hr <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
    · exact (spec_ok _).2 ⟨hr, _, rfl, .none⟩
    · exact (spec_ok _).2 ⟨hr, _, rfl, .none⟩
theorem Meets.party : PartyMeets chan Is I O spec ctx RA := by
  rintro ⟨p⟩ st y h
  unfold session.Party.round session.Party.served
  cases h with
  | none => simp only [asks, check_eq, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]; exact (spec_ok _).2 ⟨rfl, .none⟩
  | some h =>
    simp only [m.served _ _ _ _ h.2.2.2 h.1 h.2.1, asks, check_eq, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
    refine spec_bind (m.advance w hO (.some h) y) fun ⟨r, s⟩ ⟨h1, b, h2, h3⟩ => ?_
    simp only [Std.uncurry_apply_pair, h2, bind_tc_ok]
    cases b <;> exact (spec_ok _).2 ⟨h1, h3⟩
omit w hO m in
theorem party_waits (h : ∀ s ch st fs, Is s ch st fs → ChannelIs (chan s) ch → ch.party → I.served s ctx = ok false) :
    PartyWaits chan Is I ctx := by
  rintro ⟨p⟩ st y hp
  unfold session.Party.round session.Party.served
  cases hp with
  | none => simp only [asks, check_eq, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]; exact (spec_ok _).2 ⟨rfl, rfl⟩
  | some hp =>
    simp only [h _ _ _ _ hp.2.2.2 hp.1 hp.2.1, asks, check_eq, bind_tc_ok, if_false]; exact (spec_ok _).2 ⟨rfl, rfl⟩
omit w hO m in
theorem readers_of {c : session.Coordinator S} {L l} (hL : LandedIs L l) : session.Coordinator.readers I c L ⦃ v =>
    nats v.val = if c.last then [] else l.parties.places (readers l.fields) ⦄ := by
  have := usize_big
  unfold session.Coordinator.readers channel.Landed.impl.parties channel.Landed.impl.fields session.Coordinator.readers_loop
  split
  · exact (spec_ok _).2 rfl
  simp only [bind_tc_ok]
  refine spec_bind (readers_spec (by simpa using hL.fields)) fun s hs => ?_
  refine spec_bind (places_spec ⟨hL.parties, hL.fine⟩ s) fun ⟨a, b⟩ ⟨h1, h2, h3⟩ => ?_
  dsimp only at h1 h2 h3
  refine spec_mono (append_loop (nats ·.val) (fun i => [i]) 1 (fun _ => True) _ h1 trivial
    (fun _ _ _ => by simp) (fun i it it' t _ _ e _ _ n => ?_)
    fun it it' t e => by simp only [session.Coordinator.readers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]) fun r hr => ?_
  · simp only [session.Coordinator.readers_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec_bind (alloc.vec.Vec.push_spec t i (by simp [nats] at n; omega)) fun x hx =>
      (spec_ok _).2 ⟨_, rfl, trivial, by simp [hx, nats]⟩
  · rw [hr.2, ← hs, h3]; simp [nats]
omit hO in
theorem Meets.open {s ch st R r gs l0} (hc : ChannelIs (chan s) ch) (hp : ¬ ch.party) (hr : RoundIs R ch r)
    (hs : Is s ch st r.fields) (last) : session.Coordinator.open I ⟨s, gs, l0⟩ R last ⦃ x => x.1 = none ∧
      CoordinatorIs chan Is x.2 ⟨ch, st, some ⟨r.fields, ch.parties, fun _ => none⟩, last⟩ ⦄ := by
  unfold session.Coordinator.open
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair, parties_clone, m.back]
  exact spec_bind (gather_new w ⟨hc.parties, hc.fine⟩ hr.fields) fun g hg => (spec_ok _).2 ⟨rfl, hg, rfl, hc, hp, rfl, hs⟩
theorem Meets.coordinator : CoordinatorMeets chan Is I O spec ctx RB := by
  rintro ⟨s, G, last⟩ ⟨ch, st, g, last'⟩ h
  cases G <;> cases g <;> simp only [CoordinatorIs] at h
  · refine ⟨(spec_ok _).2 rfl, fun j y => (spec_ok _).2 ⟨rfl, trivial⟩, ?_⟩
    unfold session.Coordinator.close session.Coordinator.owing
    simp only [bind_tc_ok, check_eq, alloc.vec.Vec.is_empty]
    rw [if_pos (by simp)]; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
    exact (spec_ok _).2 ⟨rfl, trivial⟩
  rename_i G g
  obtain ⟨hG, hp, hc, hq, rfl, hi⟩ := h
  refine ⟨gather_owing w hG, fun j y => spec_bind (gather_take w hG j y) fun ⟨r, G'⟩ hr => (spec_ok _).2 ?_, ?_⟩
  · simp only [Coordinator.take]
    rcases e : g.take j.val (bytes y.val) with a | g' <;> simp only [e] at hr
    · obtain ⟨rfl, rfl⟩ := hr; exact ⟨rfl, hG, hp, hc, hq, rfl, hi⟩
    · have : g'.fields = g.fields ∧ g'.parties = g.parties := by
        simp only [Gather.take, check, Bind.bind, Except.bind] at e
        split_ifs at e <;> cases e; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, h⟩ := hr; exact ⟨trivial, h, this.2 ▸ hp, hc, hq, rfl, this.1 ▸ hi⟩
  unfold session.Coordinator.close
  refine spec_bind (gather_owing w hG) fun v hv => ?_
  simp only [check_eq, bind_tc_ok, Coordinator.close, alloc.vec.Vec.is_empty]
  have emp : v.val.isEmpty = true ↔ g.owing = [] := by rw [← hv]; simp [nats]
  by_cases all : g.owing = []
  swap
  · rw [if_neg (mt emp.1 all), if_pos all]; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
    exact (spec_ok _).2 ⟨rfl, hG, hp, hc, hq, rfl, hi⟩
  rw [if_pos (emp.2 all), if_neg (not_not.2 all)]; simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
  refine spec_bind (gather_products w hG) fun x hx => ?_
  obtain ⟨hh, h1⟩ := m.hand s ch st g x hi hc hp hx hq
  refine spec_bind h1 fun v hv => spec_bind (gather_close w hG all hv hh) fun ⟨L, pr⟩ ⟨hL, hpr, short⟩ => ?_
  refine spec_bind (readers_of hL) fun rd hrd => spec_bind (replies_spec w hO hL hpr hh short) fun rp hrp => ?_
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (absorb_spec w hO hc hL (fun h => (h rfl).elim) (m.first _ _ _ _ hi)) fun c hc' => ?_
  refine spec_bind (m.step _ _ _ L _ (m.keep _ _ _ _ c hi).1 ((m.get ..).symm ▸ hc') hL (landed_formed hG all hh hp hq))
    fun ⟨r, s'⟩ hr => ?_
  rcases e' : spec.step (ch.absorb O (g.landed (spec.handOut ch st g.products))) st (g.landed (spec.handOut ch st g.products))
    with a | ⟨n, ch', st'⟩ <;> simp only [e'] at hr
  · obtain rfl : r = _ := hr
    simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]; exact (spec_ok _).2 ⟨rfl, trivial⟩
  obtain ⟨N, hr, hc, hq', hl⟩ := hr
  obtain rfl : r = _ := hr
  have hp' : ¬ ch'.party := hq' ▸ hq
  simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
  cases N <;> cases n <;> simp only [Left] at hl
  · exact spec_bind (m.open w hc hp' hl.1 hl.2 _) fun ⟨d, c⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨⟨hrd, (show d = none from h1) ▸ .none, hrp⟩, h2⟩
  · exact spec_bind (m.open w hc hp' hl.2.1 hl.2.2 _) fun ⟨d, c⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨⟨hrd, (show d = none from h1) ▸ .none, hrp⟩, h2⟩
  · exact spec_bind (m.open w hc hp' hl.1 (hl.2 hp') _) fun ⟨d, c⟩ ⟨h1, h2⟩ => (spec_ok _).2 ⟨⟨hrd, (show d = none from h1) ▸ .none, hrp⟩, h2⟩
  · rw [if_neg hp'] at hl
    refine spec_bind hl fun ⟨r, s''⟩ hr => ?_
    cases r <;> cases e : spec.atCoordinator st' <;> simp only [e, Ends] at hr <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false] <;> simp only [e]
    · exact (spec_ok _).2 ⟨⟨hrd, .some hr, hrp⟩, trivial⟩
    · exact (spec_ok _).2 ⟨hr, trivial⟩
theorem Meets.begin {s ch st R r} (hc : ChannelIs (chan s) ch) (hp : ch.party) (hr : RoundIs R ch r) (hs : Is s ch st r.fields) :
    session.Party.begin I s R ⦃ x => Ends (fun x z => PartyIs chan Is x.1 (some z.1) ∧ bytes x.2.val = z.2) x
      (do check .OutOfTurn (ch.place ∈ ch.parties.places (senders r.fields)); pure (⟨ch.sent, st, r⟩, ch.message O r)) ⦄ := by
  unfold session.Party.begin
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair, check]
  refine spec_bind (send_spec w hO hc hp hr) fun ⟨o, c'⟩ ⟨h1, h2, h3⟩ => ?_
  cases o <;> split_ifs at h3 ⊢ <;> simp only [Option.map, reduceCtorEq, Option.some.injEq] at h3 <;> simp only [asks, bind_tc_ok, Std.uncurry_apply_pair, if_true, if_false]
  · exact (spec_ok _).2 rfl
  · exact (spec_ok _).2 ⟨.some ⟨(m.get ..).symm ▸ h1, hp, (m.get ..).symm ▸ h2, (m.keep _ _ _ _ c' hs).2⟩, h3⟩
omit hO in
theorem Meets.opens {s ch st R r} (hc : ChannelIs (chan s) ch) (hp : ¬ ch.party) (hr : RoundIs R ch r) (hs : Is s ch st r.fields) :
    session.Coordinator.begin I s R ⦃ c => CoordinatorIs chan Is c ⟨ch, st, some ⟨r.fields, ch.parties, fun _ => none⟩, false⟩ ⦄ := by
  unfold session.Coordinator.begin
  simp only [m.lens, bind_tc_ok, Std.uncurry_apply_pair, parties_clone, m.back]
  exact spec_bind (gather_new w ⟨hc.parties, hc.fine⟩ hr.fields) fun g hg => (spec_ok _).2 ⟨hg, rfl, hc, hp, rfl, hs⟩
end Refine.MoulinUnaided.Wire
