import Refine.MoulinHelped.Proof.Coordinator.Consistent
import Refine.MoulinHelped.Proof.Coordinator.RelayTwo
import Refine.MoulinHelped.Proof.Key.Follow
import Refine.MoulinHelped.Proof.Reshare.Follow
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # The relay of key generation and resharing -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

theorem told_eq {l : Link G} {j : Party G} {p : ByteBlame.Parts G} (h : Parted l j p) {w x} (hf : l.fields = [.batched w x]) (hj : j ∈ l.task.partyList) :
    p.toCoordinator = MoulinHelped.unpack [x] (entryOf p 0) := by
  have h0 : l.fields[0]? = some (.batched w x) := by rw [hf]; rfl
  obtain ⟨y, e, -⟩ := h.at h0
  have v := (h.entry_values h0 hj rfl).2
  obtain ⟨q, rfl⟩ : ∃ q, p = (Field.batched w x, y) :: q := by
    cases p with | nil => cases e | cons a q => cases e; exact ⟨q, rfl⟩
  simp only [List.getElem?_cons_zero, Option.elim] at v
  simp only [Parts.toCoordinator, Parts.values, List.findSome?_cons, Option.map_some, Option.getD_some]
  rw [← v]
theorem fit_isSome_congr {s : Finset (Party G)} {f : ℕ} {a b : Party G → Vals} (e : ∀ j ∈ s, a j = b j) :
    (fit G.point s f a).isSome = (fit G.point s f b).isSome := by
  have (v : Party G → Vals) : (fit G.point s f v).isSome = decide (∃ c, ∀ j ∈ s, v j = curve f c (G.point j)) := by
    unfold fit; split_ifs with h <;> simp [h]
  rw [this, this]
  exact decide_eq_decide.2 ⟨fun ⟨c, h⟩ => ⟨c, fun j hj => (e j hj) ▸ h j hj⟩, fun ⟨c, h⟩ => ⟨c, fun j hj => (e j hj).symm ▸ h j hj⟩⟩
/-- The test of a spread: its points fit. -/
theorem spread_fits_spec {l : Link G} (ok : RoundOk l) (ht : l.task.attempts = 0) (hz : l.attempts = 0) {fields : Slice wire.Field}
    (hf : FieldsAre l fields.val) (hne : l.fields ≠ []) {g : group.Group} (hg : GroupIs g l.task) {cuts : Slice wire.Cut} {m : Party G → ByteBlame.Parts G}
    (hm : CutsAre l cuts.val m) (f : wire.Field) (h0 : fields.val[0]? = some f) :
    coordinator.spread_fits f g cuts ⦃ b => b = true ↔ ¬ (l.fields.any (· matches .batched ..) ∧ fit G.point l.task.parties l.task.f (fun j => (m j).toCoordinator) = none) ⦄ := by
  unfold coordinator.spread_fits
  obtain ⟨f0, hf0⟩ : ∃ f0, l.fields[0]? = some f0 := by cases e : l.fields with | nil => exact absurd e hne | cons a _ => exact ⟨a, rfl⟩
  obtain ⟨hn0, hc⟩ := forall₂_at hf hf0
  rw [show fields.val[0] = f by simpa [List.getElem?_eq_getElem (show 0 < fields.val.length by have := hf.length_eq; rw [this]; exact List.length_pos_of_ne_nil hne)] using h0] at hc
  rw [route_eq, bind_tc_ok, hc.route]
  by_cases sp : ∃ w x, f0 = .batched w x
  · obtain ⟨w, x, rfl⟩ := sp
    obtain ⟨hone, hx⟩ := (keying_fields ok.sound ht hz).2 w x (List.mem_of_getElem? hf0)
    subst hx
    rw [show decide (routeOf (Field.batched w (false, 1536) : MoulinHelped.Field G) = wire.Route.Spread) = true by simp [routeOf], if_pos rfl]
    have hn := (ok.spread _ _ (List.mem_of_getElem? hf0)).1
    refine spec_bind (consistent_spec ok hn hf0 hc hg rfl rfl (F := [(false, 1536)]) (fun _ => rfl) (by simp) (by simp) hm
      (due := alloc.vec.Vec.new U8) (d := none) (by simp [DueIs])) fun r hr => ?_
    dsimp only at hr
    rw [if_neg (by simp)] at hr
    have ag : ∀ j ∈ l.task.parties, (m j).toCoordinator = MoulinHelped.unpack [(false, 1536)] (entryOf (m j) 0) := fun j hj =>
      told_eq (hm.at (mem_partiesOf.2 (.inl hj))).2.1 hone (mem_olds.2 hj)
    have any : l.fields.any (· matches .batched ..) = true := by rw [hone]; rfl
    have fe := fit_isSome_congr (f := l.task.f) ag
    cases e : fit G.point l.task.parties l.task.f fun j => MoulinHelped.unpack [(false, 1536)] (entryOf (m j) 0) <;> rw [e] at hr
    · obtain ⟨y, hy, -⟩ := hr
      rw [e] at fe
      rcases r with ⟨r1, r2⟩
      dsimp only at hy
      subst hy
      exact (spec_ok false).2 (by simp only [Bool.false_eq_true, false_iff, not_not]; exact ⟨any, Option.not_isSome_iff_eq_none.1 (by rw [fe]; simp)⟩)
    · obtain ⟨v, hv, -⟩ := hr
      rw [e] at fe
      rcases r with ⟨r1, r2⟩
      dsimp only at hv
      subst hv
      exact (spec_ok true).2 (by simp only [true_iff]; exact fun c => by rw [c.2] at fe; cases fe)
  · have nsp : l.fields.any (· matches .batched ..) = false := by
      refine List.any_eq_false.2 fun f' hf' c => sp ?_
      obtain ⟨w, x, rfl⟩ : ∃ w x, f' = .batched w x := by cases f' <;> simp_all
      exact ⟨w, x, List.eq_of_mem_singleton (((keying_fields ok.sound ht hz).2 w x hf').1 ▸ List.mem_of_getElem? hf0)⟩
    rw [show decide (routeOf f0 = wire.Route.Spread) = false by cases f0 <;> simp_all [routeOf], if_neg (by simp)]
    exact (spec_ok _).2 (by simp [nsp])
theorem require_eq' (p : Bool) (a : Abort) : moulin_majority.require p a = ok (if p then .Ok () else .Err a) := by
  cases p <;> rfl
/-- The relay forms the model's reply, or aborts as relayRound says. -/
theorem relay_spec {l : Link G} (ok : RoundOk l) (ht : l.task.attempts = 0) (hz : l.attempts = 0) {ch : channel.Channel} (hf : FieldsAre l ch.fields.val)
    (hne : l.fields ≠ []) (hg : GroupIs ch.group l.task) {ms : Messages} {w : Words G} (h : Hears l.task ms w) :
    coordinator.Keying.relay ch ms ⦃ r => match relayRound X l w with
      | .missing => r = .Err .Missing | .misfit => r = .Err .Inconsistent
      | .reply v _ _ _ => ∃ out, r = .Ok out ∧ ReplyIs l.task out v ∧ out.common.val.length < 2 ^ 32 ⦄ := by
  unfold coordinator.Keying.relay
  rw [show channel.Channel.impl.fields ch = Result.ok (alloc.vec.Vec.deref ch.fields) from rfl, bind_tc_ok]
  erw [bind_tc_ok]
  refine spec_bind (take_keying ok (fields := alloc.vec.Vec.deref ch.fields) (by rwa [deref_val]) hg (set := Array.to_slice (Std.Array.empty U8)) rfl h) fun r hr => ?_
  simp only [← partsK_eq ok] at hr
  by_cases c1 : RelayMissing l w
  · rw [relay_missing X c1]; unfold RelayMissing at c1; rw [if_pos c1] at hr; obtain ⟨e, rfl⟩ := hr; exact (spec_ok _).2 rfl
  rw [if_neg (show ¬ (∃ j ∈ l.task.partyList ++ l.task.receiverList, _) from c1)] at hr
  obtain ⟨cuts, rfl, hc⟩ := hr
  have l0 : 0 < ch.fields.val.length := by rw [hf.length_eq]; exact List.length_pos_of_ne_nil hne
  dsimp only
  refine spec_bind (Slice.index_usize_spec _ 0#usize (by simpa [deref_val] using l0)) fun f ef => ?_
  refine spec_bind (spread_fits_spec ok ht hz (fields := alloc.vec.Vec.deref ch.fields) (by rwa [deref_val]) hne hg (by rwa [deref_val]) f
    (by rw [ef]; exact List.getElem?_eq_getElem (by rwa [deref_val]))) fun b hb => ?_
  by_cases c2 : RelayMisfit l w
  · rw [relay_misfit X c1 c2, show b = false by simpa using hb.not.2 (not_not.2 c2)]
    simp [require_eq', core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨l', c, lst, e⟩ := relay_reply X c1 c2
  rw [e, show b = true by simpa using hb.2 c2]
  simp only [require_eq', if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Std.lift, Array.to_slice]
  have kf := (keying_fields ok.sound ht hz).1
  have parted : ∀ j ∈ partyList l.task, Parted l j (relayParts l w j) := fun j hj => (hc.at hj).2.1
  refine spec_bind (reply_spec ok (by rwa [deref_val]) hg (m := relayParts l w) (by rwa [deref_val])
    (words := Array.to_slice (Std.Array.empty _)) (pieces := Array.to_slice (Std.Array.empty _)) (word := []) (given := 0)
    (fun ⟨f, hf', e⟩ => absurd e (kf f hf').1) (fun e he => absurd rfl ((kf _ he).2 e))) fun out ho => (spec_ok _).2 ⟨out, rfl, ?_, ?_⟩
  · rwa [formedAll_keying ht ok.sound hz, ← formedK_eq ok] at ho
  · have wf : WordFits l [] := fun f hf' hr => absurd hr (kf f hf').1
    obtain ⟨j, hj⟩ := hg.sound.task.2.1
    have := (formed_cuts ok (short_session ok.sound hz (apart_of ok hz)) parted wf 0 j).2.1
    rw [← ho.1] at this; simpa [bytes_length] using this

theorem relay_any {l : Link G} {ch : channel.Channel} {x : Relay G} (hx : RelayCh ch x)
    (e : (∃ k, x = .early k l) ∨ (∃ k, x = .late k l) ∨ ∃ key, x = .stored l key) {ms : Messages} {w : Words G} (h : Hears l.task ms w) :
    Sound l.task ∧ coordinator.Keying.relay ch ms ⦃ r => match relayRound X l w with
      | .missing => r = .Err .Missing | .misfit => r = .Err .Inconsistent
      | .reply v _ _ _ => ∃ out, r = .Ok out ∧ ReplyIs l.task out v ∧ out.common.val.length < 2 ^ 32 ⦄ := by
  obtain ⟨hz, ht, hg, c⟩ : l.attempts = 0 ∧ l.task.attempts = 0 ∧ GroupIs ch.group l.task ∧
      (RoundOk l ∧ l.fields ≠ [] ∧ FieldsAre l ch.fields.val ∨ TwoSums l ch.fields.val) := by
    rcases e with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hx
  exact ⟨hg.sound, c.elim (fun ⟨ok, hne, hf⟩ => relay_spec X ok ht hz hf hne hg h) fun c => relay_two X c hg h⟩

abbrev Relayer := moulin_helped.coordinator.Keying
section
variable {σ τ : Type} (wrap : σ → moulin_helped.coordinator.Follower) (chOf : σ → channel.Channel)
  (share : moulin_majority.Step τ → Option committee.Shared) (round : σ → Slice U8 → Result (core.result.Result (moulin_majority.Step τ) Abort × σ))
/-- The coordinator holds a follower f as wrap f, reads its channel, and takes its rounds. -/
structure Wraps : Prop where
  channel : ∀ f made ended, moulin_helped.coordinator.Keying.channel ⟨wrap f, made, ended⟩ = ok (chOf f)
  follow : ∀ f made ended inc P, round f inc ⦃ P ⦄ → moulin_helped.coordinator.Keying.follow (X := X.ext) ⟨wrap f, made, ended⟩ inc ⦃ e =>
    ∃ r, P r ∧ e.2 = ⟨wrap r.2, made, ended⟩ ∧ match r.1 with
      | .Ok st => ∃ o, e.1 = .Ok o ∧ o.map (·.public) = share st | .Err a => e.1 = .Err a ⦄
/-- What the coordinator's state stands for: a follower at a state F, the public part of the new sharing with the follower's
channel, or the end. -/
def KeyingAt (t : MoulinHelped.Task G) (y : Bytes) (F : σ → Relay G → Prop) (s : Relayer) (x : Relay G) : Prop :=
  (x.task = some t ∨ x = .ended) ∧ match x with
  | .ended => s.ended = true
  | .stored l key => ∃ f sh, s = ⟨wrap f, some sh, false⟩ ∧ RelayCh (chOf f) x ∧ SharedIs (G := G) X sh l.digest key y
  | _ => ∃ f, s = ⟨wrap f, none, false⟩ ∧ F f x
/-- What a round gives once the follower has given r on the reply out. -/
def afterFollow (out : wire.Reply) (r : core.result.Result (moulin_majority.Step τ) Abort × σ) :
    core.result.Result (coordinator.Turn committee.Shared) Abort × Relayer :=
  match r.1 with | .Ok st => (.Ok (.Reply out), ⟨wrap r.2, share st, false⟩) | .Err a => (.Err a, ⟨wrap r.2, none, true⟩)
variable {wrap chOf share round} {t : MoulinHelped.Task G} {y : Bytes} {rest : Link G → PostCommit G Unit} {F : σ → Relay G → Prop} {ms : Messages} {w : Words G}
theorem Wraps.turn (W : Wraps X wrap chOf share round) (hw : Usize.max = 2 ^ 64 - 1) (f : σ) (made) {R Q}
    (relay : coordinator.Keying.relay (chOf f) ms ⦃ R ⦄) (err : ∀ a, R (.Err a) → Q (.Err a, ⟨wrap f, made, true⟩))
    (done : ∀ out sh, made = some sh → R (.Ok out) → Q (.Ok (.Done sh out), ⟨wrap f, none, true⟩))
    (on : ∀ out, made = none → R (.Ok out) → out.common.val.length < 2 ^ 32 ∧ ∀ inc : Slice U8,
      unframe (bytes inc.val) = (bytes out.common.val, []) → round f inc ⦃ r => Q (afterFollow wrap share out r) ⦄) :
    moulin_helped.coordinator.Keying.round (X := X.ext) ⟨wrap f, made, false⟩ ms ⦃ Q ⦄ := by
  unfold moulin_helped.coordinator.Keying.round
  simp only [require_eq', Bool.false_eq_true, not_false_eq_true, decide_true, if_true, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_ok, W.channel]
  refine spec_bind relay fun r hr => ?_
  rcases r with out | a
  · simp only [bind_tc_ok, core.option.Option.take]
    cases made with
    | some sh => exact (spec_ok _).2 (done out sh rfl hr)
    | none =>
      obtain ⟨len, go⟩ := on out rfl hr
      refine spec_bind (shared_spec out len hw) fun v hv => ?_
      refine spec_bind (W.follow f none true _ _ (go v.deref (by rwa [deref_val]))) ?_
      rintro ⟨e, s'⟩ ⟨⟨r, f'⟩, hq, rfl, he⟩
      rcases r with st | a
      · obtain ⟨o, rfl, ho⟩ := he
        simp only [afterFollow, ← ho] at hq
        cases o <;> (simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) <;> exact (spec_ok _).2 hq
      · dsimp only at he; subst he
        (simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]); exact (spec_ok _).2 hq
  · (simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]); exact (spec_ok _).2 (err a hr)
/-- The round past the commit point, in which the follower may store. -/
theorem late_step (hch : ∀ s x, F s x → RelayCh (chOf s) x) {l : Link G} {c : Broadcast G} {v : ByteBlame.View G} {out : wire.Reply} (hl : l.task = t)
    (hrep : ReplyIs l.task out v) {p : PostCommit G Unit} {r} (h : FollowLate X F y share l c p r) : let e := afterFollow wrap share out r
    match settled X l p {} with
    | (.send _ k, seen) => ∃ out, e.1 = .Ok (.Reply out) ∧ ReplyIs l.task out v ∧
        KeyingAt X wrap chOf t y F e.2 (seen.key.elim (.late k l) (.stored l))
    | _ => ∃ a, Names a (.failed ({ l := l, past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ } ∧ e.1 = .Err a ∧
        KeyingAt X wrap chOf t y F e.2 .ended := by
  unfold FollowLate at h
  obtain ⟨r, f⟩ := r
  revert h
  rcases settled X l p {} with ⟨q, seen⟩
  cases q with
  | send m k =>
    dsimp only
    cases seen.key with
    | none => rintro ⟨st, rfl, hs, hF⟩; exact ⟨out, rfl, hrep, .inl (congrArg some hl), f, hs ▸ rfl, hF⟩
    | some key => rintro ⟨st, sh, rfl, hs, hy, hF⟩; exact ⟨out, rfl, hrep, .inl (congrArg some hl), f, sh, hs ▸ rfl, hch _ _ hF, hy⟩
  | _ => rintro ⟨a, rfl, ha⟩; exact ⟨a, ha, rfl, .inr rfl, rfl⟩
theorem keying_round (W : Wraps X wrap chOf share round) (hF : FollowerRounds X F rest y share round) (hch : ∀ s x, F s x → RelayCh (chOf s) x)
    (hH : Hears t ms w) {s x} (hA : KeyingAt X wrap chOf t y F s x) :
    moulin_helped.coordinator.Keying.round (X := X.ext) s ms ⦃ r => RelayRound X (KeyingAt X wrap chOf t y F) rest y w r x ⦄ := by
  obtain ⟨ht, hA⟩ := hA
  have stop (f made) : KeyingAt X wrap chOf t y F ⟨wrap f, made, true⟩ .ended := ⟨.inr rfl, rfl⟩
  rcases x with ⟨k, l⟩ | ⟨k, l⟩ | ⟨l, key⟩ | _
  case ended =>
    unfold moulin_helped.coordinator.Keying.round
    dsimp only at hA
    simp [hA, require_eq', core.result.Result.Insts.CoreOpsTry.branch, RelayRound, KeyingAt,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  all_goals have hl : l.task = t := by simpa [Relay.task] using ht
  case stored =>
    obtain ⟨f, sh, rfl, hc, hs⟩ := hA
    obtain ⟨S, rel⟩ := relay_any X hc (.inr (.inr ⟨_, rfl⟩)) (hl ▸ hH)
    refine W.turn X S.max f _ rel (fun a => ?_) (fun out sh' e => ?_) nofun <;> simp only [RelayRound] <;> cases relayRound X l w <;> intro hr
    exacts [by cases hr; exact ⟨rfl, stop _ _⟩, by cases hr; exact ⟨rfl, stop _ _⟩, by (obtain ⟨_, ⟨⟩, -⟩ := hr), (nomatch hr), (nomatch hr),
      by obtain ⟨_, ⟨⟩, hrep, -⟩ := hr; cases e; exact ⟨_, _, rfl, hrep, hs, stop _ _⟩]
  all_goals
    obtain ⟨f, rfl, hf⟩ := hA
    obtain ⟨S, rel⟩ := relay_any X (l := l) (hch f _ hf) (by simp) (hl ▸ hH)
    refine W.turn X S.max f _ rel (fun a => ?_) nofun fun out _ => ?_
    · simp only [RelayRound]
      cases relayRound X l w <;> intro hr
      exacts [by cases hr; exact ⟨rfl, stop _ _⟩, by cases hr; exact ⟨rfl, stop _ _⟩, by (obtain ⟨_, ⟨⟩, -⟩ := hr)]
    cases hR : relayRound X l w with
    | missing | misfit => nofun
    | reply v l' c lst =>
      rintro ⟨_, ⟨⟩, hrep, len⟩
      have hl' := relay_reply_t X hR
      refine ⟨len, fun inc hi => spec_mono (hF f _ w v l' c lst inc hf (hrep.1 ▸ hi) hR) fun r hr => ?_⟩
      simp only [RelayRound, hR]
      first
      | exact late_step X hch (hl'.trans hl) (hl' ▸ hrep) hr
      | revert hr
        dsimp only
        cases k c lst with
        | send m k' =>
          obtain ⟨r, f'⟩ := r
          rintro ⟨st, rfl, hs, hF'⟩
          exact ⟨out, rfl, hl' ▸ hrep, .inl (congrArg some (hl'.trans hl)), f', hs ▸ rfl, hF'⟩
        | done κ => exact late_step X hch (hl'.trans hl) (hl' ▸ hrep)
        | fail => obtain ⟨r, f'⟩ := r; rintro ⟨a, rfl, ha⟩; exact ⟨a, ha, rfl, stop _ _⟩
        | ask z _ => cases z
theorem relays_of (W : Wraps X wrap chOf share round) {i parts f} (h : RelayFollows X t i parts rest y chOf share round f) :
    Relays X t i parts rest y ⟨wrap f, none, false⟩ :=
  let ⟨F, hF, hch, k, hk, h0⟩ := h
  ⟨KeyingAt X wrap chOf t y F, k, hk, ⟨.inl rfl, f, rfl, h0⟩, fun _ _ _ _ hA hH => keying_round X W hF hch hH hA⟩
end
theorem wraps_keygen : Wraps X .KeyGen (·.inner.ch) keyShare
    fun s inc => moulin_helped.keygen.KeyGen.round (X := X.ext) s inc (Std.Array.repeat 64#usize 0#u8) := by
  refine ⟨fun _ _ _ => rfl, fun f made ended inc P h => ?_⟩
  unfold moulin_helped.coordinator.Keying.follow
  refine spec_bind h ?_
  rintro ⟨(_ | _) | a, f'⟩ hP <;> (simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) <;> exact (spec_ok _).2 ⟨_, hP, rfl, by first | exact ⟨_, rfl, rfl⟩ | rfl⟩
theorem wraps_reshare : Wraps X .Reshare (·.ch) moveShare fun s inc => moulin_helped.reshare.Reshare.round (X := X.ext) s inc := by
  refine ⟨fun _ _ _ => rfl, fun f made ended inc P h => ?_⟩
  unfold moulin_helped.coordinator.Keying.follow
  refine spec_bind h ?_
  rintro ⟨(_ | _) | a, f'⟩ hP <;> (simp only [uncurry_apply_pair, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]) <;> exact (spec_ok _).2 ⟨_, hP, rfl, by first | exact ⟨_, rfl, rfl⟩ | rfl⟩
/-- The coordinator's relay of key generation and resharing: it forms each reply as the model does, and its follower takes
the steps of a party of the new committee, so the sharing that it ends with is the one that the parties store. -/
theorem keying_claim (hw : System.Platform.numBits = 64) (L : Laid G) : KeyingClaim X G := by
  intro c ρ y hc
  have oc : moulin_helped.committee.ours c ⦃ b => b = true ⦄ := by
    rw [Own.ours_eq, spec_ok]; exact decide_eq_true hc.2.2.2.1.2.2.2.1
  refine ⟨fun i hi => ?_, fun on view key old set hs hρ => ?_⟩
  · unfold moulin_helped.coordinator.Keying.keygen
    refine spec_bind oc fun b hb => ?_
    rw [if_pos hb]
    refine spec_bind (keygen_follows X hw L hc hi) fun kg hkg => ?_
    exact spec_bind (keygen_spec X hw L hc) fun task ht => spec_bind (task_write ht) fun v hv =>
      (spec_ok _).2 ⟨_, _, rfl, hv, relays_of X (wraps_keygen X) hkg⟩
  have oo : moulin_helped.committee.ours on.committee ⦃ b => b = true ⦄ := by
    rw [Own.ours_eq, spec_ok]; exact decide_eq_true hs.2.1.2.2.2.1.2.2.2.1
  refine ⟨fun S hS i hi => ?_, fun hno => ?_⟩ <;> unfold moulin_helped.coordinator.Keying.reshare <;>
    refine spec_bind oo fun b hb => ?_ <;> rw [if_pos hb] <;> refine spec_bind oc fun b hb => ?_ <;> rw [if_pos hb] <;>
    refine spec_bind (reshare_spec X hw L hs hc hρ set) fun o hO => ?_
  · obtain ⟨task, rfl, ht⟩ := hO.1 S hS
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    exact spec_bind (reshare_follows X L hs hc ht hi) fun rs hrs => spec_bind (task_write ht) fun v hv =>
      (spec_ok _).2 ⟨_, _, rfl, hv, relays_of X (wraps_reshare X) hrs⟩
  · cases o with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
    | some _ => obtain ⟨S, hS⟩ := hO.2 rfl; exact absurd hS (hno S)
end Refine.Helped.Coordinator
