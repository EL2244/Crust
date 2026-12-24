import Refine.MoulinMajority.Proof.Coordinator.Consistent
import Refine.MoulinMajority.Proof.Key.Follow
import Refine.MoulinMajority.Proof.Reshare.Follow
open Common MoulinMajority MoulinMajority.ByteBlame
/-! # The relay of key generation and resharing -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables)

theorem told_eq {l : Link G} {j : Party G} {p : ByteBlame.Parts G} (h : Parted l j p) {w x} (hf : l.fields = [.batched w x]) (hj : j ∈ l.task.partyList) :
    p.toCoordinator = MoulinMajority.unpack [x] (entryOf p 0) := by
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
    rw [show decide (routeOf (Field.batched w (false, 1536) : MoulinMajority.Field G) = wire.Route.Spread) = true by simp [routeOf], if_pos rfl]
    have hn := (ok.spread _ _ (List.mem_of_getElem? hf0)).1
    refine spec_bind (consistent_spec ok hn hf0 hc hg rfl rfl (F := [(false, 1536)]) (fun _ => rfl) (by simp) (by simp) hm
      (due := alloc.vec.Vec.new U8) (d := none) (by simp [DueIs])) fun r hr => ?_
    dsimp only at hr
    rw [if_neg (by simp)] at hr
    have ag : ∀ j ∈ l.task.parties, (m j).toCoordinator = MoulinMajority.unpack [(false, 1536)] (entryOf (m j) 0) := fun j hj =>
      told_eq (hm.at (mem_partiesOf.2 (.inl hj))).2.1 hone (mem_olds.2 hj)
    have any : l.fields.any (· matches .batched ..) = true := by rw [hone]; rfl
    have fe := fit_isSome_congr (f := l.task.f) ag
    cases e : fit G.point l.task.parties l.task.f fun j => MoulinMajority.unpack [(false, 1536)] (entryOf (m j) 0) <;> rw [e] at hr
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
  · rwa [formedAll_keying ht ok.sound hz] at ho
  · have wf : WordFits l [] := fun f hf' hr => absurd hr (kf f hf').1
    obtain ⟨j, hj⟩ := hg.sound.task.2.1
    have := (formed_cuts ok (short_session ok.sound hz) parted wf 0 j).2.1
    rw [← ho.1] at this; simpa [bytes_length] using this

/-- What the coordinator's state of key generation or resharing stands for: a follower at a state F, the public part of the
new sharing with the follower's channel, or the end. -/
def KeyingAt (t : MoulinMajority.Task G) (y : Bytes) (F₁ : keygen.KeyGen → Relay G → Prop) (F₂ : reshare.Reshare → Relay G → Prop)
    (s : coordinator.Keying) (x : Relay G) : Prop :=
  (x.task = some t ∨ x = .ended) ∧ match s with
  | .KeyGen f => F₁ f x ∧ ((∃ k l, x = .early k l) ∨ ∃ k l, x = .late k l)
  | .Reshare f => F₂ f x ∧ ((∃ k l, x = .early k l) ∨ ∃ k l, x = .late k l)
  | .Stored sh ch => ∃ l key, x = .stored l key ∧ RelayCh ch x ∧ SharedIs (G := G) X sh l.digest key y
  | .Ended => x = .ended

section
variable {t : MoulinMajority.Task G} {y : Bytes} {rest : Link G → PostCommit G Unit} {F₁ : keygen.KeyGen → Relay G → Prop} {F₂ : reshare.Reshare → Relay G → Prop}
  {ms : Messages} {w : Words G}

theorem round_of_turn (s : coordinator.Keying) {P : core.result.Result (coordinator.Turn committee.Shared) Abort × coordinator.Keying → Prop}
    (h : coordinator.Keying.turn (X := X.ext) s ms ⦃ r => match r with | .Ok (n, tu) => P (.Ok tu, n) | .Err e => P (.Err e, .Ended) ⦄) :
    coordinator.Keying.round (X := X.ext) s ms ⦃ P ⦄ := by
  unfold coordinator.Keying.round
  dsimp only [core.mem.replace]
  refine spec_bind h fun r hr => ?_
  rcases r with ⟨n, tu⟩ | e
  · simpa [core.result.Result.Insts.CoreOpsTry.branch] using hr
  · simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using hr
theorem ended_round (x : Relay G) (hA : KeyingAt X t y F₁ F₂ .Ended x) :
    coordinator.Keying.round (X := X.ext) .Ended ms ⦃ r => RelayRound X (KeyingAt X t y F₁ F₂) rest y w r x ⦄ := by
  obtain ⟨-, rfl⟩ := hA
  refine round_of_turn X _ ?_
  unfold coordinator.Keying.turn
  simp [RelayRound, KeyingAt]
theorem stored_round (hH : Hears t ms w) {sh ch x} (hA : KeyingAt X t y F₁ F₂ (.Stored sh ch) x) :
    coordinator.Keying.round (X := X.ext) (.Stored sh ch) ms ⦃ r => RelayRound X (KeyingAt X t y F₁ F₂) rest y w r x ⦄ := by
  obtain ⟨ht, l, key, rfl, ⟨ok, hz, ht0, hne, hf, hg⟩, hs⟩ := hA
  have hl : l.task = t := by simpa [Relay.task] using ht
  refine round_of_turn X _ ?_
  unfold coordinator.Keying.turn
  refine spec_bind (relay_spec X ok ht0 hz hf hne hg (hl ▸ hH)) fun r hr => ?_
  simp only [RelayRound]
  cases hR : relayRound X l w <;> rw [hR] at hr <;> dsimp only at hr ⊢
  · subst hr; simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, KeyingAt]
  · subst hr; simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, KeyingAt]
  · obtain ⟨out, rfl, hrep, -⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, spec_ok]
    exact ⟨sh, out, rfl, hrep, hs, .inr rfl, rfl⟩
/-- What the coordinator does once its follower of key generation has taken its round. -/
def afterKeyGen (r1 : core.result.Result (moulin_majority.Step committee.Share) Abort) (f1 : keygen.KeyGen) (out : wire.Reply) :
    Result (core.result.Result (coordinator.Keying × (coordinator.Turn committee.Shared)) Abort) := do
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | moulin_majority.Step.Send _ => Result.ok (core.result.Result.Ok (coordinator.Keying.KeyGen f1, coordinator.Turn.Reply out))
    | moulin_majority.Step.Done share _ =>
      Result.ok (core.result.Result.Ok (coordinator.Keying.Stored share.public f1.ch, coordinator.Turn.Reply out))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Keying × (coordinator.Turn committee.Shared)) (core.convert.FromSame Abort) residual
/-- The round past the commit point, in which the follower may store. -/
theorem late_keygen (hch : ∀ s x, F₁ s x → RelayCh s.ch x) {l' : Link G} {c : Broadcast G} {v : ByteBlame.View G} {out : wire.Reply} (hl' : l'.task = t)
    (hrep' : ReplyIs l'.task out v) {p : PostCommit G Unit} {r1 f1} (h : FollowLate X F₁ y keyShare l' c p (r1, f1)) :
    afterKeyGen r1 f1 out ⦃ r => match r with
      | .Ok (n, tu) => (match settled X l' p {} with
        | (.send _ k, seen) => ∃ out', core.result.Result.Ok (E := Abort) tu = .Ok (.Reply out') ∧ ReplyIs l'.task out' v ∧
            KeyingAt X t y F₁ F₂ n (seen.key.elim (.late k l') (.stored l'))
        | _ => ∃ a, Names a (.failed ({ l := l', past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ } ∧
            core.result.Result.Ok (E := Abort) tu = .Err a ∧ KeyingAt X t y F₁ F₂ n .ended)
      | .Err e => (match settled X l' p {} with
        | (.send _ k, seen) => ∃ out', core.result.Result.Err (T := coordinator.Turn committee.Shared) e = .Ok (.Reply out') ∧
            ReplyIs l'.task out' v ∧ KeyingAt X t y F₁ F₂ .Ended (seen.key.elim (.late k l') (.stored l'))
        | _ => ∃ a, Names a (.failed ({ l := l', past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ } ∧
            core.result.Result.Err (T := coordinator.Turn committee.Shared) e = .Err a ∧ KeyingAt X t y F₁ F₂ .Ended .ended) ⦄ := by
  unfold FollowLate at h
  have hrep'' : ReplyIs t out v := hl' ▸ hrep'
  rcases hs : settled X l' p {} with ⟨q, seen⟩
  rw [hs] at h
  dsimp only at h ⊢
  cases q with
  | send m k =>
    dsimp only at h ⊢
    cases hk : seen.key with
    | none =>
      rw [hk] at h; obtain ⟨st, rfl, hst, hF'⟩ := h
      cases st with
      | Send m' => simp [afterKeyGen, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hF', hl', hrep'', Relay.task]
      | Done s' _ => cases hst
    | some key =>
      rw [hk] at h; obtain ⟨st, sh, rfl, hst, hsh, hF'⟩ := h
      cases st with
      | Send m' => cases hst
      | Done s' _ =>
        simp only [keyShare, Option.some.injEq] at hst; subst hst
        simp [afterKeyGen, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hl', hrep'', hsh, hch _ _ hF', Relay.task]
  | _ =>
    dsimp only at h ⊢
    obtain ⟨a, rfl, ha⟩ := h
    simp [afterKeyGen, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, KeyingAt, ha]
theorem keygen_round (hF : FollowerRounds X F₁ rest y keyShare (fun s inc => keygen.KeyGen.round (X := X.ext) s inc (Std.Array.repeat 64#usize 0#u8)))
    (hch : ∀ s x, F₁ s x → RelayCh s.ch x) (hH : Hears t ms w) {f : keygen.KeyGen} {x : Relay G} (hA : KeyingAt X t y F₁ F₂ (.KeyGen f) x) :
    coordinator.Keying.round (X := X.ext) (.KeyGen f) ms ⦃ r => RelayRound X (KeyingAt X t y F₁ F₂) rest y w r x ⦄ := by
  obtain ⟨ht, hFx, hrun⟩ := hA
  obtain ⟨l, hx⟩ : ∃ l, (∃ k, x = .early k l) ∨ ∃ k, x = .late k l := by
    rcases hrun with ⟨k, l, rfl⟩ | ⟨k, l, rfl⟩; exacts [⟨l, .inl ⟨k, rfl⟩⟩, ⟨l, .inr ⟨k, rfl⟩⟩]
  have hc := hch f x hFx
  obtain ⟨hok, hz, ht0, hne, hf, hg⟩ : RoundOk l ∧ l.attempts = 0 ∧ l.task.attempts = 0 ∧ l.fields ≠ [] ∧ FieldsAre l f.ch.fields.val ∧ GroupIs f.ch.group l.task := by
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact hc
  have hl : l.task = t := by rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simpa [Relay.task] using ht
  refine round_of_turn X _ ?_
  unfold coordinator.Keying.turn
  refine spec_bind (relay_spec X hok ht0 hz hf hne hg (hl ▸ hH)) fun r hr => ?_
  cases hR : relayRound X l w with
  | missing =>
    rw [hR] at hr; subst hr
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, RelayRound, hR, KeyingAt]
  | misfit =>
    rw [hR] at hr; subst hr
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, RelayRound, hR, KeyingAt]
  | reply v l' c lst =>
    rw [hR] at hr
    obtain ⟨out, rfl, hrep, hlen⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (shared_spec out hlen hg.sound.max) fun fr hfr => ?_
    have hinc : unframe (bytes (alloc.vec.Vec.deref fr).val) = (v.common, []) := by rw [deref_val, hfr, hrep.1]
    have hl' : l'.task = t := (relay_reply_t X hR).trans hl
    have hrep' : ReplyIs l'.task out v := by rw [relay_reply_t X hR]; exact hrep
    have hrep'' : ReplyIs t out v := hl ▸ hrep
    refine spec_bind (hF f x w v l' c lst _ hFx hinc (by rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact hR)) fun rr hrr => ?_
    obtain ⟨r1, f1⟩ := rr
    change afterKeyGen r1 f1 out ⦃ _ ⦄
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · dsimp only at hrr
      simp only [RelayRound, hR]
      cases hk : k c lst with
      | send m k' =>
        rw [hk] at hrr; obtain ⟨st, rfl, hst, hF'⟩ := hrr
        cases st with
        | Send m' => simp [afterKeyGen, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hF', hl', hrep'', Relay.task]
        | Done s' _ => cases hst
      | done κ => rw [hk] at hrr; exact late_keygen X hch hl' hrep' hrr
      | fail =>
        rw [hk] at hrr; obtain ⟨a, rfl, ha⟩ := hrr
        simp [afterKeyGen, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          KeyingAt, ha]
      | ask z _ => cases z
    · dsimp only at hrr
      simp only [RelayRound, hR]
      exact late_keygen X hch hl' hrep' hrr
/-- What the coordinator does once its follower of resharing has taken its round. -/
def afterReshare (r1 : core.result.Result (moulin_majority.Step (Option committee.Share)) Abort) (f1 : reshare.Reshare) (out : wire.Reply) :
    Result (core.result.Result (coordinator.Keying × (coordinator.Turn committee.Shared)) Abort) := do
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    match val1 with
    | moulin_majority.Step.Send _ => Result.ok (core.result.Result.Ok (coordinator.Keying.Reshare f1, coordinator.Turn.Reply out))
    | moulin_majority.Step.Done o _ =>
      match o with
      | none => Result.ok (core.result.Result.Ok (coordinator.Keying.Reshare f1, coordinator.Turn.Reply out))
      | some share => Result.ok (core.result.Result.Ok (coordinator.Keying.Stored share.public f1.ch, coordinator.Turn.Reply out))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (coordinator.Keying × (coordinator.Turn committee.Shared)) (core.convert.FromSame Abort) residual
/-- The round past the commit point, in which the follower may store. -/
theorem late_reshare (hch : ∀ s x, F₂ s x → RelayCh s.ch x) {l' : Link G} {c : Broadcast G} {v : ByteBlame.View G} {out : wire.Reply} (hl' : l'.task = t)
    (hrep' : ReplyIs l'.task out v) {p : PostCommit G Unit} {r1 f1} (h : FollowLate X F₂ y moveShare l' c p (r1, f1)) :
    afterReshare r1 f1 out ⦃ r => match r with
      | .Ok (n, tu) => (match settled X l' p {} with
        | (.send _ k, seen) => ∃ out', core.result.Result.Ok (E := Abort) tu = .Ok (.Reply out') ∧ ReplyIs l'.task out' v ∧
            KeyingAt X t y F₁ F₂ n (seen.key.elim (.late k l') (.stored l'))
        | _ => ∃ a, Names a (.failed ({ l := l', past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ } ∧
            core.result.Result.Ok (E := Abort) tu = .Err a ∧ KeyingAt X t y F₁ F₂ n .ended)
      | .Err e => (match settled X l' p {} with
        | (.send _ k, seen) => ∃ out', core.result.Result.Err (T := coordinator.Turn committee.Shared) e = .Ok (.Reply out') ∧
            ReplyIs l'.task out' v ∧ KeyingAt X t y F₁ F₂ .Ended (seen.key.elim (.late k l') (.stored l'))
        | _ => ∃ a, Names a (.failed ({ l := l', past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ } ∧
            core.result.Result.Err (T := coordinator.Turn committee.Shared) e = .Err a ∧ KeyingAt X t y F₁ F₂ .Ended .ended) ⦄ := by
  unfold FollowLate at h
  have hrep'' : ReplyIs t out v := hl' ▸ hrep'
  rcases hs : settled X l' p {} with ⟨q, seen⟩
  rw [hs] at h
  dsimp only at h ⊢
  cases q with
  | send m k =>
    dsimp only at h ⊢
    cases hk : seen.key with
    | none =>
      rw [hk] at h; obtain ⟨st, rfl, hst, hF'⟩ := h
      cases st with
      | Send m' => simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hF', hl', hrep'', Relay.task]
      | Done s' _ =>
        cases s' with
        | none => simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hF', hl', hrep'', Relay.task]
        | some _ => cases hst
    | some key =>
      rw [hk] at h; obtain ⟨st, sh, rfl, hst, hsh, hF'⟩ := h
      cases st with
      | Send m' => cases hst
      | Done s' _ =>
        cases s' with
        | none => cases hst
        | some s' =>
        simp only [moveShare, Option.map_some, Option.some.injEq] at hst; subst hst
        simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hl', hrep'', hsh, hch _ _ hF', Relay.task]
  | _ =>
    dsimp only at h ⊢
    obtain ⟨a, rfl, ha⟩ := h
    simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, KeyingAt, ha]
theorem reshare_round (hF : FollowerRounds X F₂ rest y moveShare (fun s inc => reshare.Reshare.round (X := X.ext) s inc))
    (hch : ∀ s x, F₂ s x → RelayCh s.ch x) (hH : Hears t ms w) {f : reshare.Reshare} {x : Relay G} (hA : KeyingAt X t y F₁ F₂ (.Reshare f) x) :
    coordinator.Keying.round (X := X.ext) (.Reshare f) ms ⦃ r => RelayRound X (KeyingAt X t y F₁ F₂) rest y w r x ⦄ := by
  obtain ⟨ht, hFx, hrun⟩ := hA
  obtain ⟨l, hx⟩ : ∃ l, (∃ k, x = .early k l) ∨ ∃ k, x = .late k l := by
    rcases hrun with ⟨k, l, rfl⟩ | ⟨k, l, rfl⟩; exacts [⟨l, .inl ⟨k, rfl⟩⟩, ⟨l, .inr ⟨k, rfl⟩⟩]
  have hc := hch f x hFx
  obtain ⟨hok, hz, ht0, hne, hf, hg⟩ : RoundOk l ∧ l.attempts = 0 ∧ l.task.attempts = 0 ∧ l.fields ≠ [] ∧ FieldsAre l f.ch.fields.val ∧ GroupIs f.ch.group l.task := by
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact hc
  have hl : l.task = t := by rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simpa [Relay.task] using ht
  refine round_of_turn X _ ?_
  unfold coordinator.Keying.turn
  refine spec_bind (relay_spec X hok ht0 hz hf hne hg (hl ▸ hH)) fun r hr => ?_
  cases hR : relayRound X l w with
  | missing =>
    rw [hR] at hr; subst hr
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, RelayRound, hR, KeyingAt]
  | misfit =>
    rw [hR] at hr; subst hr
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, RelayRound, hR, KeyingAt]
  | reply v l' c lst =>
    rw [hR] at hr
    obtain ⟨out, rfl, hrep, hlen⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    refine spec_bind (shared_spec out hlen hg.sound.max) fun fr hfr => ?_
    have hinc : unframe (bytes (alloc.vec.Vec.deref fr).val) = (v.common, []) := by rw [deref_val, hfr, hrep.1]
    have hl' : l'.task = t := (relay_reply_t X hR).trans hl
    have hrep' : ReplyIs l'.task out v := by rw [relay_reply_t X hR]; exact hrep
    have hrep'' : ReplyIs t out v := hl ▸ hrep
    refine spec_bind (hF f x w v l' c lst _ hFx hinc (by rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> exact hR)) fun rr hrr => ?_
    obtain ⟨r1, f1⟩ := rr
    change afterReshare r1 f1 out ⦃ _ ⦄
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · dsimp only at hrr
      simp only [RelayRound, hR]
      cases hk : k c lst with
      | send m k' =>
        rw [hk] at hrr; obtain ⟨st, rfl, hst, hF'⟩ := hrr
        cases st with
        | Send m' => simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hF', hl', hrep'', Relay.task]
        | Done s' _ =>
          cases s' with
          | none => simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch, KeyingAt, hF', hl', hrep'', Relay.task]
          | some _ => cases hst
      | done κ => rw [hk] at hrr; exact late_reshare X hch hl' hrep' hrr
      | fail =>
        rw [hk] at hrr; obtain ⟨a, rfl, ha⟩ := hrr
        simp [afterReshare, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
          KeyingAt, ha]
      | ask z _ => cases z
    · dsimp only at hrr
      simp only [RelayRound, hR]
      exact late_reshare X hch hl' hrep' hrr
end
/-- The coordinator's relay of key generation and resharing: it forms each reply as the model does, and its follower takes
the steps of a party of the new committee, so the sharing that it ends with is the one that the parties store. -/
theorem keying_claim (hw : System.Platform.numBits = 64) (L : Laid G) : KeyingClaim X G := by
  intro c ρ y hc
  refine ⟨fun i hi => ?_, fun on view key old set hs hρ => ?_⟩
  · unfold coordinator.Keying.keygen
    refine spec_bind (keygen_follows X hw L hc hi) fun kg hkg => ?_
    refine spec_bind (keygen_spec X hw L hc) fun task ht => spec_bind (task_write ht) fun v hv => (spec_ok _).2 ⟨hv, ?_⟩
    obtain ⟨F, hF, hch, k, hk, h0⟩ := hkg
    refine ⟨KeyingAt X (.keygen ρ) y F (fun _ _ => False), k, hk, ⟨.inl (by simp [Relay.task, Here.begin]), h0, .inl ⟨_, _, rfl⟩⟩, ?_⟩
    intro s x ms w hA hH
    rcases s with f | f | ⟨sh, ch⟩ | _
    · exact keygen_round X hF hch hH hA
    · exact absurd hA.2.1 id
    · exact stored_round X hH hA
    · exact ended_round X x hA
  · refine ⟨fun S hS i hi => ?_, fun hno => ?_⟩
    · unfold coordinator.Keying.reshare
      refine spec_bind (reshare_spec X hw L hs hc hρ set) fun o hO => ?_
      have ho := hO.1
      obtain ⟨task, rfl, ht⟩ := ho S hS
      simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
      refine spec_bind (reshare_follows X L hs hc ht hi) fun rs hrs => spec_bind (task_write ht) fun v hv => (spec_ok _).2 ⟨_, _, rfl, hv, ?_⟩
      obtain ⟨F, hF, hch, k, hk, h0⟩ := hrs
      refine ⟨KeyingAt X (.reshare S key ρ) y (fun _ _ => False) F, k, hk, ⟨.inl (by simp [Relay.task, Here.begin]), h0, .inl ⟨_, _, rfl⟩⟩, ?_⟩
      intro s x ms w hA hH
      rcases s with f | f | ⟨sh, ch⟩ | _
      · exact absurd hA.2.1 id
      · exact reshare_round X hF hch hH hA
      · exact stored_round X hH hA
      · exact ended_round X x hA
    · unfold coordinator.Keying.reshare
      refine spec_bind (reshare_spec X hw L hs hc hρ set) fun o hO => ?_
      have hsome := hO.2
      cases o with
      | none => simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
      | some _ => obtain ⟨S, hS⟩ := hsome rfl; exact absurd hS (hno S)
end Refine.Moulin.Coordinator
