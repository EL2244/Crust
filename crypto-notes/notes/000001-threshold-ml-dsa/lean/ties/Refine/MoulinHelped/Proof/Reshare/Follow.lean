import Refine.MoulinHelped.Proof.Coordinator.KeyingSpec
import Refine.MoulinHelped.Proof.Reshare.Claim
open Common MoulinHelped
/-! # The coordinator's follower of resharing -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.Reshare
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Refine.Helped.Coordinator
open moulin_helped.reshare (Reshare)
variable {G : Setup} {X : Tables} {p : Fixed G} {s : Reshare} {H : Here G}

/-- The relay's link l and the follower's link m agree in all that the rounds read. -/
structure Alike (l m : Link G) : Prop where
  (t : l.task = m.task) (party : l.party = m.party) (parts : l.parts = m.parts) (n : l.n = m.n) (rid : l.sid = m.sid) (dg : l.digest = m.digest)
  (attempts : l.attempts = m.attempts) (picks : l.picks = [])
/-- The follower stands where the relay does. -/
def Follower (X : Tables) (p : Fixed G) (i : Party G) (s : Reshare) : Coordinator.Relay G → Prop
  | .early k l => ∃ H lock, Alike l H.l ∧ (H.l.picks = [] ∧ H.l.party = i) ∧ At X .follower p s H (.early k lock)
  | .late k l => ∃ H keep, Alike l H.l ∧ (H.l.picks = [] ∧ H.l.party = i) ∧ At X .follower p s H (.late keep k)
  | .stored l _ => ∃ H keep, Alike l H.l ∧ (H.l.picks = [] ∧ H.l.party = i) ∧ At X .follower p s H (.stored keep)
  | .ended => True
theorem Alike.fields {l m : Link G} (h : Alike l m) (z : m.attempts = 0) : l.fields = m.fields := by
  rw [Link.fields, Link.fields, if_pos z, if_pos (h.attempts.trans z), h.t, h.n]
theorem relay_ch {y l} (a : Alike l H.l) (b : H.l.picks = []) (h : At X .follower p s H y) : l.attempts = 0 ∧ l.task.attempts = 0 ∧ GroupIs s.ch.group l.task ∧
    (RoundOk l ∧ l.fields ≠ [] ∧ FieldsAre l s.ch.fields.val ∨ TwoSums l s.ch.fields.val) := by
  obtain ⟨ht, h0, so⟩ := h.task
  have z := a.attempts.trans h0
  have one {e K} (W : Waiting' X .follower p e s K) (hl : K.l = H.l) : RoundOk l ∧ l.fields ≠ [] ∧ FieldsAre l s.ch.fields.val := by
    have n3 : H.l.n ≠ 3 := fun n => by
      have := (hl ▸ W.flies.ok).sums
      rw [fields_eq ht h0, n] at this
      exact hl ▸ W.base.new_ne <| this _ _ (List.mem_singleton_self _)
    refine ⟨roundOk_session (a.t ▸ so) z (.inr (a.n ▸ n3)), a.fields h0 ▸ hl ▸ W.waits.2, ?_⟩
    rw [FieldsAre, a.fields h0, ← hl]
    exact W.waits.1.fields.imp fun c f e => e.congr (hl ▸ a.t) (hl ▸ a.picks.trans b.symm) (.inl (hl ▸ a.n))
  refine ⟨z, by rw [a.t, ht]; rfl, by have := h.base.1.ch.group; unfold coded at this; split at this <;> exact a.t ▸ this, ?_⟩
  cases h with
  | greet w | deal w | lock w | test w | stored w => exact .inl (one w rfl)
  | sum w n _ _ f =>
    refine .inr ⟨a.t ▸ w.new_ne, by rw [a.n, n]; simp, by rw [a.fields h0, fields_eq ht h0, n, a.t]; rfl, ?_⟩
    rw [a.t]; exact f.imp fun c f e => e.congr a.t (a.picks.trans b.symm) (.inl a.n)
theorem follow_late {l : Link G} {c : Broadcast G} {keep f r} (a : Alike l H.l) (e : ({ l := l, past := [c] } : Here G).why = H.why)
    (h : WentLate X .follower p H keep f r) : FollowLate X (Follower X p H.l.party) p.new moveShare l c f r := by
  have al (b ec li sp st) : Alike l (H.sending b ec li sp st).l := ⟨a.t, a.party, a.parts, a.n, a.rid, a.dg, a.attempts, a.picks⟩
  cases f with
  | done => exact h.elim
  | fail => exact ⟨_, h.1, e ▸ names_fault _ _⟩
  | send y k =>
    obtain ⟨-, st, v, -, b⟩ := h
    split_ifs at b
    · cases b.2.2
    · exact ⟨_, b.1, rfl, _, keep, al .., ⟨picks_sending st .., rfl⟩, b.2⟩
  | ask z k =>
    cases z with
    | store key' sh =>
      obtain ⟨rfl, e, -, v, y, a1, -, a3, a4, -⟩ := h
      unfold FollowLate
      rw [settled, show k (Coordinator.answer X l (.store (moved p.key p.ρ) sh)) = _ from e]
      exact ⟨_, _, a1, rfl, a.dg ▸ a4, _, keep, al .., ⟨rfl, rfl⟩, a3⟩
    | _ => exact h.elim
/-- A round of the follower on the common part of the relay's reply. -/
theorem follow_round (hG : Laid G) {y l w v l' c lst} (a : Alike l H.l) (b : H.l.picks = []) (h : At X .follower p s H y) (inc : Slice U8)
    (hu : unframe (bytes inc.val) = (v.common, [])) (hr : relayRound X l w = .reply v l' c lst) :
    Reshare.round (X := X.ext) s inc ⦃ r => ∃ H1, Alike l' H1.l ∧ ({ l := l', past := [c] } : Here G).why = H1.why ∧ H1.l.task = p.t ∧
      H1.l.party = H.l.party ∧ Went X .follower p H1 c lst r y ⦄ := by
  obtain ⟨ht, h0, so⟩ := h.task
  obtain ⟨z, z', -, ok⟩ := relay_ch a b h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (ok.elim (fun ok => (relay_cut X ok.1 z' z hr l.party).1) fun ok => (relay_cut_two X ok hr l.party).1)
  have f := a.fields h0
  have hx' : H.l.cut v.common (v.own l.party) = some x := by rw [← hx]; unfold Link.cut; rw [← f, ← a.t, ← a.party]
  have ns : l.fields.any (· matches .batched ..) = false := by
    rw [List.any_eq_false]; intro g hg u
    cases g <;> simp at u
    rcases ok with ok | ok
    · exact absurd (ok.1.spread _ _ hg).1 (by rw [a.t, ht]; exact (ht ▸ so.task).2.2.2.2.2.ne_empty)
    · simp [ok.one] at hg
  unfold relayRound at hr
  dsimp only at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  injection hr with e1 e2 e3 e4
  replace e4 := (if_neg fun u => Bool.false_ne_true (ns.symm.trans u)).symm.trans e4
  rw [e1, show l.cut v.common (v.own l.party) = some x from hx, Option.getD_some] at e2 e3 e4
  rw [@round_eq X.ext]
  refine spec_bind (land_spec h inc) fun ⟨r, ch⟩ ⟨cl, t⟩ => ?_
  rw [hu] at t
  obtain ⟨d, rfl, hd, hc⟩ := (if_neg nofun).mp t _ x rfl hx'
  have k := took_afterAt X H ⟨0, 0, 0⟩ x v.common
  have li : c.list = (H.landingAt X x v.common).r.list := by rw [← e3]; simp only [Here.landingAt, Here.linkAt, Link.common, a.t]
  have su : c.sum = (H.landingAt X x v.common).r.sum := by rw [← e3]; rfl
  have ls : (H.landingAt X x v.common).lst = lst := by rw [← e4, e3, li]; exact if_neg (by simp [h.base.2.2.1])
  have al : Alike l' (H.afterAt X ⟨0, 0, 0⟩ x v.common).l := by
    rw [k.link, ← e2]
    refine ⟨a.t, a.party, a.parts, congrArg (· + 1) a.n, ?_, ?_, a.attempts, a.picks⟩ <;>
      simp only [Here.linkAt, Here.ridAt, hashed, a.t, a.n, a.rid, a.dg, a.parts]
  refine spec_mono (went hG h (o := ⟨0, 0, 0⟩) (fun u => by cases u) hc cl hd) fun r hr => ⟨_, al, ?_, k.t.trans ht, k.party, ?_⟩
  · unfold Here.why
    simp only [al.t, al.n, al.attempts, k.past, List.headD_cons, li, su]
  · rw [ls] at hr
    cases h with
    | sum => simp only [Went, afterSum, su] at hr ⊢; exact hr
    | @test keep d j z =>
      have e (a b) : afterList p H.l.task H.l.party d j z a lst = afterList p H.l.task H.l.party d j z b lst := by unfold afterList; cases 4 - j <;> rfl
      simp only [Went] at hr ⊢; exact e .. ▸ hr
    | _ => exact hr
end Refine.Helped.Reshare

namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Refine.Helped.Reshare
open moulin_helped.reshare (Reshare)
variable {G : Setup} (X : Tables)
/-- The follower of resharing, which follows a party of the new committee. -/
theorem reshare_follows (L : Laid G) {on : committee.Shared} {c : committee.Committee}
    {view old new : Bytes} {key : KeyInfo} {ρ : ℕ} (hs : SharedIs (G := G) X on view key old) (hc : CommitteeIs (G := G) c ρ new)
    {S : Finset (Party G)} {task : committee.Task} (ht : TaskIs task (.reshare S key ρ : MoulinHelped.Task G) (taskParts X old new view (.reshare S key ρ : MoulinHelped.Task G)))
    {i : Party G} (hi : i ∈ G.members ρ) : Reshare.follow (X := X.ext) task on c ⦃ s =>
      let t : MoulinHelped.Task G := .reshare S key ρ
      RelayFollows X t i (taskParts X old new view t) (fun _ => resharing t i key ρ 0) new (·.ch) moveShare
        (fun s inc => Reshare.round (X := X.ext) s inc) s ⦄ := by
  let p : Fixed G := ⟨S, key, ρ, new, 0, 0⟩
  let H : Here G := Here.begin i p.t (taskParts X old new view p.t)
  have mi : i ∈ partyList p.t := mem_partiesOf.2 (.inr hi)
  have ne : p.t.receivers ≠ ∅ := ne_empty_of_mem (show i ∈ p.t.receivers from hi)
  unfold Reshare.follow
  simp only [group_clone, bind_tc_ok, pairs.Greeting.Insts.CoreDefaultDefault.default, Moulin.secret_new, empty_eq, Std.lift, task_clone]
  refine spec_bind (fields_spec X .follower (H := H.sending {} ∅ false false .other) ht.group rfl rfl rfl _ _ {} fun u => absurd rfl u) fun m hm => ?_
  refine spec_bind (follower_spec (H := H) ht.group mi ⟨rfl, rfl⟩) fun ch ⟨c1, _⟩ => ?_
  refine spec_bind (new_spec' (role := .follower) (p := p) (H := H) ⟨rfl, c1, ht, ⟨rfl, rfl⟩, ⟨hc, hs.2.2⟩, .inr ⟨rfl, hi⟩, nofun, nofun, rfl⟩ rfl
    (fun u => absurd rfl u) hm) fun ⟨s, v⟩ ⟨_, _, a4⟩ => (spec_ok _).2 ?_
  refine ⟨Follower X p i, fun s x w v l' c lst inc hF hu hr => ?_, fun s x h => ?_,
    afterGreet p.t i, (member_eq p.t i).trans (congrArg _ (first_stage ne i)), _, false, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
      .greet (a4 s.held) rfl nofun (fun u => absurd hi (disjoint_left.1 (disjoint_old_new ht.group.sound.task) u))⟩
  · cases x with
    | early k l =>
      obtain ⟨H, lock, a, ⟨b, rfl⟩, h⟩ := hF
      refine spec_mono (follow_round L a b h inc hu hr) fun r ⟨H1, a1, a2, a3, a4, a5⟩ => ?_
      dsimp only [Went] at a5 ⊢
      split at a5
      · rename_i z k' e
        obtain ⟨-, u, b1, -, b3⟩ := a5
        rw [e]
        refine ⟨_, b1, rfl, H1.sent' z, _, ⟨a1.t, a1.party, a1.parts, a1.n, a1.rid, a1.dg, a1.attempts, a1.picks⟩, ⟨?_, a4⟩, b3⟩
        cases h <;> cases e <;> rfl
      · rename_i κ e
        rw [e, resharing_eq, ← a4, show Task.reshare S key ρ = H1.l.task from a3.symm]
        exact follow_late (H := passed H1) ⟨a1.t, a1.party, a1.parts, a1.n, a1.rid, a1.dg, a1.attempts, a1.picks⟩ a2 a5.2
      · exact a5.elim
    | late k l =>
      obtain ⟨H, keep, a, ⟨b, rfl⟩, h⟩ := hF
      exact spec_mono (follow_round L a b h inc hu hr) fun r ⟨H1, a1, a2, _, a4, a5⟩ => a4 ▸ follow_late a1 a2 a5
    | _ => exact hr.elim
  · cases x with
    | ended => trivial
    | _ => obtain ⟨H, _, a, b, h⟩ := h; exact relay_ch a b.1 h
end Refine.Helped.Coordinator
