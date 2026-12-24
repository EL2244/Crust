import Refine.MoulinHelped.Proof.Coordinator.KeyingSpec
import Refine.MoulinHelped.Proof.Coordinator.Pure
import Refine.MoulinHelped.Proof.Engine.CheckSpec
import Refine.MoulinHelped.Proof.Key.Whole
open Common MoulinMajority MoulinHelped
/-! # Key generation, run as the coordinator's follower -/
noncomputable section
namespace Refine.Helped.Key
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority MoulinHelped.ByteBlame Refine.Helped.Coordinator
variable {G : Setup} (X : Tables)

/-- The relay's link l and the link l' of the follower's state agree on what a reply reads. -/
structure Alike (l l' : Link G) : Prop where
  (party : l.party = l'.party) (t : l.task = l'.task) (parts : l.parts = l'.parts) (n : l.n = l'.n) (attempts : l.attempts = 0 ∧ l'.attempts = 0) (rid : l.sid = l'.sid)
  (dg : l.digest = l'.digest) (picks : l.picks = [] ∧ l'.picks = [])
variable (C : engine.Engine → Here G → ℕ → CheckRest G → Prop) (ρ : ℕ) (y : Bytes) (i : Party G)
def Follower (s : Whole) : Coordinator.Relay G → Prop
  | .early k l => ∃ H : Here G, Alike l H.l ∧ H.l.party = i ∧ Waiting' X .follower s.inner H ∧ s.testing = none ∧ EarlyAt X .follower 0 C ρ y s.inner H k
  | .late k l => ∃ (H : Here G) (sid : Dig) (keep : OutputShares), Alike l H.l ∧ H.l.party = i ∧ Waiting' X .follower s.inner H ∧ PastAt X .follower ρ y sid keep s H k
  | .stored l _ => ∃ H : Here G, Alike l H.l ∧ Waiting' X .follower s.inner H ∧ H.l.task = .keygen ρ ∧ GroupIs s.inner.ch.group H.l.task
  | .ended => True
variable {X C ρ y i} {l : Link G} {H : Here G} {s : keygen.KeyGen}
theorem Alike.fields (h : Alike l H.l) : l.fields = H.l.fields := by rw [Link.fields, Link.fields, if_pos h.attempts.1, if_pos h.attempts.2, h.t, h.n]
theorem Alike.sending (h : Alike l H.l) (b e li sp) {st : MoulinHelped.Step} (hs : (H.sending b e li sp st).l.picks = []) : Alike l (H.sending b e li sp st).l :=
  ⟨h.party, h.t, h.parts, h.n, h.attempts, h.rid, h.dg, h.picks.1, hs⟩
theorem Alike.relay (h : Alike l H.l) (w : Waiting' X .follower s H) (ht : H.l.task = .keygen ρ) (hg : GroupIs s.ch.group H.l.task) : l.attempts = 0 ∧ l.task.attempts = 0 ∧ GroupIs s.ch.group l.task ∧
    (RoundOk l ∧ l.fields ≠ [] ∧ FieldsAre l s.ch.fields.val ∨ TwoSums l s.ch.fields.val) :=
  ⟨h.attempts.1, by rw [h.t, ht]; rfl, h.t ▸ hg, .inl ⟨roundOk_session (h.t ▸ hg.sound) h.attempts.1 (.inl (by rw [h.t, ht]; rfl)), h.fields ▸ w.waits.2,
    by rw [FieldsAre, h.fields]; exact w.waits.1.fields.imp fun _ _ q => q.congr h.t (h.picks.1.trans h.picks.2.symm) (.inl h.n)⟩⟩
theorem Alike.why (h : Alike l H.l) {c rs} (hp : H.past = c :: rs) : ({ l := l, past := [c] } : Here G).why = H.why := by
  simp only [Here.why, h.t, h.n, h.attempts.1, h.attempts.2, hp, List.headD_cons]
theorem common_congr {l l' : Link G} (h1 : l.task = l'.task) (h2 : l.n = l'.n) (h3 : l.sid = l'.sid) (x s a c) : l.common x s a c = l'.common x s a c := by
  simp only [Link.common, h1, h2, h3]
/-- The symbols of points that fit also fit. -/
theorem fit_symbols {S : Finset (Party G)} {f : ℕ} {v : Party G → Vals} (h : fit G.point S f v ≠ none) (e : ℕ) :
    (fit G.point S f fun j => codeword f (v j) e).isSome = true := by
  unfold fit at h ⊢
  split_ifs at h with a
  · obtain ⟨c, hc⟩ := a
    refine (congrArg Option.isSome (dif_pos ⟨fun m => codeword f (c m) e, fun j hj => ?_⟩)).trans rfl
    funext g
    simp only [hc j hj, codeword, curve, Finset.sum_apply, Pi.smul_apply, smul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _)
  · exact absurd rfl h
/-- The relay's reply, as the follower's state takes it. -/
theorem Alike.reply (h : Alike l H.l) (hs : Sound H.l.task) (hm : H.l.task = .keygen ρ) {w v l' c lst} (q : relayRound X l w = .reply v l' c lst) (o : Host) :
    ∃ x, Passes X .follower H (v.common, []) x ∧ c = (H.landingAt X x v.common).r ∧ Alike l' (H.afterAt X o x v.common).l ∧
      if H.l.fields.any (· matches .batched ..) then (fit G.point H.l.task.parties H.l.task.f lst).isSome = true else lst = c.list := by
  have ht : H.l.task.attempts = 0 := by rw [hm]; rfl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (relay_cut X (roundOk_session (h.t ▸ hs) h.attempts.1 (.inl (by rw [h.t, hm]; rfl))) (h.t ▸ ht) h.attempts.1 q l.party).1
  have hx : l.cut v.common (v.own l.party) = some x := hx
  have cut : H.l.cut v.common (v.own l.party) = some x := by rw [← hx, cut_eq, cut_eq, h.fields, h.t, h.party]
  have c1 : ¬ RelayMissing l w := fun c => by rw [relay_missing X c] at q; cases q
  have c2 : ¬ RelayMisfit l w := fun c => by rw [relay_misfit X c1 c] at q; cases q
  have T := (took_afterAt X H o x v.common).link
  have au : H.auditAt X x = 0 := if_neg fun u => u.2 ht
  have sid : (if l.n = 0 then List.ofFn (X.hashOf "rid" (l.parts ++ (l.task.partyList ++ l.task.receiverList).map x.bytes)) else l.sid) = H.ridAt X x := by
    rw [Here.ridAt, h.n, h.parts, h.t, h.rid]; rfl
  unfold relayRound at q
  dsimp only at q
  unfold RelayMissing at c1
  rw [if_neg c1, if_neg (by exact c2)] at q
  injection q with q1 q2 q3 q4
  rw [q1, hx, Option.getD_some, sid] at q2 q3 q4
  refine ⟨x, (if_neg (by decide)).mpr ⟨rfl, _, cut⟩, ?_, ?_, ?_⟩
  · rw [← q3]; show _ = (H.linkAt X x v.common).common x _ (H.auditAt X x) _
    rw [au]; refine common_congr ?_ ?_ ?_ ..
    exacts [h.t, congrArg (· + 1) h.n, rfl]
  · rw [T, ← q2]
    exact ⟨h.party, h.t, h.parts, congrArg (· + 1) h.n, h.attempts, rfl, by show _ = hashed X _ _; rw [h.n, h.dg]; rfl, h.picks⟩
  · rw [← h.fields, ← h.t]
    rw [q3] at q4
    by_cases a : l.fields.any (· matches .batched ..) = true
    · rw [if_pos a, ← (if_pos a).symm.trans q4]; exact fit_symbols (fun u => c2 ⟨a, u⟩) _
    · rw [if_neg a]; exact ((if_neg a).symm.trans q4).symm
theorem spread_iff (ht : H.l.task = .keygen ρ) (h0 : H.l.attempts = 0) : H.l.fields.any (· matches .batched ..) = decide (H.l.n = 25) := by
  rw [Link.fields, if_pos h0, ht]
  by_cases a : H.l.n < 32
  · generalize H.l.n = n at a; interval_cases n <;> rfl
  · rw [List.getD_eq_default _ _ (not_lt.1 a), decide_eq_false (by omega)]; rfl
theorem settled_answered (p : PostCommit G Unit) : settled X l p {} = settled X l (answered X p) {} := by
  have a : ∀ rho, Coordinator.answer X l (.matrix rho) = X.ora (.a rho) := fun _ => by rw [answer_eq]; rfl
  have b : ∀ sid ω, Coordinator.answer X l (.weights sid ω) = X.ora (.tie sid ω) := fun _ _ => by rw [answer_eq]; rfl
  unfold answered
  split
  · rw [settled, a]
    split
    · rename_i e; rw [e, settled, b]; rfl
    · rfl
  · rfl
theorem follow_late {sid keep p r c rs} (h : PastTurn X .follower ρ y sid keep H (answered X p) r) (a : Alike l H.l) (hi : H.l.party = i)
    (ht : H.l.task = .keygen ρ) (hp : H.past = c :: rs) : FollowLate X (Follower X C ρ y i) y keyShare l c p r := by
  unfold FollowLate
  rw [settled_answered]
  generalize answered X p = f at h
  cases f with
  | fail => exact ⟨_, h.1, a.why hp ▸ names_fault _ _⟩
  | send S k =>
    obtain ⟨st, v, q1, -, -, q4, q5⟩ := h
    exact ⟨_, q1, rfl, _, sid, keep, a.sending _ _ _ _ (by revert st; cases S.step <;> first | exact fun _ => rfl | exact False.elim), hi, q5, q4⟩
  | done => exact h.elim
  | ask z k =>
    cases z with
    | store key share =>
      obtain ⟨e, -, x, v, q1, q2, -, -, -, q5, q6, -⟩ := h
      rw [settled, show k (Coordinator.answer X l (.store key share)) = _ from e]
      exact ⟨_, _, q1, rfl, a.dg ▸ q2, _, a.sending _ _ _ _ rfl, q6, ht, q5.group⟩
    | _ => exact h.elim
theorem follower_rounds (K : Checks X .follower C) : FollowerRounds X (Follower X C ρ y i) (fun l => keygenFinish (.keygen ρ) i (fix 64 l.sid) 0 0) y keyShare
    fun s inc => moulin_helped.keygen.KeyGen.round (X := X.ext) s inc (Std.Array.repeat 64#usize 0#u8) := by
  intro s x w v l' c lst inc h hu q
  cases x with
  | early k l =>
    obtain ⟨H, a, hi, W, ht, h⟩ := h
    obtain ⟨x, p, rfl, a', e⟩ := a.reply h.ch.group.sound h.task q ⟨0, 0, 0⟩
    have := h.le
    rw [spread_iff h.task h.attempts, if_neg (by simp; omega)] at e
    have e' : (H.landingAt X x v.common).lst = lst := by rw [e]; exact if_neg (by simp [h.spread])
    obtain ⟨e1, e2, -, -, -, -, -, e8⟩ := after_link (X := X) (H := H) ⟨0, 0, 0⟩ x v.common
    refine spec_mono (whole_early K ht h W inc _ (hu ▸ p) ⟨0, 0, 0⟩ nofun) fun r ⟨u, t1⟩ => ?_
    simp only [hu, e'] at u
    dsimp only
    generalize k _ lst = f at u ⊢
    generalize H.afterAt X ⟨0, 0, 0⟩ x v.common = H' at *
    cases f with
    | fail => exact ⟨_, u.1, a'.why e8 ▸ names_fault _ _⟩
    | send S k' =>
      obtain ⟨st, z, q1, -, -, q4, q5⟩ := u
      exact ⟨_, q1, rfl, _, a'.sending _ _ _ _ (by rw [st]; split_ifs <;> rfl), e2.trans hi, q5, t1, q4⟩
    | done κ =>
      dsimp only
      rw [a'.rid, u.2.1, fix_ofFn, keying_eq, ← u.1, ← hi, ← e2]
      obtain ⟨b, -, z, q1, q2, q3, q4, q5⟩ := u
      exact follow_late (H := passed H') (p := .send (moveSent H') _) ⟨trivial, z, q1, q2, q3, .inl ⟨t1, q4⟩, q5⟩
        ⟨a'.party, a'.t, a'.parts, a'.n, a'.attempts, a'.rid, a'.dg, a'.picks⟩ rfl b e8
    | ask z => exact z.elim
  | late k l =>
    obtain ⟨H, sid, keep, a, hi, W, h⟩ := h
    obtain ⟨hc, tk, -⟩ := h.facts
    obtain ⟨x, p, rfl, a', e⟩ := a.reply hc.group.sound tk q ⟨0, 0, 0⟩
    rw [spread_iff tk a.attempts.2] at e
    obtain ⟨e1, e2, -, -, -, -, -, e8⟩ := after_link (X := X) (H := H) ⟨0, 0, 0⟩ x v.common
    obtain ⟨ht, h⟩ | h := h
    swap
    · have n : H.l.n ≠ 25 := by obtain ⟨_, _, _, _, _, _, -, _, _, -⟩ := h; omega
      obtain rfl := (if_neg fun u => n (of_decide_eq_true u)).mp e
      refine spec_mono (whole_test (sid := sid) h W inc _ (hu ▸ p) ⟨0, 0, 0⟩) fun r u => ?_
      simp only [hu] at u
      exact follow_late u a' (e2.trans hi) (e1.trans tk) e8
    refine spec_mono (whole_late ht h W inc _ (hu ▸ p) ⟨0, 0, 0⟩ (lst := lst) ?_) fun r u => ?_
    · simp only [hu, true_and]
      by_cases n : H.l.n = 25
      · rw [if_pos n]; exact (if_pos (decide_eq_true n)).mp e
      · rw [if_neg n, (if_neg fun u => n (of_decide_eq_true u)).mp e]; refine (if_neg ?_).symm
        rcases h.stage with u | u | u | u
        exacts [by simp [u.2.1], by simp [u.2.1], absurd u.1 n, by simp [u.2.1]]
    · simp only [hu] at u
      exact follow_late u a' (e2.trans hi) (e1.trans tk) e8
  | _ => exact q.elim
end Refine.Helped.Key
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Refine.Helped.Key
variable {G : Setup} (X : Tables)
/-- The follower of key generation. -/
theorem keygen_follows (hw : System.Platform.numBits = 64) (L : Laid G) {c : committee.Committee} {ρ : ℕ} {y : Bytes}
    (hc : CommitteeIs (G := G) c ρ y) {i : Party G} (hi : i ∈ G.members ρ) : moulin_helped.keygen.KeyGen.follow (X := X.ext) c ⦃ s =>
      let t : MoulinHelped.Task G := .keygen ρ
      RelayFollows X t i (taskParts X y [] [] t) (fun l => keygenFinish t i (fix 64 l.sid) 0 0) y (·.inner.ch) keyShare
        (fun s inc => moulin_helped.keygen.KeyGen.round (X := X.ext) s inc (Std.Array.repeat 64#usize 0#u8)) s ⦄ := by
  obtain ⟨C, K⟩ := checks (G := G) X .follower
  let H : Here G := (Here.begin i (.keygen ρ) (taskParts X y [] [] (.keygen ρ : MoulinHelped.Task G))).sending {} ∅ false false .other
  obtain ⟨g0, eg⟩ : ∃ g, pairs.Greeting.Insts.CoreDefaultDefault.default = ok g := ⟨_, by
    simp only [pairs.Greeting.Insts.CoreDefaultDefault.default, Moulin.secret_new, empty_eq, bind_tc_ok]; rfl⟩
  unfold moulin_helped.keygen.KeyGen.follow keygen.KeyGen.follow
  simp only [bind_assoc_eq]
  refine spec_bind (keygen_spec X hw L hc) fun tk htk => ?_
  simp only [empty_eq, Std.lift, bind_tc_ok, eg, bind_assoc_eq]
  refine spec_bind (fields_spec X .follower (H := H) htk.group rfl rfl rfl _ _ {} fun u => absurd rfl u) fun m hm =>
    spec_bind (follower_spec (H := H) htk.group (mem_partiesOf.2 (.inl hi)) ⟨rfl, rfl⟩) fun ch hch =>
    spec_bind (Key.new_spec (role := .follower) (kem := 0) (C := C) (H := H) hw L hc rfl rfl ⟨rfl, rfl, rfl, rfl⟩ nofun hch.1 hm (fun u => absurd rfl u) nofun ⟨rfl, rfl, rfl⟩)
      fun ⟨s, v⟩ ⟨_, u2, u3⟩ => spec_bind ((spec_ok s).2 rfl) fun _ e => e ▸ (spec_ok _).2 ⟨Follower X C ρ y i, follower_rounds K, fun s x h => ?_, _, member_eq _ _,
        H, ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, u3, rfl, u2⟩
  cases x with
  | early k l => obtain ⟨H, a, -, W, -, h⟩ := h; exact a.relay W h.task h.ch.group
  | late k l => obtain ⟨H, _, _, a, -, W, h⟩ := h; exact a.relay W h.facts.2.1 h.facts.1.group
  | stored l key => obtain ⟨H, a, W, t, g⟩ := h; exact a.relay W t g
  | ended => trivial
end Refine.Helped.Coordinator
