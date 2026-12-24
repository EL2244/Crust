import Refine.MoulinHelped.Core.Proof.Field.WeighSpec
import Refine.MoulinHelped.Proof.Channel.Split
import Refine.MoulinHelped.Proof.Coordinator.Short
import MoulinMajority.Proof.AlgVals
open Common MoulinMajority MoulinHelped MoulinHelped.ByteBlame
/-! # What the relay of key generation and resharing asks of the parties' code, run as a follower -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} (X : Tables) {σ τ : Type}

/-- The forms of the old parties' sum and of the new parties' sum in round 4 of resharing. -/
abbrev heldSum : Form := [(false, 5912), (true, 2608)]
abbrev testSum : Form := [(false, 16), (true, 32)]
/-- The round of l is round 4 of resharing, whose one field stands as two fields cs in the code. -/
structure TwoSums (l : Link G) (cs : List wire.Field) : Prop where
  (new : l.task.receivers ≠ ∅) (later : l.n ≠ 0) (one : l.fields = [.sum (partyList l.task) (heldSum ++ testSum)])
  (fields : List.Forall₂ (FieldIs l) cs (twoSums l.task heldSum testSum))
/-- The follower's channel waits for the reply to the round of the relay's link. -/
def RelayCh (ch : channel.Channel) : Relay G → Prop
  | .early _ l | .late _ l | .stored l _ => l.attempts = 0 ∧ l.task.attempts = 0 ∧ GroupIs ch.group l.task ∧
      (RoundOk l ∧ l.fields ≠ [] ∧ FieldsAre l ch.fields.val ∨ TwoSums l ch.fields.val)
  | .ended => True
/-- What the relay makes of a step: a follower that goes on, or the public part of a share. -/
def keyShare : moulin_majority.Step committee.Share → Option committee.Shared | .Send _ => none | .Done s _ => some s.public
def moveShare : moulin_majority.Step (Option committee.Share) → Option committee.Shared | .Send _ => none | .Done s _ => s.map (·.public)
/-- The steps p past the commit point, on the link l, whose round took the values c. -/
def FollowLate (F : σ → Relay G → Prop) (y : Bytes) (share : moulin_majority.Step τ → Option committee.Shared) (l : Link G) (c : Broadcast G)
    (p : PostCommit G Unit) (r : core.result.Result (moulin_majority.Step τ) Abort × σ) : Prop :=
  match settled X l p {} with
  | (.send _ k, seen) => match seen.key with
    | none => ∃ st, r.1 = .Ok st ∧ share st = none ∧ F r.2 (.late k l)
    | some key => ∃ st s, r.1 = .Ok st ∧ share st = some s ∧ SharedIs (G := G) X s l.digest key y ∧ F r.2 (.stored l key)
  | _ => ∃ a, r.1 = .Err a ∧ Names a (.failed ({ l := l, past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ }
/-- The follower's rounds: on the common part of each reply that the relay forms, the code takes the step of the model's
party, with the steps rest past the commit point. -/
def FollowerRounds (F : σ → Relay G → Prop) (rest : Link G → PostCommit G Unit) (y : Bytes) (share : moulin_majority.Step τ → Option committee.Shared)
    (round : σ → Slice U8 → Result (core.result.Result (moulin_majority.Step τ) Abort × σ)) : Prop :=
  ∀ s x w v l' c lst (inc : Slice U8), F s x → unframe (bytes inc.val) = (v.common, []) →
    (match x with | .early _ l | .late _ l => relayRound X l w = .reply v l' c lst | _ => False) →
    round s inc ⦃ r => match x with
      | .early k _ => match k c lst with
        | .send _ k' => ∃ st, r.1 = .Ok st ∧ share st = none ∧ F r.2 (.early k' l')
        | .done _ => FollowLate X F y share l' c (rest l') r
        | _ => ∃ a, r.1 = .Err a ∧ Names a (.failed ({ l := l', past := [c] } : Here G).why) { host := ⟨0, 0, 0⟩ }
      | .late k _ => FollowLate X F y share l' c (k c lst) r
      | _ => True ⦄
/-- A follower of the task t that follows party i from the state s on. -/
def RelayFollows (t : MoulinHelped.Task G) (i : Party G) (parts : List Bytes) (rest : Link G → PostCommit G Unit) (y : Bytes) (chOf : σ → channel.Channel)
    (share : moulin_majority.Step τ → Option committee.Shared) (round : σ → Slice U8 → Result (core.result.Result (moulin_majority.Step τ) Abort × σ))
    (s : σ) : Prop :=
  ∃ F : σ → Relay G → Prop, FollowerRounds X F rest y share round ∧ (∀ s x, F s x → RelayCh (chOf s) x) ∧
    ∃ k, t.plan.party t i = .send {} k ∧ F s (.early k (Here.begin i t parts).l)

/-- The fields of the rounds of key generation and resharing: no word, no packed field, and a spread stands alone. -/
theorem keying_fields {l : Link G} (hs : Sound l.task) (ht : l.task.attempts = 0) (hz : l.attempts = 0) :
    (∀ f ∈ l.fields, routeOf f ≠ .Word ∧ ∀ e, f ≠ .packed e) ∧ ∀ w x, .batched w x ∈ l.fields → l.fields = [.batched w x] ∧ x = (false, 1536) := by
  have e : l.fields = l.task.rounds.getD l.n [] := if_pos hz
  by_cases c : l.task.rounds.length ≤ l.n
  · rw [e, List.getD_eq_default _ _ c]; simp
  have m : l.fields ∈ l.task.rounds := by rw [e, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  generalize l.fields = fs at m ⊢
  rcases et : l.task with ρ | ⟨S, key, K, k, w⟩ | ⟨S, key, ρ⟩
  · rw [et] at m
    simp only [Task.rounds, checkRounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [routeOf]
  · have := hs.task; rw [et] at this ht; have := this.2.2.2.1; simp only [Task.attempts] at ht; omega
  · rw [et] at m
    simp only [Task.rounds, tagTestRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [routeOf]
section
variable {l : Link G} {w : Words G}
/-- The messages of the relay's round, each cut to its fields. -/
def relayParts (l : Link G) (w : Words G) (j : Party G) : ByteBlame.Parts G := (partsK l j ((w j).getD [])).getD []
def RelayMissing (l : Link G) (w : Words G) : Prop :=
  ∃ j ∈ l.task.partyList ++ l.task.receiverList, w j = none ∧ (∃ f ∈ l.fields, j ∈ f.senders l.task) ∨ partsK l j ((w j).getD []) = none
def RelayMisfit (l : Link G) (w : Words G) : Prop :=
  l.fields.any (· matches .batched ..) ∧ fit G.point l.task.parties l.task.f (fun j => (relayParts l w j).toCoordinator) = none
theorem relay_missing (h : RelayMissing l w) : relayRound X l w = .missing := by
  unfold relayRound; dsimp only; split_ifs with a <;> first | rfl | exact absurd h a
theorem relay_misfit (h : ¬ RelayMissing l w) (h' : RelayMisfit l w) : relayRound X l w = .misfit := by
  unfold relayRound; dsimp only; split_ifs with a b <;> first | rfl | exact absurd a h | exact absurd h' b
theorem relay_reply (h : ¬ RelayMissing l w) (h' : ¬ RelayMisfit l w) :
    ∃ l' c lst, relayRound X l w = .reply (formedK l (relayParts l w)) l' c lst := by
  unfold relayRound; dsimp only; split_ifs with a b <;> first | exact ⟨_, _, _, rfl⟩ | exact absurd a h | exact absurd b h'
end
theorem relay_reply_t {l : Link G} {w : Words G} {v l' c lst} (h : relayRound X l w = .reply v l' c lst) : l'.task = l.task := by
  unfold relayRound at h; dsimp only at h; split_ifs at h <;> injection h with _ h2 <;> rw [← h2]
theorem apart_of {l : Link G} (ok : RoundOk l) (hz : l.attempts = 0) : l.task.receivers = ∅ ∨ l.n ≠ 3 := by
  refine or_iff_not_imp_right.2 fun c => ?_
  have e : l.fields = l.task.rounds.getD 3 [] := by rw [← not_not.1 c]; exact if_pos hz
  rcases et : l.task with ρ | ⟨S, key, K, k, w⟩ | ⟨S, key, ρ⟩
  · rfl
  · rfl
  · rw [← et]; exact ok.sums _ _ (by rw [e, et]; exact List.mem_singleton_self _)
/-- The reply that the relay forms cuts at each party, as the model's party reads it. -/
theorem relay_cut {l : Link G} (ok : RoundOk l) (ht : l.task.attempts = 0) (hz : l.attempts = 0) {w : Words G} {v l' c lst}
    (h : relayRound X l w = .reply v l' c lst) (j : Party G) : (({ l with party := j } : Link G).cut v.common (v.own j)).isSome ∧
      v.common.length < 2 ^ 32 := by
  have c1 : ¬ RelayMissing l w := fun c => by rw [relay_missing X c] at h; cases h
  have c2 : ¬ RelayMisfit l w := fun c => by rw [relay_misfit X c1 c] at h; cases h
  obtain ⟨l₁, c₁, lst₁, e⟩ := relay_reply X c1 c2
  rw [e] at h
  injection h with hv
  subst hv
  have parted : ∀ j ∈ partyList l.task, Parted l j (relayParts l w j) := fun j hj => by
    have : partsK l j ((w j).getD []) ≠ none := fun c => c1 ⟨j, hj, .inr c⟩
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 this
    rw [relayParts, hp]; exact (partsH_iff.1 (partsK_eq ok ▸ hp)).1
  have kf := (keying_fields ok.sound ht hz).1
  have wf : WordFits l [] := fun f hf' hr => absurd hr (kf f hf').1
  have := formed_cuts ok (short_session ok.sound hz (apart_of ok hz)) parted wf 0 j
  rw [formedAll_keying ht ok.sound hz, ← formedK_eq ok] at this
  exact ⟨this.1, this.2.1⟩
theorem pack_cat (A B : Form) (u v : Vals) : MoulinHelped.pack A u ++ MoulinHelped.pack B v = MoulinHelped.pack (A ++ B) (cat A.span u v) := by
  rw [pack_join, skip_cat, ← Byte.pack_cut A (cat _ u v), cut_cat, Byte.pack_cut]
/-- The reply of round 4 of resharing: both sums in a row, and no private part. -/
theorem formed_two {l : Link G} {cs} (h : TwoSums l cs) (m : Party G → ByteBlame.Parts G) :
    (formedK l m).common = handCommon l m (partyList l.task) (heldSum ++ testSum) ∧ ∀ j, (formedK l m).own j = [] := by
  simp only [formedK, if_pos h.later, handView, h.one, if_pos h.new, true_and]
  intro j
  simp [ByteBlame.formReply, h.one, Field.sources, Field.targets]
theorem relay_cut_two {l : Link G} {cs} (h2 : TwoSums l cs) {w : Words G} {v l' c lst} (h : relayRound X l w = .reply v l' c lst)
    (j : Party G) : (({ l with party := j } : Link G).cut v.common (v.own j)).isSome ∧ v.common.length < 2 ^ 32 := by
  have c1 : ¬ RelayMissing l w := fun c => by rw [relay_missing X c] at h; cases h
  have c2 : ¬ RelayMisfit l w := fun c => by rw [relay_misfit X c1 c] at h; cases h
  obtain ⟨l₁, c₁, lst₁, e⟩ := relay_reply X c1 c2
  rw [e] at h
  injection h with hv
  subst hv
  obtain ⟨a, b⟩ := formed_two h2 (relayParts l w)
  rw [a, b, handCommon]
  erw [pack_cat heldSum testSum]
  refine ⟨(cut_one (l := { l with party := j }) h2.one).2 ⟨?_, rfl⟩, by rw [Byte.pack_length]; decide⟩
  exact (cut_isSome_iff _ _).2 ⟨[MoulinHelped.pack _ _], List.append_nil _, .cons ⟨_, [], (List.append_nil _).symm, rfl⟩ .nil⟩
end Refine.Helped.Coordinator
