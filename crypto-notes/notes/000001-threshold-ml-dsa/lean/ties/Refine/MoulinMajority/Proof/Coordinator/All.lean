import Refine.MoulinMajority.Proof.Coordinator.Early
import Refine.MoulinMajority.Proof.Coordinator.Identify
import Refine.MoulinMajority.Proof.Coordinator.Keying
import Refine.MoulinMajority.Proof.Coordinator.Late
import Refine.MoulinMajority.Proof.Prepare.Followed
open Common Refine.Moulin.Packed MoulinMajority
/-! # The claims on the coordinator -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes}
  {AtF : Batcher → Here G → Course G → Prop} {at' : ℕ → Party G} {s : Preparer} {ms : Messages} {w : Words G}

/-- One round from each stand. -/
theorem batch_round (S : Setting X key z t i parts AtF at') {x} (h : CoordinatorAt X key z t i parts AtF s x) (hw : ∀ t ∈ x.task, Hears t ms w) :
    coordinator.Preparing.round (X := X.ext) (either X) s ms ⦃ r =>
      BatchRound X at' key z (CoordinatorAt X key z t i parts AtF) (ReadyAt X key t) t.partyList w r x ⦄ := by
  have go {Q} (e : s.ended = false) (u : coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ r => Q (noted r) ⦄) :
      coordinator.Preparing.round (X := X.ext) (either X) s ms ⦃ Q ⦄ := by
    unfold coordinator.Preparing.round
    rw [if_neg (by simp [e])]
    refine spec_bind u ?_
    rintro ⟨r, s'⟩ g
    rcases r with (_ | _) | _ <;> simp only [uncurry_apply_pair, bind_tc_ok] <;> exact (spec_ok _).2 g
  have stop (e : s.ended = true) : coordinator.Preparing.round (X := X.ext) (either X) s ms ⦃ r => r = (.Err (.Abort .OutOfTurn), s) ⦄ := by
    unfold coordinator.Preparing.round
    rw [if_pos e]; exact (spec_ok _).2 rfl
  cases x with
  | early k l p r =>
    obtain ⟨e, h0, c, H, hb, h⟩ := h
    have hw := c.ends.link.task ▸ hw _ rfl
    obtain ⟨a, b, d, f⟩ | ⟨κ, a, b, d⟩ := h
    exacts [go e (turn_early S h0 c hb a b d f hw), go e (turn_locked S h0 c hb a b d hw)]
  | late => exact go h.1 (turn_late S h (hw _ rfl))
  | discloses => exact spec_mono (stop h.1) fun _ e => e ▸ ⟨rfl, h⟩
  | ended => exact spec_mono (stop h.1) fun _ e => e ▸ ⟨rfl, h⟩
/-- identify returns in each state, on all messages. -/
theorem identify_returns {AtR} (F₀ : Follows X .follower key t parts AtF) (hi : t.partyList.head? = some i) (F : Follows X .replay key t parts AtR) (S : Starts' X key t parts AtF AtR)
    {x} (h : CoordinatorAt X key z t i parts AtF s x) (ms) : identify.Preparing.identify (X := X.ext) (either X) s ms ⦃ _ => True ⦄ := by
  have dis {l p} (d : Discloses X key z t i parts s l p) : identify.Preparing.identify (X := X.ext) (either X) s ms ⦃ _ => True ⦄ :=
    spec_mono (identify_spec hi F S d (w := fun j => (ms.val[(t.partyList ++ t.receiverList).idxOf j]?).join.map (bytes ·.val)) fun _ _ => rfl) fun _ _ => trivial
  have past {p} (d : Past17 X key t parts s p) : identify.Preparing.identify (X := X.ext) (either X) s ms ⦃ _ => True ⦄ :=
    identify_idle d.task (by have := d.digests; rw [d.replies]; simp; omega) (by simp [d.replies]) ms
  cases x with
  | early k l p r =>
    obtain ⟨-, -, c, H, hb, ⟨a, b, -, f⟩ | ⟨κ, -, -, d⟩⟩ := h
    · have l1 : s.digests.val.length = p.length := by simpa using congrArg List.length b.digests
      have l2 : s.replies.val.length = p.length := f.length_eq
      have := (F₀.early _ _ _ a).2.2.2.2.2.2.1
      rw [hb.link.n, c.ends.link.count] at this
      exact identify_idle b.task (by omega) (by split at this <;> omega) ms
    · exact past d
  | late => obtain ⟨-, H, κ, p, d, -⟩ := h; exact past d
  | discloses => exact dis h.2.1
  | ended => obtain ⟨-, ⟨_, _, d⟩ | ⟨a, b, c⟩⟩ := h; exacts [dis d, identify_idle a b c ms]
variable (X)
theorem preparing_claim (hw : System.Platform.numBits = 64) (L : Laid G) : PreparingClaim X G := by
  intro on view key y at' set size strings hs R hk z Asks
  have l3 : size.val.length = 3 := by simp
  obtain ⟨a, k, w, es⟩ : ∃ a k w, size.val = [a, k, w] := List.length_eq_three.1 l3
  have hk : k.val < 2 ^ 31 := by simpa [nats, es] using hk
  have start {Q} (u : ∀ o : Option committee.Task, (let K : Size := ⟨a.val, k.val, if k.val = 0 then 0 else w.val⟩
      (∀ S, (Task.batch S key K : MoulinMajority.Task G).Ok → nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point →
        ∃ c ∈ o, TaskIs c (.batch S key K : MoulinMajority.Task G) (taskParts X y [] view (.batch S key K : MoulinMajority.Task G))) ∧
      (o.isSome → ∃ S, (Task.batch S key K : MoulinMajority.Task G).Ok ∧ nats set.val = (Task.batch S key K : MoulinMajority.Task G).partyList.map G.point)) →
      match o with
      | some c => coordinator.Preparing.start_on (X := X.ext) (either X) on c strings ⦃ p => Q (some p) ⦄
      | none => Q none) : coordinator.PreparingEither.start (X := X.ext) on set size strings ⦃ Q ⦄ := by
    unfold coordinator.PreparingEither.start
    step as ⟨a', ea⟩
    step as ⟨k', ek⟩
    step as ⟨w', ew⟩
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ k' = k ∧ w' = w := by simp [ea, ek, ew, es]
    refine spec_bind (batch_spec X hw L hs set a' k' w' hk) fun o ho => ?_
    have := u o ho
    cases o
    · exact try_none rfl ((spec_ok _).2 this)
    · exact try_some (spec_bind this fun p g => (spec_ok _).2 g)
  refine ⟨fun t i ⟨K, e, ok, hset, hK⟩ hi => ?_, fun no => start fun o ho => ?_⟩
  · have eK : K = ⟨a.val, k.val, if k.val = 0 then 0 else w.val⟩ := by
      have z0 : K.slots = 0 → K.signerCount = 0 := by
        obtain ⟨S, key', K', e'⟩ | ⟨S, key', K', k', w', e'⟩ := kinds (t := t) ⟨ok, by rw [e]⟩ <;> rw [e] at e' <;> cases e' <;> simp
      clear e ok hset
      obtain ⟨n, k', w'⟩ := K
      rw [es] at hK
      rcases hK with h | ⟨h0, h⟩ <;> simp only [nats, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
      · obtain ⟨rfl, rfl, rfl⟩ := h
        split
        · exact congrArg _ (z0 ‹_›)
        · rfl
      · obtain ⟨rfl, h⟩ := h
        rw [if_pos h, h, show k' = 0 from h0, show w' = 0 from z0 h0]
    have so : Sound t := by
      obtain ⟨o, -, ho⟩ := spec_imp_exists (batch_spec X hw L hs set a k w hk)
      obtain ⟨c, -, hc⟩ := ho.1 t.parties (eK ▸ e ▸ ok) (eK ▸ e ▸ hset)
      exact e ▸ eK ▸ hc.group.sound
    obtain ⟨AtF, AtR, F1, F2, St⟩ := follows X key so e (taskParts X y [] view t)
    have home : t.committee = key.committee := by rw [e]; rfl
    have S : Setting X key z t i (taskParts X y [] view t) AtF at' := ⟨⟨K, e⟩, so, hi, F1, R, fun n hn => by
      have l2 : strings.val.length = 2 := by simp
      simp only [z]
      rw [List.getElem?_eq_getElem (by omega)]; simp⟩
    refine ⟨CoordinatorAt X key z t i _ AtF, ReadyAt X key t, phases X R t.partyList, start fun o ho => ?_, fun s x ms w h hw => batch_round S h hw,
      fun s l h ms w ⟨_, d, f⟩ hw => spec_mono (identify_spec hi F2 St d hw) fun _ g => (g f).imp_left fun u => u _ (home ▸ R),
      fun s x ms h => identify_returns F1 hi F2 St h ms⟩
    obtain ⟨c, rfl, hc⟩ := ho.1 t.parties (eK ▸ e ▸ ok) (eK ▸ e ▸ hset)
    rw [← eK, ← e] at hc
    have bt : BatchTaskIs c t (taskParts X y [] view t) :=
      ⟨⟨_, _, _, e⟩, hc.group, hc.attempts, hc.extra, hc.audits, hc.row, hc.count.2, hc.bytes, hc.unsealed⟩
    unfold coordinator.Preparing.start_on
    refine spec_bind (St.follow c on.key i bt hs.2.2 (least_keeps so hi)) fun f ⟨H, a1, a2⟩ => ?_
    refine spec_bind (task_write hc) fun b eb => ?_
    refine spec_bind (Pₘ := fun d => if t.slots = 0 then d.layout = none ∧ d.nonces.val = [] else CoordinatorIs d t (typed t [])) ?_ fun d hd => ?_
    · split
      · have : c.group.k = 0#usize := UScalar.eq_of_val_eq (by rw [hc.group.k, ‹t.slots = 0›]; rfl)
        simp only [packed.desk.Desk.new, this, if_true, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl⟩
      · exact spec_mono (coordinator_new bt ‹_›) fun d u => u _ rfl
    rw [shared_clone, bind_tc_ok]
    have al : Alike (Here.begin i t (taskParts X y [] view t)).l H.l := Alike.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a2 rfl
    have p0 : H.past = [] := List.length_eq_zero_iff.1 ((F1.early _ _ _ a1).1.early.2.2.2.trans al.n)
    exact (spec_ok _).2 ⟨_, _, _, rfl, eb, member_eq t i, rfl, rfl, .start, H, ⟨al, p0⟩,
      .inl ⟨a1, ⟨bt, hs.2.2, fun _ => rfl, rfl, rfl, rfl, rfl⟩, ⟨nofun, hd⟩, .nil⟩⟩
  · cases o with
    | none => rfl
    | some c =>
      obtain ⟨S, ok, e⟩ := ho.2 rfl
      refine (no _ ⟨_, rfl, ok, e, ?_⟩).elim
      by_cases k0 : k.val = 0 <;> simp [nats, es, k0]
/-- The coordinator's code meets the game's coordinator. -/
theorem coordinator_claim : CoordinatorClaim := fun hw _ X L =>
  ⟨unfolds X, preparing_claim X hw L, keying_claim X hw L, fun out j h a b => to_spec out j h a b (max_64 hw)⟩
end Refine.Moulin.Coordinator
