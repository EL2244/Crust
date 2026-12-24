import Refine.MoulinHelped.Proof.Coordinator.Early
import Refine.MoulinHelped.Proof.Coordinator.Identify
import Refine.MoulinHelped.Proof.Coordinator.Keying
import Refine.MoulinHelped.Proof.Coordinator.Late
import Refine.MoulinHelped.Proof.Coordinator.Phases
import Refine.MoulinHelped.Proof.Prepare.Followed
import Refine.MoulinHelped.Proof.Refuses
open Common Refine.Helped.Packed MoulinHelped
/-! # The claims on the coordinator -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {t : MoulinHelped.Task G} {i : Party G} {parts : List Bytes}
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
theorem identify_returns {AtR} (F₀ : Follows X .follower key t parts AtF) (hi : i ∈ t.holders) (F : Follows X .replay key t parts AtR) (S : Starts' X key t parts AtF AtR)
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
/-- The result of a round at the coordinator that keeps the task c, which its batch takes along. -/
def along (c : committee.Task) (r : Turned Preparer sign.Batch) : Turned moulin_helped.coordinator.Batching moulin_helped.coordinator.Prepared :=
  ((match r.1 with | .Ok (.Reply y) => .Ok (.Reply y) | .Ok (.Done b y) => .Ok (.Done ⟨b, c⟩ y) | .Err a => .Err a), ⟨r.2, c⟩)
theorem batching_round (s : moulin_helped.coordinator.Batching) {Q} (h : coordinator.Preparing.round (X := X.ext) (either X) s.rounds ms ⦃ r => Q (along s.task r) ⦄) :
    moulin_helped.coordinator.Batching.round (X := X.ext) s ms ⦃ Q ⦄ := by
  unfold moulin_helped.coordinator.Batching.round
  refine spec_bind h ?_
  have back (T : Type) (a : coordinator.Failure) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      (core.convert.FromSame coordinator.Failure) (.Err a) = ok (.Err a) := by
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rintro ⟨(_ | _) | _, p⟩ u <;> simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, task_clone, back, bind_tc_ok] <;>
    exact (spec_ok _).2 u
theorem batch_along {At : Preparer → Stand G → Prop} {C : sign.Batch → Link G → ReadyBatch → (ℕ → Vec 5 Fq) → Prop} {T : committee.Task → Prop} {S x r c}
    (h : BatchRound X at' key z At C S w r x) (hT : T c) :
    BatchRound X at' key z (fun s x => At s.rounds x ∧ T s.task) (fun b l p pub => C b.batch l p pub ∧ T b.task) S w (along c r) x := by
  obtain ⟨r, s⟩ := r
  have late {t v p l due pub} (h : GoesLate X At C t v p l due pub (r, s)) :
      GoesLate X (fun s x => At s.rounds x ∧ T s.task) (fun b l p pub => C b.batch l p pub ∧ T b.task) t v p l due pub (along c (r, s)) := by
    unfold GoesLate at h ⊢
    split at h
    · obtain ⟨out, rfl, a, u⟩ := h; exact ⟨out, rfl, a, u, hT⟩
    · obtain ⟨b, out, rfl, a, u, v⟩ := h; exact ⟨⟨b, c⟩, out, rfl, a, ⟨u, hT⟩, v, hT⟩
    · exact h
  have found {t y} (h : Finds at' At .ended t y (r, s)) : Finds at' (fun s x => At s.rounds x ∧ T s.task) .ended t y (along c (r, s)) := by
    obtain ⟨f, rfl, a, u⟩ := h; exact ⟨f, rfl, a, u, hT⟩
  have stop {a x} (h : r = .Err a ∧ At s x) : (along c (r, s)).1 = .Err a ∧ At (along c (r, s)).2.rounds x ∧ T (along c (r, s)).2.task := by
    obtain ⟨rfl, u⟩ := h; exact ⟨rfl, u, hT⟩
  cases x with
  | discloses => exact stop h
  | ended => exact stop h
  | late =>
    simp only [BatchRound] at h ⊢
    split_ifs at h ⊢
    · exact found h
    split at h
    exacts [found h, late h, h]
  | early =>
    simp only [BatchRound] at h ⊢
    split at h <;> rename_i u
    · rw [if_pos u]; exact found h
    rw [if_neg u]
    split at h
    · exact found h
    · exact stop h
    split at h <;> rename_i u
    · rw [if_pos u]; exact stop h
    rw [if_neg u]
    split at h
    · obtain ⟨out, rfl, a, u⟩ := h; exact ⟨out, rfl, a, u, hT⟩
    · exact late h
    · exact stop h
/-- The signers of a sound batch, by their points. -/
theorem signers_points {S key K} (L : Laid G) (ok : (Task.batch S key K : MoulinHelped.Task G).Ok) :
    K.signers.sort (· ≤ ·) = ((Task.batch S key K : MoulinHelped.Task G).signers.sort (· ≤ ·)).map G.point := by
  have mono := (L.ok.2 key.committee).1.mono (coe_subset.2 ((Task.keepers_old (.batch S key K : MoulinHelped.Task G)).trans ok.1))
  refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun x => ?_
  · exact List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ((sortedLT_sort _).pairwise.imp_of_mem fun a b c =>
      mono ((mem_sort _).1 a) ((mem_sort _).1 b) c))
  · simp only [mem_sort, List.mem_map, Task.signers, mem_filter]
    exact ⟨fun m => let ⟨j, a, b⟩ := mem_image.1 (ok.2.2.1.2.2 m); ⟨j, ⟨a, b ▸ m⟩, b⟩, fun ⟨_, a, b⟩ => b ▸ a.2⟩
variable (X)
theorem preparing_claim (hw : System.Platform.numBits = 64) (L : Laid G) : PreparingClaim X G := by
  intro on view key y at' set signers attempts slots width strings hs R hk z Asks batch
  have B := Own.batch_spec X hw L hs set signers attempts slots width hk
  have RB := Own.read_batch_spec X hw L hs
  refine ⟨fun t i ⟨K, e, ok, h1, h2⟩ hi => ?_, fun no => spec_mono B fun o ho => ?_, fun task l16 short no => ?_⟩
  · have so : Sound t := ⟨L.ok, ok, hw⟩
    obtain ⟨AtF, AtR, F1, F2, St⟩ := follows X key so e (taskParts X y [] view t)
    have home : t.committee = key.committee := by rw [e]; rfl
    have S : Setting X key z t i (taskParts X y [] view t) AtF at' := ⟨⟨K, e⟩, so, hi, F1, R, fun n hn => by
      have l2 : strings.val.length = 2 := by simp
      simp only [z]
      rw [List.getElem?_eq_getElem (by omega)]; simp⟩
    have six {c : committee.Task} (hc : TaskIs c t (taskParts X y [] view t)) : bytes (c.parts.val.getD 6 default).val = counted (nats signers.val) := by
      have := congrArg (·.getD 6 []) hc.bytes
      have l7 : 6 < c.parts.val.length := by
        rw [show c.parts.val.length = _ from (List.length_map _).symm.trans (congrArg List.length hc.bytes), e]
        simp only [taskParts]; split <;> simp
      rw [List.getD_eq_getElem _ _ l7, h2.1]
      simp only [owned, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l7, Option.map_some, Option.getD_some] at this
      rw [this, e]
      simp only [taskParts]; split <;> rfl
    refine ⟨fun s x => CoordinatorAt X key z t i _ AtF s.rounds x ∧ Tasked t.partyList t s.task,
      fun b l p pub => ReadyAt X key t b.batch l p pub ∧ Tasked t.partyList t b.task, HelpReady X t.partyList key.committee,
      fun b l p pub ms w ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, u, v⟩ hw => collecting R _ b l p pub ms w ⟨⟨a1, a2, a3, a4, a5, a6⟩, u, a7 ▸ v⟩ hw,
      phases R _, spec_mono B fun o ho => ?_, fun c₀ same => ?_,
      fun s x ms w h hw => batching_round s (spec_mono (batch_round S h.1 hw) fun _ u => batch_along u h.2),
      fun s l h ms w ⟨⟨_, d, f⟩, _⟩ hw => spec_mono (identify_spec S.holds F2 St d hw) fun _ g => (g f).imp_left fun u => u _ (home ▸ R),
      fun s x ms h => identify_returns F1 S.holds F2 St h.1 ms⟩
    · obtain ⟨c, rfl, hc⟩ := ho.1 t.parties K ⟨e ▸ ok, e ▸ h1, h2⟩
      rw [← e] at hc
      exact ⟨c, rfl, hc.bytes, six hc, hc.group.old⟩
    obtain ⟨_, -, made, -⟩ := spec_imp_exists B
    obtain ⟨c₁, -, hc₁⟩ := made t.parties K ⟨e ▸ ok, e ▸ h1, h2⟩
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (task_write hc₁)
    have eq : c₀.parts = c₁.parts := alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun a b u => alloc.vec.Vec.ext _ _ (bytes_injective u)) (same.trans (e ▸ hc₁.bytes.symm)))
    replace ev : committee.Task.write c₀ = Result.ok v := by rw [← ev]; unfold committee.Task.write; rw [eq]
    obtain ⟨o, eo, yes, -⟩ := spec_imp_exists (RB v.deref)
    obtain ⟨c, rfl, hc⟩ := yes t.parties K ⟨e ▸ ok, by rwa [Rust.deref_val]⟩
    rw [← e] at hc
    have bt : BatchTaskIs c t (taskParts X y [] view t) :=
      ⟨⟨_, _, _, e⟩, hc.group, hc.attempts, hc.extra.trans (by rw [e]; rfl), hc.audits, hc.row, hc.count.2, hc.bytes, hc.unsealed⟩
    have named : Tasked t.partyList t c := ⟨hc.group.old, by rw [six hc, h2.1, signers_points L (e ▸ ok), ← e]⟩
    unfold moulin_helped.coordinator.Batching.start
    rw [ev, bind_tc_ok]
    dsimp only
    rw [eo, bind_tc_ok]
    refine try_some ?_
    dsimp only
    rw [task_clone, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => bytes r.2.val = encode (taskParts X y [] view t) ∧ ∃ k, t.plan.party t i = .send {} k ∧
      CoordinatorAt X key z t i _ AtF r.1 (.early k (Here.begin i t (taskParts X y [] view t)).l [] {})) ?_
      fun ⟨_, _⟩ ⟨a, k, b, d⟩ => (spec_ok _).2 ⟨_, rfl, a, k, b, d, named⟩
    unfold coordinator.Preparing.start_on
    refine spec_bind (St.follow c on.key i bt hs.2.2 S.holds) fun f ⟨H, a1, a2⟩ => ?_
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
    exact (spec_ok _).2 ⟨eb, _, member_eq t i, rfl, rfl, .start, H, ⟨al, p0⟩,
      .inl ⟨a1, ⟨bt, hs.2.2, fun _ => rfl, rfl, rfl, rfl, rfl⟩, ⟨nofun, hd⟩, .nil⟩⟩
  · cases o with
    | none => rfl
    | some c => obtain ⟨S, K, ok, e⟩ := ho.2 rfl; exact (no _ ⟨K, rfl, ok, e⟩).elim
  · have room : Code.roomOf (owned task.parts.val) < 2 ^ 32 := by
      refine (List.sum_le_card_nsmul _ (2 ^ 20 + 9) fun x hx => ?_).trans_lt (by simp [owned]; omega)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      have := short z hz; omega
    unfold moulin_helped.coordinator.Batching.start committee.Task.write
    simp only [LawfulMonad.bind_assoc]
    refine spec_bind (encode_owned_spec _ (by rwa [Rust.deref_val])) fun s es => ?_
    simp only [Moulin.secret_deref, bind_tc_ok, to_vec_eq]
    refine spec_bind (RB _) fun o ho => ?_
    cases o with
    | none => exact try_none rfl ((spec_ok _).2 rfl)
    | some c =>
      obtain ⟨S, K, ok, e⟩ := ho.2 rfl
      refine (no S K ⟨ok, ?_⟩).elim
      rw [Rust.deref_val, vec_mk_val, Rust.deref_val, es, Rust.deref_val] at e; exact e
/-- The coordinator's code meets the game's coordinator. -/
theorem coordinator_claim : CoordinatorClaim := fun hw _ X L =>
  ⟨unfolds X, preparing_claim X hw L, keying_claim X hw L, Own.keying_refuses X, Own.task_refuses X, fun out j h a b => to_spec out j h a b (max_64 hw)⟩
end Refine.Helped.Coordinator
