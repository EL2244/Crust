import Refine.MoulinMajorityFull.Proof.BatchBare
import Refine.MoulinMajorityFull.Proof.BatchCourse
import Refine.MoulinMajorityFull.Proof.CoordinatorOnlineCourse
import Refine.MoulinMajorityFull.Proof.PackedRunCoordinatorCourse
open Common Refine.MoulinMajorityFull.Coordinator.Out Refine.MoulinMajorityFull.Online _root_.Rust MoulinMajority
open MoulinMajority moulin_majority_full.coordinator moulin_majority_full.coordinator.channel moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full

variable (X : Rust.Ext)

theorem courses (laws : ring.HeldLaws X) : Courses X (coordinatorRels X.toTables) := by
  intro G c t start errand job tape hc htask hj
  cases errand with
  | Key task roster => cases job <;> exact (hj : False).elim
  | Resharing task => cases job <;> exact (hj : False).elim
  | Batch task roster key fresh =>
    cases job with
    | session D p ts m => exact (hj : False).elim
    | batch D =>
      by_cases k0 : t.slots = 0
      · simpa only [carry] using batch_course' X c t start task roster key fresh D tape hc htask k0 hj
      · simpa only [carry] using packed_course X laws c t start task roster key fresh D tape hc htask k0 hj
  | Signing w =>
    cases job with
    | batch D => exact (hj : False).elim
    | session D p ts m =>
      have h := meets_map (fun r : core.result.Result (alloc.vec.Vec (alloc.vec.Vec U8)) End =>
        (match r with | .Ok v => .Ok (Finished.Signing v) | .Err e => .Err e : core.result.Result Finished End))
        (online_course' (X := X) c t start w D p ts m tape hc htask hj)
        (kind' := Failed) (fun r _ hk => by obtain ⟨e, he⟩ := hk; subst he; exact ⟨e, rfl⟩)
        (R' := fun y d e => ∃ o, y = .Ok o ∧ DoneIs (coordinatorRels X.toTables) o e ∧ (∀ D p, e = .ready D p → D.l.task = t.afterCommit) ∧
          leftOf d = {})
        (fun r d e hR => by
          obtain ⟨s, hs, he, hl⟩ := hR
          subst hs he
          exact ⟨Finished.Signing s, rfl, rfl, fun _ _ h => by simp at h, hl⟩)
      simp only [carry_online]
      rw [Aeneas.Std.bind_assoc_eq] at h
      exact h

theorem toCommit_eq {G : Setup} (t : _root_.MoulinMajority.Task G) (i : Party G) : toCommit t i = .send {} fun _ _ => if t.slots ≠ 0 then PackedRun.piece t i >>= fun _ => .done () else
    Batch.batchShows t i >>= fun y => t.plan.check t i y.2.1 y.2.2.1 := by
  by_cases z : t.slots = 0
  · simp only [toCommit, z, ne_eq, not_true, if_false, Batch.batchShows, PartySteps.st_bind_assoc, st_pure_bind, Batch.audits_two z, Batch.cands_two z]
    rfl
  · simp only [toCommit, z, ne_eq, not_false_eq_true, if_true]
    rfl

theorem pieces_flatten : ∀ (K : ℕ) (d : Bytes), (pieces (.replicate K 64) d).flatten = d.take (64 * K)
  | 0, _ => rfl
  | K + 1, d => by
    rw [List.replicate_succ, pieces, List.flatten_cons, pieces_flatten K, Nat.mul_succ, Nat.add_comm, List.take_add]

def replayHere {G : Setup} (t : _root_.MoulinMajority.Task G) (I : Inquiry G) (i : Party G) : Here G :=
  { l := { bareLink t 0 i with parts := I.log.parts, nonce := I.log.nonce t i },
    runs := fun j => if j ∈ t.partners i then keyOf t i (I.disclosures i) j else [], seeds := seedsOf t i (I.disclosures i), bare := true }

theorem replaying_is (Y : Rust.Ext) {G : Setup} {c : quorum.Quorum} {t : _root_.MoulinMajority.Task G} {A : replay.Log} {I : Inquiry G} {i : Party G}
    {r : Replay} {tape : List Got} (hC : QuorumFits c t) (hL : LogIs c t A I.log)
    (hs : (I.disclosures i).length = disclosureLength t i) (hR : ReplayIs t A I i r tape) :
    link.Link.replaying (taped tape) r.group r.place (alloc.vec.Vec.deref r.keys) r.deals ⦃ x =>
      x.deals = r.deals ∧ x.line = taped tape ∧ LinkIs x (replayHere t I i) .early ∧ ∀ p j, partyOfPlace t p = some j → j ∈ t.partners i →
        blockAt 64 p (bytes x.run_keys.val) = keyOf t i (I.disclosures i) j ⦄ := by
  have := Y
  have hc : QuorumIs r.group.val t := by rw [hR.group, hL.group]; exact hC.is
  have hn := Out.news hC
  have f : LinkFits t := ⟨hC.ok, hC.batch.1, fun k h => by simp [hn] at h,
    Out.small hC⟩
  have hp : r.place.val < (allParties t).length := by
    rw [parties hC]; exact (List.getElem?_eq_some_iff.1 hR.place).1
  have hsm : (alloc.vec.Vec.deref r.keys).val.length % 64 = 0 := by
    have e := congrArg List.length hR.keys
    rw [List.length_drop, hs, disclosureLength] at e
    have e2 : (bytes r.keys.val).length = r.keys.val.length := by simp [bytes]
    have e3 : (alloc.vec.Vec.deref r.keys).val.length = r.keys.val.length := by simp [alloc.vec.Vec.deref]
    rw [e3, ← e2, e, Nat.mul_add, Nat.add_sub_cancel_left, Nat.mul_mod_right]
  refine spec_mono (link.Link.replaying_spec f (taped tape) r.group hc r.place hp (alloc.vec.Vec.deref r.keys) r.deals hsm) ?_
  rintro x ⟨hl, hcr, hpl, -, hmode, hfl, hseeds, -, -, -, hdl, -, hkeys⟩
  refine ⟨hdl, hl, ⟨(by rw [hcr]; exact hc), ?_, fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h, ?_,
    fun _ h => absurd rfl h, fun h => (by cases h), fun _ => hseeds, fun h => (by cases h), ?_, fun h => (by cases h)⟩, fun p j hj m => ?_⟩
  · simp only [partyOfPlace, replayHere, bareLink, hn, List.append_nil, hpl]; exact hR.place
  · exact .inl (by simp [hfl, replayHere, bareLink])
  · simp [hmode, modeOf, replayHere, link.REPLAYS]
  · have ei : (allParties t)[r.place.val] = i := by
      have := hR.place; rw [At, ← parties hC] at this; exact (List.getElem?_eq_some_iff.1 this).2
    have ps := partnersOf_parties hC.batch.1 hp
    rw [ei] at ps
    have lk := List.idxOf_lt_length_of_mem m
    have ln : (partnersOf t r.place.val).length = (t.partners i).length := by simpa using congrArg List.length ps
    have at' : (allParties t)[(partnersOf t r.place.val)[(t.partners i).idxOf j]'(ln ▸ lk)]? = some j := by
      simpa [lk, ln ▸ lk] using congrArg (·[(t.partners i).idxOf j]?) ps
    rw [partyOfPlace_eq] at hj
    obtain ⟨a, ea⟩ := List.getElem?_eq_some_iff.1 at'
    obtain ⟨b, eb⟩ := List.getElem?_eq_some_iff.1 hj
    have kl : (alloc.vec.Vec.deref r.keys).val.length = 64 * (t.partners i).length := by
      have e := congrArg List.length hR.keys
      rw [List.length_drop, hs, disclosureLength, bytes_length] at e
      rw [Plan.deref_val, e]; omega
    rw [← (allParties_nodup hC.batch.1).getElem_inj_iff.1 (ea.trans eb.symm), hkeys _ (ln ▸ lk) (by omega), Plan.deref_val, hR.keys,
      blockAt, keyOf, List.drop_drop, Nat.mul_add]

theorem replayed_on_meets (laws : ring.HeldLaws X) (K : Kem) {G : Setup} {c : quorum.Quorum} {t : _root_.MoulinMajority.Task G} {A : replay.Log} {I : Inquiry G}
    {i : Party G} {r : Replay} {tape : List Got} (hC : QuorumFits c t) (hL : LogIs c t A I.log)
    (hs : (I.disclosures i).length = disclosureLength t i) (hn : (I.log.nonce t i).length = 64) (hR : ReplayIs t A I i r tape)
    {x : link.Link} (hx : LinkIs x (replayHere t I i) .early) (hl : x.line = taped tape) (hd : x.deals = r.deals)
    (hk : ∀ p j, partyOfPlace t p = some j → j ∈ t.partners i → blockAt 64 p (bytes x.run_keys.val) = keyOf t i (I.disclosures i) j) :
    Meets X.toTables (fun l : link.Link => (l.line : Line)) (fun y _ => ∃ e, y = .Err e)
      (batch.replayed_on x r.task r.class r.nonce r.seeds) ((early K (toCommit t i)).run (replayHere t I i)) x.line
      fun y _ _ => y = .Ok () := by
  obtain ⟨hok, hb⟩ := hC.batch
  obtain ⟨S, key, n, rfl⟩ : ∃ S key n, t = Task.batch S key n := by
    cases t with
    | batch S key n => exact ⟨S, key, n, rfl⟩
    | _ => simp at hb
  rw [toCommit_eq]
  unfold batch.replayed_on
  refine meets_spec_bind (named_class (G.params (Task.batch S key n : _root_.MoulinMajority.Task G).committee) r.class (by rw [hR.cls, hL.cls]) hL.c32)
    fun o ⟨c, ho, hc⟩ => ?_
  subst ho
  simp only [core.option.Option.ok_or, Aeneas.Std.bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch]
  have big := Out.wide hC.wide
  have sl : ∀ (K : ℕ) (d : Bytes), 64 * K ≤ d.length → (pieces (.replicate K 64) d).length = K ∧ ∀ y ∈ pieces (.replicate K 64) d, y.length = 64 := by
    intro K
    induction K with
    | zero => exact fun _ _ => ⟨rfl, nofun⟩
    | succ K ih =>
      intro d h
      obtain ⟨a, b⟩ := ih (d.drop 64) (by rw [List.length_drop]; omega)
      rw [List.replicate_succ, pieces]
      exact ⟨congrArg (· + 1) a, List.forall_mem_cons.2 ⟨by rw [List.length_take]; omega, b⟩⟩
  obtain ⟨s1, s2⟩ := sl (many (.batch S key n) i) (I.disclosures i) (by rw [hs, disclosureLength]; omega)
  have hck := Batch.checked_bare (X := X) K laws big (H := replayHere (Task.batch S key n) I i) (task := r.task) (c := c)
    (nonce := r.nonce) (seeds := r.seeds) (S := S) (key := key) (n := n) hx rfl rfl rfl
    ⟨hC.ok, hok, fun k h => by simp [show (replayHere (Task.batch S key n) I i).l.task.receiverList = [] from Out.news hC] at h, Out.small hC⟩
    (fun p j a m => (hk p j a m).trans (if_pos m).symm) (fun j m => by
      have := List.idxOf_lt_length_of_mem (show j ∈ (Task.batch S key n : _root_.MoulinMajority.Task G).partners i from m)
      show (if j ∈ (Task.batch S key n : _root_.MoulinMajority.Task G).partners i then _ else _ : Bytes).length = 64
      rw [if_pos (show j ∈ (Task.batch S key n : _root_.MoulinMajority.Task G).partners i from m), keyOf, List.length_take, List.length_drop, hs, disclosureLength]; omega)
    (by simpa only [replayHere, seedsOf, pieces_flatten] using hR.seeds) s2 s1 (by rw [hR.task, hL.kind]; rfl) (fun d m => by
      have := hR.deals
      split_ifs at this
      · rw [hd, this] at m; cases m
      · obtain ⟨y, u, v⟩ := this; rw [hd] at m; cases Option.mem_unique m u; exact v) (by rw [hR.task, hL.attempts]; rfl)
    (by rw [hR.task, hL.parts]; rfl) (by rw [hR.task, hL.parties, old_length hC.is]; exact Out.few hC) rfl rfl rfl rfl hR.nonce
    (by rw [← bytes_length, hR.nonce, hn]) (fun y p m u => by
      rw [hl] at u
      obtain ⟨g, mg, e⟩ := List.mem_map.1 u
      cases e
      have := hR.brief y p m (hR.tape ▸ mg); omega) hc
  refine meets_then hck (fun t L a hR' => ?_) (fun t L h hk' => ?_)
  · obtain ⟨outs, rfl⟩ := hR'; exact ⟨_, by simp, rfl⟩
  · obtain ⟨e, rfl⟩ := endKind_err hk'
    exact ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual], ⟨e, rfl⟩⟩

theorem replays (laws : ring.HeldLaws X) (K : Kem) : Replays X K := by
  intro G c t A I i r tape hC hL hs hn hR
  refine meets_spec_bind (replaying_is X hC hL hs hR) fun x ⟨hd, hl, hx, hk⟩ => ?_
  rw [← hl]
  exact meets_fmap _ (replayed_on_meets X laws K hC hL hs hn hR hx hl hd hk) fun _ _ _ h => h

end Refine.MoulinMajorityFull.Coordinator
