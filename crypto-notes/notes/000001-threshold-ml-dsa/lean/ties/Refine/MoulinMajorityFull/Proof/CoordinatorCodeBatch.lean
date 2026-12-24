import Refine.MoulinMajorityFull.Proof.CoordinatorCodeBatchOf
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeCalls
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyBatch
import Refine.MoulinMajorityFull.Proof.ValuesKey
open Common Refine.MoulinMajorityFull.Coordinator.Lifted Refine.MoulinMajorityFull.Online
open Rust moulin_majority_full.signer.session
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : MoulinMajority.Setup} {t : MoulinMajority.Task G} {i j : MoulinMajority.Party G}

theorem partiesOf_spec {l : List ℕ} (h : ∀ x ∈ l, x < 256) (few : l.length ≤ 128) : partiesOf l ⦃ v => nats v.val = l ⦄ := by
  rw [partiesOf, if_pos h]
  refine spec_mono (vec_spec _ (by simp; scalar_tac)) fun v ev => ?_
  rw [← map_val_ofNat h, ← ev]; simp [bytes, nats]
theorem enough_spec {r : signer.values.Committee} (fits : CommitteeFits (bytes r.val)) (s : Slice U8) (many : committeeThreshold (bytes r.val) ≤ s.val.length)
    (on : ∀ x ∈ s.val, 1 ≤ x.val ∧ x.val ≤ committeeSize (bytes r.val)) (up : (nats s.val).Pairwise (· < ·)) : enough r s ⦃ b => b = true ⦄ := by
  have := fits.three
  unfold enough quorum.least_set
  refine spec_bind (committee_t_spec fits) fun x ex => ?_
  rw [if_neg (by scalar_tac)]
  refine spec_bind (committee_holds_spec fits s) fun b eb => ?_
  rw [if_pos (eb.2 on)]
  unfold enough_loop
  refine Plan.scan_loop _ (fun _ => True) _ _ _ (by scalar_tac) trivial ?_ ?_
  · intro k it it' k1 hk nx _
    have hk : k.val < s.val.length := by simpa using hk
    have k1 : 1 ≤ k.val := k1
    simp only [enough_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    have := List.pairwise_iff_getElem.1 up a.val k.val (by simp; omega) (by simpa using hk) (by omega)
    rw [if_neg (by simp [nats] at this; scalar_tac)]; simp
  · intro it nx _
    simp only [enough_loop.body, nx, bind_tc_ok, uncurry_apply_pair, spec_ok]
variable [X : MoulinMajority.Rust.Ext]
theorem batch_ref (law : Courses X (coordinatorRels X.toTables)) {k : MoulinMajority.Kit G} (hw : System.Platform.numBits = 64) (hv : ∀ pk, X.valid pk = true ↔ k.K.key pk)
    (a : MoulinMajority.ByteBlame.CorruptReply G) (files : Bytes × Bytes) (S : List (MoulinMajority.Party G)) (K : MoulinMajority.Size) (i) {nu dr : Bytes} (ok' : Sited k (.batch S.toFinset a.key K) i)
    (hS : (MoulinMajority.Task.batch S.toFinset a.key K : MoulinMajority.Task G).partyList = S) (fl : Filed k.K.key a files (X.hashed "cohort" [files.1]))
    (deal : ¬ (4 < K.attempts ∧ 2 ^ 24 < dealBytes (MoulinMajority.Task.batch S.toFinset a.key K : MoulinMajority.Task G) i)) (hnu : nu.length = 64) (hdr : dr.length = 64) :
    Ref X.toTables (openBatch files.1 files.2 (S.map G.point) K (nu, dr)) (opens (G := G) a.key files.1 files.2 (S.map G.point) K (nu, dr))
      (Option.Rel fun a' b => SessionIs (coordinatorRels X.toTables) (.batch S.toFinset a.key K) a'.1 b.1 ∧ a'.2 = b.2) := by
  obtain ⟨laid, ne, keys, hash, hname, origin, ho, rep⟩ := fl
  have big := Out.wide hw
  obtain ⟨fits, eT, eN, eC⟩ := laid.fits ok'.ok.1 ne
  obtain ⟨K, k₀, w₀⟩ := K
  set t : MoulinMajority.Task G := .batch S.toFinset a.key ⟨K, k₀, w₀⟩ with ht
  obtain ⟨sub, sne, many, k4, k32, kd, shape⟩ := ok'.batch.1
  replace k4 : 4 ≤ K := k4
  replace k32 : K ≤ 32 := k32
  replace kd : 4 ∣ K := kd
  replace deal : ¬ (4 < K ∧ 2 ^ 24 < dealBytes t i) := deal
  have len : S.length ≤ 128 := hS ▸ ok'.few
  have nd : S.Nodup := hS ▸ olds_nodup t
  have pts : ∀ j ∈ S, 1 ≤ G.point j ∧ G.point j ≤ committeeSize files.1 ∧ G.point j ≤ 128 := fun j m => by
    have hj : G.committee j = a.key.committee := (Finset.mem_filter.1 (sub (List.mem_toFinset.2 m))).2
    exact ⟨(ok'.ok.1.1 j).1, by rw [eN, ← hj]; exact ok'.ok.2.1 j, (ok'.ok.1.1 j).2⟩
  have up : (S.map G.point).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine ((hS ▸ olds_pairwise t).and nd).imp_of_mem fun {x y} mx my h => ?_
    exact (ok'.ok.1.2 a.key.committee).1 (sub (List.mem_toFinset.2 mx)) (sub (List.mem_toFinset.2 my)) (lt_of_le_of_ne h.1 h.2)
  let x : MoulinMajority.Approvals.Report := ⟨a.committee, a.name, a.key.rho, a.key.t, origin⟩
  have reads : x.Reads := ⟨by show a.committee.length = 64; rw [← hash]; exact List.length_ofFn, hname, ho⟩
  have on : reportOn X.toTables files.1 files.2 = some x := reportOn_eq_some.2 ⟨reads, rep.symm, hash.symm⟩
  have nm : ((MoulinMajority.decodeParts files.2).getD []).getD 1 [] = a.name := by
    rw [rep, report_write, Early.decode_small (by simp [reportParts]) fun p m => (report_short reads p m).trans (by decide)]; rfl
  have seats : (G.members a.key.committee).filter (G.point · ∈ S.map G.point) = S.toFinset := by
    ext j
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_map]
    refine ⟨fun ⟨u, b, hb, e⟩ => ?_, fun u => ⟨sub (List.mem_toFinset.2 u), j, u, rfl⟩⟩
    exact (ok'.ok.1.2 a.key.committee).1.injOn (sub (List.mem_toFinset.2 hb)) u e ▸ hb
  obtain ⟨L, olds⟩ : ∃ L, t.partyList = i :: L := by
    have := ok'.least
    cases e : t.partyList <;> rw [e] at this <;> cases this
    exact ⟨_, rfl⟩
  rw [opens]
  simp only [seats, nm]
  rw [show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, k₀, w₀⟩).partyList = i :: L from olds]
  refine ref_compute (b := X.keyHash a.key.rho a.key.t) ((computes_ora _).bind ((computes_hashAt _ _).bind (computes_hashAt _ _)))
    (ref_compute (computes_hashAt _ _) ?_)
  rw [hash]
  unfold openBatch
  dsimp only
  refine ref_code (vec_spec _ (by rw [laid.2.1]; have := card_on_le ok'.ok.1 a.key.committee; omega)) fun vr er => ?_
  refine ref_code (vec_spec _ (by rw [rep]; have := report_length reads; dsimp only [x] at this; omega)) fun vp ep => ?_
  refine ref_code (partiesOf_spec (by simp; intro j m; have := pts j m; omega) (by simpa using len)) fun vs es => ?_
  refine ref_code (u8Of_spec (by omega)) fun vk ek => ?_
  have card : S.toFinset.card = S.length := List.toFinset_card_of_nodup nd
  have kw : k₀ ≤ 128 ∧ w₀ ≤ 128 := by rcases shape with u | u <;> omega
  refine ref_code (u8Of_spec (by omega)) fun vk₀ ek₀ => ref_code (u8Of_spec (by omega)) fun vw₀ ew₀ => ?_
  refine ref_code (committee_from_bytes_spec _) fun r hr => ?_
  rw [Plan.deref_val, er, if_pos ⟨fits, fun p hp => (hv _).2 (keys p (eN ▸ hp))⟩] at hr
  obtain ⟨ro, rfl, ero⟩ : ∃ ro, r = .Ok ro ∧ bytes ro.val = files.1 := by
    cases r with
    | Ok ro => exact ⟨ro, rfl, by rw [← er]; exact congrArg bytes (Except.ok.inj hr)⟩
    | Err _ => cases hr
  refine ref_code (reported_on_spec ro vp) fun o ho' => ?_
  rw [ero, ep, on] at ho'
  cases ho' with | @some v _ hv' => ?_
  have vl : vs.val.length = S.length := by rw [← nats_length, es, List.length_map]
  have en : enough v.committee vs.deref ⦃ b => b = true ⦄ := by
    refine enough_spec (hv'.committee ▸ fits) _ ?_ ?_ (by rw [Plan.deref_val, es]; exact up)
    · rw [hv'.committee, eT, Plan.deref_val, vl, ← card]; exact many
    · intro y m
      obtain ⟨j, mj, e⟩ := List.mem_map.1 (show y.val ∈ S.map G.point from es ▸ List.mem_map_of_mem (Plan.deref_val vs ▸ m))
      rw [hv'.committee, ← e]; exact ⟨(pts j mj).1, (pts j mj).2.1⟩
  have i0 (x y : U8) : Array.index_usize (Array.make 2#usize [x, y]) 0#usize = ok x := rfl
  have i1 (x y : U8) : Array.index_usize (Array.make 2#usize [x, y]) 1#usize = ok y := rfl
  have made (rb : Slice U8) (erb : bytes rb.val = files.1) (k' w' : U8) (e1 : k'.val = max k₀ 1) (e2 : w'.val = t.signers.card) :=
    batch_of_spec (t := t) ok' hw laid ne (Plan.deref_val v.report ▸ hv'.report ▸ erb ▸ on) rfl deal erb
      (show nats vs.deref.val = _ by rw [Plan.deref_val, es, hS]) ek e1 e2 hnu hdr
  have same : batchParts X.toTables S.toFinset a.key ⟨K, k₀, w₀⟩ x.committee x.name = [version, MoulinMajority.le 1 (if k₀ = 0 then 2 else 4), MoulinMajority.le 1 K, a.committee,
      MoulinMajority.counted (S.map G.point), a.name] ++ (if k₀ = 0 then [] else [MoulinMajority.le 1 k₀ ++ MoulinMajority.le 1 w₀]) ++ [X.keyHash a.key.rho a.key.t] := by
    rw [batchParts, show (MoulinMajority.Task.batch S.toFinset a.key ⟨K, k₀, w₀⟩).partyList = S from hS]
  rw [same] at made
  generalize (_ ++ _ ++ [X.keyHash a.key.rho a.key.t] : List Bytes) = parts at made ⊢
  dsimp only
  by_cases z : k₀ = 0
  case' pos =>
    rw [if_pos z]
    unfold SessionReadyBatch.batch_on coordinator.Coordinator.batch
    simp only [LawfulMonad.bind_assoc]
    refine ref_code en ?_
    rintro _ rfl
    simp only [if_true, LawfulMonad.bind_assoc, Std.lift, bind_tc_ok]
    refine ref_code (committee_as_bytes_spec _) fun rb erb => ref_code (made rb (by rw [erb, hv'.committee]) _ _ (by rw [z]; rfl) (by
      rw [signers_of_zero (t := t) z, UScalar.cast_val_eq]; show _ = S.toFinset.card; simp [vl, card]; omega)) ?_
  case' neg =>
    obtain ⟨k2, -, -, wle⟩ := shape.resolve_left fun u => z u.1
    rw [if_neg z]
    unfold SessionReadyBatch.packed_on coordinator.Coordinator.packed
    simp only [LawfulMonad.bind_assoc]
    refine ref_code en ?_
    rintro _ rfl
    simp only [if_true, LawfulMonad.bind_assoc, i0, i1, bind_tc_ok, if_neg (show ¬ vk₀ < 2#u8 by scalar_tac)]
    refine ref_code (committee_as_bytes_spec _) fun rb erb =>
      ref_code (made rb (by rw [erb, hv'.committee]) _ _ (by omega) (ew₀.trans (signers_card z wle).symm)) ?_
  all_goals
    rintro _ ⟨B, y, rfl, ey, hB⟩
    simp only [plain, bind_tc_ok, uncurry_apply_pair, LawfulMonad.bind_assoc]
    refine ref_code (old_spec (t := t) _ (by rw [Plan.deref_val, es, hS]) (hS ▸ len)) fun pv pl => ref_map fun l z rn cl => ?_
    refine spec_bind (open_ref law _ hB pv pl l z rn cl) fun r q => ?_
    cases z with
    | none => obtain ⟨x, rfl⟩ := q; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 .none
    | some h => obtain ⟨s, rfl, hs⟩ := q; simp only [plain, bind_tc_ok]; exact (spec_ok _).2 (.some ⟨hs, ey⟩)
omit X in
theorem codeRefs_of (law : ∀ X, ring.HeldLaws X → Courses X (coordinatorRels X.toTables)) (law' : ∀ X K, ring.HeldLaws X → Replays X K) : CodeRefs :=
  fun G k X j₀ key _ hw hv held =>
  ⟨coordinatorRels X.toTables, {
    run := fun t => calls_ref (law X held) (law' X _ held) _ id _ _ batch_of
    signs := fun t => calls_ref (law X held) (law' X k.K held) alloc.vec.VecSignature.Insts.Moulin_majority_fullSignerSessionOutcome
      (fun v => v.val.map fun s => bytes (show alloc.vec.Vec U8 from s).val) (fun e _ => match e with | .signed s => some s | .ready => none) Eq
      fun y u A _ s ty _ _ _ _ => by have := online_of y u A s ty; cases u <;> exact this
    batch := by
      rintro a files S K i nu dr rfl t ok b least hS fl deal hnu hdr
      exact batch_ref (law X held) hw hv a files S K i ⟨ok, b, least⟩ hS fl deal hnu hdr
    attempts := fun t r h e => ref_pure (spec_bind (attempts_spec e.2.1) fun v ev => (spec_ok _).2 ev)
    opens := fun t r h n m e hn hm => opens_ref (law X held) k j₀ key e hn hm
    complaint := fun t r h x d e hx hd => by
      simp only [code, model]
      refine ref_word hw hx hd fun a w ea ew => ref_pure ?_
      subst ea ew
      refine spec_mono (complaint_spec e a w) ?_
      rintro ⟨_ | _, r'⟩ q <;> exact q }⟩
end Refine.MoulinMajorityFull.Coordinator
