import Refine.MoulinMajorityFull.Proof.BatchCarried
import Refine.MoulinMajorityFull.Proof.PartyCountedAll
import Refine.MoulinMajorityFull.Proof.PartyCountedLen
import Refine.MoulinMajorityFull.Proof.PartyRefCallWords
import Refine.MoulinMajorityFull.Proof.PartyRefOnlineSignerOpen
import Refine.MoulinMajorityFull.Proof.PartyRefOnlineTie
import Refine.MoulinMajorityFull.Proof.PartyRefRunsCalls2
import Refine.MoulinMajorityFull.Proof.PartyRefStartSigner
open Common Refine.MoulinMajorityFull.RefOnline Refine.MoulinMajorityFull.SignerProgram
open _root_.Rust MoulinMajority moulin_majority_full.signer.party moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
open Aeneas.Std.WP
namespace RefCall
variable (E : Tables → Rust.Ext)

theorem handleOf_ok {h : ℕ × ℕ} (h1 : h.1 < 2 ^ 64) (h2 : h.2 < 2 ^ 64) :
    ∃ r, handleOf h = ok r ∧ RefRuns.handle r = h := by
  obtain ⟨a, ea, ha⟩ := RefTop.u64Of_ok h1
  obtain ⟨b, eb, hb⟩ := RefTop.u64Of_ok h2
  exact ⟨(a, b), by simp only [handleOf, ea, eb, bind_tc_ok], by simp [RefRuns.handle, Rel.num, ha, hb]⟩

theorem usizeOf_ok (hw : System.Platform.numBits = 64) {n : ℕ} (h : n ≤ Usize.max) :
    ∃ u : Usize, usizeOf n = ok u ∧ u.val = n := by
  refine ⟨⟨BitVec.ofNat _ n⟩, by rw [usizeOf, dif_pos h], ?_⟩
  show (BitVec.ofNat _ n).toNat = n
  rw [RefLen.usize_max hw] at h
  rw [BitVec.toNat_ofNat]
  simp [UScalarTy.numBits, hw]; omega
theorem short_le (hw : System.Platform.numBits = 64) {n : ℕ} (h : n < 2 ^ 60) : n ≤ Usize.max := by
  rw [RefLen.usize_max hw]; omega
theorem num_le (hw : System.Platform.numBits = 64) {n : ℕ} (h : n < 2 ^ 64) : n ≤ Usize.max := by
  rw [RefLen.usize_max hw]; omega
theorem nextShown_eq (r : core.result.Result signer.party.Next error.Error) : nextShown r = RefRuns.nextShown r := by
  rcases r with (_ | _ | _ | _ | _ | _ | _ | _) | _ <;> rfl
theorem startedShown_online (r : core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error) :
    SignerProgram.startedShown r = RefOnline.startedShown r := by
  rcases r with ⟨⟨_, _⟩, _⟩ | _ <;> rfl
theorem startedShown_start (r : core.result.Result (signer.party.Run × alloc.vec.Vec U8) error.Error) :
    SignerProgram.startedShown r = Ref.startedShown r := by
  rcases r with ⟨⟨_, _⟩, _⟩ | _ <;> rfl
theorem carriedOk_of (hw : System.Platform.numBits = 64) (X : Rust.Ext) {b : Bytes} {tt : task.Task}
    (ht : taskIn b = some (asked tt)) : Ref.CarriedOk tt := by
  intro v hk hfit hhold htries h2f
  have hf := (taskIn_eq_some.1 ht).1
  refine Batch.carried_returns (X := X) hw hk (by simpa [asked, nats] using hf.parties) hfit ?_ ?_
    (by simpa [asked, nats] using h2f)
  · intro x hx
    simp only [committeeHolds, asked, nats, List.all_eq_true, List.mem_map, decide_eq_true_eq] at hhold
    exact hhold _ ⟨x, hx, rfl⟩
  · simp only [batchAttempts, asked, byte_val] at htries; exact of_decide_eq_true htries
theorem carriedOkPacked_of (hw : System.Platform.numBits = 64) (X : Rust.Ext) {b : Bytes} {tt : task.Task}
    (ht : taskIn b = some (asked tt)) : Ref.CarriedOkPacked tt := by
  intro v hk hfit hhold htries h2f hpk
  have hf := (taskIn_eq_some.1 ht).1
  simp only [packsQ, asked, nats, List.length_map, decide_eq_true_eq] at hpk
  obtain ⟨p1, p2, p3, p4⟩ := hpk
  have h3 := hfit.three
  refine Batch.carried_returns_packed (X := X) hw hk (by simpa [asked, nats] using hf.parties) hfit ?_ ?_
    (by simpa [asked, nats] using h2f) ⟨p1, p2, by omega, p4⟩
  · intro x hx
    simp only [committeeHolds, asked, nats, List.all_eq_true, List.mem_map, decide_eq_true_eq] at hhold
    exact hhold _ ⟨x, hx, rfl⟩
  · simp only [batchAttempts, asked, byte_val] at htries; exact of_decide_eq_true htries
theorem shownShown_eq (r : core.result.Result (alloc.vec.Vec U8) error.Error) : shownShown r = RefRuns.showShown r := by
  rcases r with _ | _ <;> rfl

theorem entered (hE : ∀ g, (E g).toTables = g) {g : Tables} {p : Signer} {q : SignerQ batch.Ready Signing}
    (h : partyR E g p q) (box : Box) :
    RefRuns.SIs (E g) { p with participant := { p.participant with host := (Host.enter p.participant.host box : Host) } }
      { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } := by
  obtain ⟨a, b, c, d, e, f⟩ := (RefTop.enter_tie E h box).1
  unfold RefRuns.SIs; rw [hE g]; exact ⟨a, b, c, d, e, f⟩

theorem call_ref (hw : System.Platform.numBits = 64) (hE : ∀ g, (E g).toTables = g)
    (_laws : ∀ g, ring.HeldLaws (E g)) (g : Tables) (hg : RefTop.partyGood g) (x : Public)
    (box : Box) (hsz : x.Sized box) (p : Signer) (q : SignerQ batch.Ready Signing) (h : partyR E g p q)
    (z : Shown) (q' : SignerQ batch.Ready Signing) (hq : SignerQ.call (qParts E) g x box q = .ok (z, q')) :
    ∃ p', SignerProgram.call (X := E g) x box p = .ok (z, p') ∧ partyR E g p' q' := by
  have hT' := takes_call g q (qParts E) x box h.2.1 _ hq
  have hB' := bounded_call (qParts E) g x box q h.2.2.1 _ hq
  have hC' := counted_call (qParts E) g x box q h.2.2.2 _ hq
  suffices ∃ p', SignerProgram.call (X := E g) x box p = .ok (z, p') ∧ RefRuns.SIs (E g) p' q' by
    obtain ⟨p', e, hs⟩ := this
    refine ⟨p', e, ?_, hT', hB', hC'⟩
    unfold RefRuns.SIs at hs; rw [hE g] at hs; exact hs
  have hc : q.calls < 2 ^ 39 := by
    by_contra hc
    simp only [SignerQ.call, if_pos hc] at hq
    exact Aeneas.Std.fail_not_ok hq
  have hs1 := entered E hE h box
  have hkf : Ref.KeyFits (X := E g) { q.party with host := q.party.host.enter box } := by
    show (Host.ek (E g).toTables (q.party.host.enter box)).length ≤ Usize.max
    rw [hE g]; exact hg _
  have hdf : Ref.DiskFits { q.party with host := q.party.host.enter box } := by
    intro a x hx
    have := hsz.1 a x hx
    rw [RefLen.usize_max hw]; omega
  have hrt : Words.committeeTakes (E g).toTables q.party.committee := by rw [hE g]; exact h.2.1.1
  have hdw : RefWords.DiskFits (q.party.host.enter box) := by
    intro a x hx
    have := hsz.1 a x hx
    rw [RefLen.usize_max hw]; omega
  have hek : (Host.ek (E g).toTables (q.party.host.enter box)).length ≤ Usize.max := by
    rw [hE g]; exact hg _
  have hmax : 2 ^ 39 < Usize.max := by rw [RefLen.usize_max hw]; norm_num
  have hwaves : p.participant.signings.items.length < Usize.max :=
    lt_of_le_of_lt (CountedLen.phases_len h.1 h.2.2.2 h.2.2.1) (hc.trans hmax)
  have hwait : p.participant.waiting.items.length < Usize.max :=
    lt_of_le_of_lt (CountedLen.waiting_len h.1 h.2.2.2 h.2.2.1) (hc.trans hmax)
  have hmsg : p.messages.items.length < Usize.max :=
    lt_of_le_of_lt (CountedLen.signer_messages_len h.1 h.2.2.2) (hc.trans hmax)
  unfold SignerQ.call at hq
  rw [if_neg (not_not.2 hc)] at hq
  unfold SignerProgram.call
  by_cases hwd : RefCall.Public.isWord x = true
  · have hq' : Words.word (E g).toTables
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } x = ok (z, q') := by
      rw [hE g]; cases x <;> simp [RefCall.Public.isWord] at hwd <;> exact hq
    obtain ⟨p', e, hp'⟩ := word_ref hw (E g) hs1 hdw hek hwait hmsg x hwd hsz.2.1 hsz.2.2.1 hq'
    refine ⟨p', ?_, hp'⟩
    cases x <;> simp [RefCall.Public.isWord] at hwd <;> exact e
  cases x with
  | abort hh =>
    have hn1 : hh.1 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hn2 : hh.2 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    obtain ⟨r, er, hr⟩ := handleOf_ok hn1 hn2
    have hwl : p.participant.waiting.items.length ≤ Usize.max := RefLen.waiting_len hw h.1.party h.2.2.1
    obtain ⟨p', ep', hp'⟩ := spec_imp_exists (RefRuns.signer_end_ref (E g) hs1 r hwl)
    simp only [pure] at hq
    have hq' := Result.ok_injective hq
    rw [hr] at hp'
    refine ⟨p', ?_, ?_⟩
    · simp only [er, bind_tc_ok, ep']
      have hz := congrArg Prod.fst hq'
      simp only at hz
      rw [← hz]
      unfold SignerQ.endRun; split <;> rfl
    · have hq2 := congrArg Prod.snd hq'
      simp only at hq2
      rw [← hq2]; exact hp'
  | step hh c pr f =>
    have hn1 : hh.1 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hn2 : hh.2 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hnf : f < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hcl : c.length < 2 ^ 60 := hsz.2.2.1 _ (by simp [Public.strings])
    have hpl : pr.length < 2 ^ 60 := hsz.2.2.1 _ (by simp [Public.strings])
    obtain ⟨r, er, hr⟩ := handleOf_ok hn1 hn2
    obtain ⟨cv, ecv, hcv⟩ := RefTop.vec_ok (short_le hw hcl)
    obtain ⟨pv, epv, hpv⟩ := RefTop.vec_ok (short_le hw hpl)
    obtain ⟨fl, efl, hfl⟩ := usizeOf_ok hw (num_le hw hnf)
    have hq2 : SignerQ.step (Parts.run (E g))
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } (RefRuns.handle r) (bytes (⟨cv⟩ : alloc.sync.Arc (alloc.vec.Vec U8)).val.val) (bytes pv.val) fl.val =
        ok (z, q') := by
      rw [hr, hcv, hpv, hfl]; exact hq
    obtain ⟨y', ey', hy1, hy2⟩ := spec_imp_exists (RefRuns.signer_step_ref (E g) (Ref.dutyFun (X := E g)) hs1 r
      ⟨⟨cv⟩, pv, fl⟩ hwait.le hq2)
    obtain ⟨a, b⟩ := y'
    simp only at hy1 hy2
    refine ⟨b, ?_, hy2⟩
    simp only [er, ecv, epv, efl, bind_tc_ok, ey', nextShown_eq]
    rw [← hy1]; rfl
  | disclose hh =>
    have hn1 : hh.1 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hn2 : hh.2 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    obtain ⟨r, er, hr⟩ := handleOf_ok hn1 hn2
    have hq2 : SignerQ.showRun (Parts.run (E g))
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } (RefRuns.handle r) =
        ok (z, q') := by
      rw [hr]; exact hq
    obtain ⟨y', ey', hy1, hy2⟩ := spec_imp_exists (RefRuns.signer_show_ref (E g) (Ref.dutyFun (X := E g)) hs1 r hwait.le hq2)
    obtain ⟨a, b⟩ := y'
    simp only at hy1 hy2
    refine ⟨b, ?_, hy2⟩
    simp only [er, bind_tc_ok, ey', shownShown_eq]
    rw [← hy1]; rfl
  | openSigning hh o =>
    have hn1 : hh.1 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hn2 : hh.2 < 2 ^ 64 := hsz.2.1 _ (by simp [Public.nums])
    have hol : o.length < 2 ^ 60 := hsz.2.2.1 _ (by simp [Public.strings])
    obtain ⟨r, er, hr⟩ := handleOf_ok hn1 hn2
    obtain ⟨ov, eov, hov⟩ := RefTop.vec_ok (short_le hw hol)
    have hq2 : SignerQ.openOnline (E g).toTables (Parts.ops (E g)) (Parts.run (E g))
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 }
        ((r.1 : U64).val, Rel.num r.2) (bytes ov.val) = ok (z, q') := by
      rw [hE g, hov, show ((r.1 : U64).val, Rel.num r.2) = hh from hr]; exact hq
    have hsi : SI (E g)
        { p with participant := { p.participant with host := (Host.enter p.participant.host box : Host) } }
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } := hs1
    obtain ⟨y', ey', hy1, hy2⟩ := spec_imp_exists (signer_open_online_ref (X := E g) (soundRef (E g))
      (beginRef (E g) (Ref.dutyFun (X := E g))) (dropRef (E g)) hsi hwaves hwait.le r ov (by rw [hov]; omega) hq2)
    obtain ⟨a, b⟩ := y'
    simp only at hy1 hy2
    refine ⟨b, ?_, hy2⟩
    simp only [er, eov, bind_tc_ok, ey', startedShown_online]
    rw [← hy1]; rfl
  | start d =>
    have hdl : d.length < 2 ^ 60 := hsz.2.2.1 _ (by simp [Public.strings])
    obtain ⟨tv, etv, htv⟩ := RefTop.vec_ok (short_le hw hdl)
    have hq2 : SignerQ.startOn (Parts.run (E g)) ⟨Parts.carried (E g)⟩ (E g).toTables
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } (bytes tv.val) false =
        ok (z, q') := by
      rw [hE g, htv]; exact hq
    obtain ⟨y', ey', hy1, hy2⟩ := spec_imp_exists (Ref.startOn_ref (X := E g) hs1 hkf hdf hrt hwait.le tv
      (fun tt ht => ⟨carriedOk_of hw (E g) ht, carriedOkPacked_of hw (E g) ht⟩) false hq2)
    obtain ⟨a, b⟩ := y'
    simp only at hy1 hy2
    refine ⟨b, ?_, hy2⟩
    simp only [Bool.false_eq_true, if_false] at ey'
    simp only [etv, bind_tc_ok, ey', startedShown_start]
    rw [← hy1]; rfl
  | join d =>
    have hdl : d.length < 2 ^ 60 := hsz.2.2.1 _ (by simp [Public.strings])
    obtain ⟨tv, etv, htv⟩ := RefTop.vec_ok (short_le hw hdl)
    have hq2 : SignerQ.startOn (Parts.run (E g)) ⟨Parts.carried (E g)⟩ (E g).toTables
        { q with party := { q.party with host := q.party.host.enter box }, calls := q.calls + 1 } (bytes tv.val) true =
        ok (z, q') := by
      rw [hE g, htv]; exact hq
    obtain ⟨y', ey', hy1, hy2⟩ := spec_imp_exists (Ref.startOn_ref (X := E g) hs1 hkf hdf hrt hwait.le tv
      (fun tt ht => ⟨carriedOk_of hw (E g) ht, carriedOkPacked_of hw (E g) ht⟩) true hq2)
    obtain ⟨a, b⟩ := y'
    simp only at hy1 hy2
    refine ⟨b, ?_, hy2⟩
    simp only [if_true] at ey'
    simp only [etv, bind_tc_ok, ey', startedShown_start]
    rw [← hy1]; rfl
  | _ => simp [RefCall.Public.isWord] at hwd
end RefCall
end Refine.MoulinMajorityFull
