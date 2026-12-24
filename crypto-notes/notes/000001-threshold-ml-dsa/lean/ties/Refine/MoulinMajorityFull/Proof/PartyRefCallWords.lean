import Refine.MoulinMajorityFull.Proof.PartyRefLen
import Refine.MoulinMajorityFull.Proof.PartyRefTop
import Refine.MoulinMajorityFull.Proof.PartyRefWordsKey
import Refine.MoulinMajorityFull.Proof.PartyRefWordsVouch
open Common Refine.MoulinMajorityFull.SignerProgram Refine.MoulinMajorityFull.Words Rust
open MoulinMajority moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
open Aeneas.Std.WP
namespace RefCall

theorem wordShown_eq (r : core.result.Result Unit error.Error) : wordShown r = RefWords.wordOf r := by
  cases r <;> rfl

theorem len_le (hw : System.Platform.numBits = 64) {b : Bytes} (h : b.length < 2 ^ 60) : b.length ≤ Usize.max := by
  rw [RefLen.usize_max hw]; omega

section
variable [X : Rust.Ext]

theorem keyOf_spec (hw : System.Platform.numBits = 64) (d : Bytes) (hl : d.length < 2 ^ 60)
    (hsv : ∀ z ∈ fileParts d, Serves X.toTables z.2.2) :
    SignerProgram.keyOf d ⦃ r => ResultIs (fun k z => GroupKeyIs X.toTables k z.1 z.2.1 z.2.2.1 z.2.2.2) r
      (storedKey X.toTables d) ⦄ := by
  obtain ⟨s, es, hs⟩ := RefTop.sliceOf_ok (len_le hw hl)
  unfold SignerProgram.keyOf
  rw [es, bind_tc_ok]
  have hb : s.val.length < 2 ^ 61 := by rw [← bytes_length, hs]; omega
  have := from_stored_spec s hb (by rw [hs]; exact hsv)
  rw [hs] at this
  exact this

theorem serves_of {d : Bytes} (h : Words.certServes X.toTables d) : ∀ z ∈ fileParts d, Serves X.toTables z.2.2 :=
  fun z hz hl => h z hz hl

theorem keptOf_spec {k : signer.values.GroupKey} {d' rep : Bytes} {x : Approvals.Report} {c : Bytes}
    (hk : GroupKeyIs X.toTables k d' rep x c) (hr : committeeTakes X.toTables d') :
    SignerProgram.keptOf k ⦃ kept => RefWords.KeptOf d' x kept ⦄ := by
  unfold SignerProgram.keptOf
  have hfit : CommitteeFits (bytes k.reported.committee.val) := by rw [hk.reported.committee]; exact hr.1
  refine spec_bind (values_hash_spec _) fun a ha => spec_bind (values_title_spec hfit) fun t ht => ?_
  refine spec_mono (kept_new_spec a k.hash t) fun kept hkept => ?_
  unfold RefWords.KeptOf
  rw [hkept, ha, ht, hk.hash, hk.reported.committee]
end

def Public.isWord : Public → Bool
  | .start _ | .join _ | .openSigning _ _ | .step _ _ _ _ | .disclose _ | .abort _ => false
  | _ => true

theorem word_ref (hw : System.Platform.numBits = 64) (X : Rust.Ext) {p : signer.party.Signer}
    {q : SignerQ batch.Ready Signing} (hs : RefRuns.SIs X p q) (hd : RefWords.DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max)
    (hwait : p.participant.waiting.items.length < Usize.max) (hmsg : p.messages.items.length < Usize.max)
    (x : Public) (hx : Public.isWord x = true) (hn : ∀ n ∈ x.nums, n < 2 ^ 64) (hstr : ∀ b ∈ x.strings, b.length < 2 ^ 60)
    {z : Shown} {q' : SignerQ batch.Ready Signing} (hq : Words.word X.toTables q x = .ok (z, q')) :
    ∃ p', SignerProgram.word (X := X) p x = .ok (z, p') ∧ RefRuns.SIs X p' q' := by
  cases x with
  | start _ | join _ | openSigning _ _ | step _ _ _ _ | disclose _ | abort _ => simp [Public.isWord] at hx
  | approveKey =>
    obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists (RefWords.approveKey_ref (X := X) hs hq)
    simp only at h1 h2
    refine ⟨b, ?_, h2⟩
    simp only [SignerProgram.word, e, bind_tc_ok, wordShown_eq]
    rw [← h1]; rfl
  | withdrawVouches =>
    obtain ⟨⟨a, b⟩, e, h2⟩ := spec_imp_exists (RefWords.withdrawVouches_ref (X := X) hs hwait hmsg hq)
    have hz : z = .word true := by
      have := Result.ok_injective hq; exact (congrArg Prod.fst this).symm
    refine ⟨b, ?_, h2⟩
    simp only [SignerProgram.word, e, bind_tc_ok, hz]
    rfl
  | withdraw c m =>
    have hcl : c.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hml : m.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    obtain ⟨cs, ecs, hcs⟩ := RefTop.sliceOf_ok (len_le hw hcl)
    obtain ⟨ms, ems, hms⟩ := RefTop.sliceOf_ok (len_le hw hml)
    have hmlen : ms.val.length + 257 ≤ Usize.max := by
      rw [← bytes_length, hms, RefLen.usize_max hw]; omega
    obtain ⟨mr, emr, hmr⟩ := spec_imp_exists (message_new_spec cs ms hmlen)
    have hcsl : cs.val.length = c.length := by rw [← hcs, bytes_length]
    rw [hcs, hms, hcsl] at hmr
    have hq0 : Words.withdraw X.toTables q c m = ok (z, q') := hq
    by_cases hc : 255 < c.length
    · rw [if_pos hc] at hmr
      unfold Words.withdraw at hq0
      rw [if_pos hc] at hq0
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq0).symm
      cases mr with
      | Ok v => simp [okAs] at hmr
      | Err e => exact ⟨p, by simp [SignerProgram.word, ecs, ems, emr, bind_tc_ok], hs⟩
    · rw [if_neg hc] at hmr
      cases mr with
      | Err e => simp [okAs] at hmr
      | Ok msg =>
        simp only [okAs, Except.ok.injEq] at hmr
        have hz : z = .word true := by
          unfold Words.withdraw at hq0; rw [if_neg hc] at hq0
          exact (congrArg Prod.fst (Result.ok_injective hq0)).symm
        have hmv : bytes (alloc.vec.Vec.deref msg).val = formatted c m := by
          have e0 : (alloc.vec.Vec.deref msg).val = msg.val := by simp [alloc.vec.Vec.deref]
          rw [e0]; exact hmr
        obtain ⟨⟨a, b⟩, e, h2⟩ := spec_imp_exists (RefWords.withdraw_ref (X := X) hs hwait hmsg
          (s := alloc.vec.Vec.deref msg) ⟨not_lt.1 hc, hmv⟩ hq0)
        refine ⟨b, ?_, h2⟩
        simp only [SignerProgram.word, ecs, ems, emr, bind_tc_ok, e, hz]
        rfl
  | withdrawVouch rb =>
    have hrl : rb.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    obtain ⟨rs, ers, hrs⟩ := RefTop.sliceOf_ok (len_le hw hrl)
    obtain ⟨hv, ehv, hhv⟩ := spec_imp_exists (holding_spec (X := X) rs)
    rw [hrs] at hhv
    have hmv : bytes (alloc.vec.Vec.deref hv).val = X.holding rb := by
      have e0 : (alloc.vec.Vec.deref hv).val = hv.val := by simp [alloc.vec.Vec.deref]
      rw [e0]; exact hhv
    have hq0 : Words.unvouch X.toTables q rb = ok (z, q') := hq
    have hz : z = .word true := (congrArg Prod.fst (Result.ok_injective hq0)).symm
    obtain ⟨⟨a, b⟩, e, h2⟩ := spec_imp_exists (RefWords.unvouch_ref (X := X) hs hwait hmsg hmv hq0)
    refine ⟨b, ?_, h2⟩
    simp only [SignerProgram.word, ers, ehv, bind_tc_ok, e, hz]
    rfl
  | vouch rb =>
    have hrl : rb.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    obtain ⟨rep, erep, hrep⟩ := RefTop.vec_ok (len_le hw hrl)
    obtain ⟨rs, ers, hrs⟩ := RefTop.sliceOf_ok (len_le hw hrl)
    obtain ⟨own, eown, hown⟩ := spec_imp_exists (RefWords.own_kept_spec (X := X) hs hd hek rs)
    rw [hrs] at hown
    generalize hor : ownKeyShare X.toTables q rb = orr at hown
    rcases own with _ | ⟨w, nm, kk⟩
    · have hkept : ∀ z ∈ ownKeyShare X.toTables q rb, RefWords.KeptOf z.1.committee (z.1.report X.toTables)
          (Array.repeat 3#usize (Array.repeat 64#usize 0#u8)) := by
        rw [hor]; cases hown; intro z hz; cases hz
      obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists (RefWords.vouch_ref (X := X) hs hd hek hrep hkept hq)
      simp only at h1 h2
      refine ⟨b, ?_, h2⟩
      simp only [SignerProgram.word, erep, ers, eown, bind_tc_ok]
      rw [e, bind_tc_ok, ← h1]
      cases a <;> rfl
    · have hkept : ∀ z ∈ ownKeyShare X.toTables q rb, RefWords.KeptOf z.1.committee (z.1.report X.toTables) kk := by
        intro z hz
        rw [hor, Option.mem_def] at hz
        subst hz
        cases hown with
        | some h0 => exact h0.2.2
      obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists (RefWords.vouch_ref (X := X) hs hd hek hrep hkept hq)
      simp only at h1 h2
      refine ⟨b, ?_, h2⟩
      simp only [SignerProgram.word, erep, ers, eown, bind_tc_ok]
      rw [e, bind_tc_ok, ← h1]
      cases a <;> rfl
  | approve d c m =>
    have hdl : d.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hcl : c.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hml : m.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hq1 : (if Words.certServes X.toTables d then Words.approve X.toTables q d c m else .fail .panic) = ok (z, q') := hq
    split at hq1
    swap
    · exact absurd hq1 Aeneas.Std.fail_not_ok
    next hcs =>
    obtain ⟨kr, ekr, hkr⟩ := spec_imp_exists (keyOf_spec (X := X) hw d hdl (serves_of hcs))
    have hto := storedKey_toOption X.toTables d
    cases hst : storedKey X.toTables d with
    | error e =>
      rw [hst] at hkr hto
      have hfs : Words.fromStored X.toTables d = none := by rw [← hto]; rfl
      unfold Words.approve at hq1
      rw [hfs] at hq1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1).symm
      cases kr with
      | Ok k => cases hkr
      | Err e' => exact ⟨p, by simp [SignerProgram.word, ekr, bind_tc_ok], hs⟩
    | ok v =>
      obtain ⟨d', rep, x, cc⟩ := v
      rw [hst] at hkr hto
      obtain ⟨hfp, hrt, -⟩ := storedKey_takes hst
      cases kr with
      | Err e' => cases hkr
      | Ok k =>
        have hkey : RefWords.KeyOf (X := X) d k d' rep x cc := ⟨hst, hkr, serves_of hcs _ hfp⟩
        obtain ⟨kept, ekept, hkept⟩ := spec_imp_exists (keptOf_spec (X := X) hkr hrt)
        obtain ⟨cs, ecs, hcs'⟩ := RefTop.sliceOf_ok (len_le hw hcl)
        obtain ⟨ms, ems, hms⟩ := RefTop.sliceOf_ok (len_le hw hml)
        have hmlen : ms.val.length + 257 ≤ Usize.max := by
          rw [← bytes_length, hms, RefLen.usize_max hw]; omega
        obtain ⟨mr, emr, hmr⟩ := spec_imp_exists (message_new_spec cs ms hmlen)
        have hcsl : cs.val.length = c.length := by rw [← hcs', bytes_length]
        rw [hcs', hms, hcsl] at hmr
        by_cases hc : 255 < c.length
        · rw [if_pos hc] at hmr
          have hfs : Words.fromStored X.toTables d = some (d', x, rep) := by rw [← hto]; rfl
          unfold Words.approve at hq1
          rw [hfs] at hq1
          dsimp only at hq1
          rw [if_pos hc] at hq1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1).symm
          cases mr with
          | Ok v => simp [okAs] at hmr
          | Err e => exact ⟨p, by simp [SignerProgram.word, ekr, ekept, ecs, ems, emr, bind_tc_ok], hs⟩
        · rw [if_neg hc] at hmr
          cases mr with
          | Err e => simp [okAs] at hmr
          | Ok msg =>
            simp only [okAs, Except.ok.injEq] at hmr
            obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists (RefWords.approve_ref (X := X) hs hd hek hkey hkept
              ⟨not_lt.1 hc, hmr⟩ hq1)
            simp only at h1 h2
            refine ⟨b, ?_, h2⟩
            simp only [SignerProgram.word, ekr, ekept, ecs, ems, emr, bind_tc_ok, e, wordShown_eq]
            rw [← h1]; rfl
  | approveResharing d nb n =>
    have hdl : d.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hnl : nb.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hnn : n < 2 ^ 64 := hn _ (by simp [Public.nums])
    have hq1 : (if Words.certServes X.toTables d then Words.resharing X.toTables q d nb n else .fail .panic) = ok (z, q') := hq
    split at hq1
    swap
    · exact absurd hq1 Aeneas.Std.fail_not_ok
    next hcs =>
    obtain ⟨kr, ekr, hkr⟩ := spec_imp_exists (keyOf_spec (X := X) hw d hdl (serves_of hcs))
    have hto := storedKey_toOption X.toTables d
    cases hst : storedKey X.toTables d with
    | error e =>
      rw [hst] at hkr hto
      have hfs : Words.fromStored X.toTables d = none := by rw [← hto]; rfl
      unfold Words.resharing at hq1
      rw [hfs] at hq1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1).symm
      cases kr with
      | Ok k => cases hkr
      | Err e' => exact ⟨p, by simp [SignerProgram.word, SignerProgram.word.reshare, ekr, bind_tc_ok], hs⟩
    | ok v =>
      obtain ⟨d', rep, x, cc⟩ := v
      rw [hst] at hkr hto
      obtain ⟨hfp, hrt, -⟩ := storedKey_takes hst
      have hfs : Words.fromStored X.toTables d = some (d', x, rep) := by rw [← hto]; rfl
      cases kr with
      | Err e' => cases hkr
      | Ok k =>
        have hkey : RefWords.KeyOf (X := X) d k d' rep x cc := ⟨hst, hkr, serves_of hcs _ hfp⟩
        obtain ⟨ns, ens, hns⟩ := RefTop.sliceOf_ok (len_le hw hnl)
        obtain ⟨nr, enr, hnr⟩ := spec_imp_exists (committee_from_bytes_spec (X := X) ns)
        rw [hns] at hnr
        by_cases ht : committeeTakes X.toTables nb
        swap
        · rw [if_neg ht] at hnr
          unfold Words.resharing at hq1
          rw [hfs] at hq1
          dsimp only at hq1
          rw [if_pos (fun c => ht c.1)] at hq1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1).symm
          cases nr with
          | Ok v => simp [okAs] at hnr
          | Err e => exact ⟨p, by simp [SignerProgram.word, SignerProgram.word.reshare, ekr, ens, enr, bind_tc_ok], hs⟩
        · rw [if_pos ht] at hnr
          cases nr with
          | Err e => simp [okAs] at hnr
          | Ok nw =>
            simp only [okAs, Except.ok.injEq] at hnr
            have hnb : bytes nw.val = nb := by rw [show nw.val = ns.val from hnr, hns]
            have hfit : CommitteeFits (bytes k.reported.committee.val) := by rw [hkr.reported.committee]; exact hrt.1
            obtain ⟨old, eold, hold⟩ := spec_imp_exists (values_hash_spec (X := X) k.reported.committee)
            obtain ⟨t, et, hti⟩ := spec_imp_exists (values_title_spec hfit)
            obtain ⟨nh, enh, hnh⟩ := spec_imp_exists (values_hash_spec (X := X) nw)
            obtain ⟨w, ew, hwd⟩ := spec_imp_exists (resharing_word_spec (X := X) t old nh k.hash)
            obtain ⟨u, eu, hu⟩ := RefTop.u64Of_ok hnn
            have hword : RefWords.WordOf (X := X) d' x nb old w := by
              refine ⟨by rw [hold, hkr.reported.committee], ?_⟩
              rw [hwd, hti, hold, hnh, hkr.reported.committee, hnb, hkr.hash]
            obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists (RefWords.resharing_ref (X := X) hs hd hek hkey ⟨hnb, ht⟩ hword hu hq1)
            simp only at h1 h2
            refine ⟨b, ?_, h2⟩
            simp only [SignerProgram.word, SignerProgram.word.reshare, hnn, ekr, ens, enr, eold, et, enh, ew, eu, bind_tc_ok,
              Bool.false_eq_true, if_false, e, wordShown_eq, not_true_eq_false, if_false]
            rw [← h1]; rfl
  | approveJoining d nb n =>
    have hdl : d.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hnl : nb.length < 2 ^ 60 := hstr _ (by simp [Public.strings])
    have hnn : n < 2 ^ 64 := hn _ (by simp [Public.nums])
    have hq1 : (if Words.certServes X.toTables d then Words.joining X.toTables q d nb n else .fail .panic) = ok (z, q') := hq
    split at hq1
    swap
    · exact absurd hq1 Aeneas.Std.fail_not_ok
    next hcs =>
    obtain ⟨kr, ekr, hkr⟩ := spec_imp_exists (keyOf_spec (X := X) hw d hdl (serves_of hcs))
    have hto := storedKey_toOption X.toTables d
    cases hst : storedKey X.toTables d with
    | error e =>
      rw [hst] at hkr hto
      have hfs : Words.fromStored X.toTables d = none := by rw [← hto]; rfl
      unfold Words.joining at hq1
      rw [hfs] at hq1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1).symm
      cases kr with
      | Ok k => cases hkr
      | Err e' => exact ⟨p, by simp [SignerProgram.word, SignerProgram.word.reshare, ekr, bind_tc_ok], hs⟩
    | ok v =>
      obtain ⟨d', rep, x, cc⟩ := v
      rw [hst] at hkr hto
      obtain ⟨hfp, hrt, -⟩ := storedKey_takes hst
      have hfs : Words.fromStored X.toTables d = some (d', x, rep) := by rw [← hto]; rfl
      cases kr with
      | Err e' => cases hkr
      | Ok k =>
        have hkey : RefWords.KeyOf (X := X) d k d' rep x cc := ⟨hst, hkr, serves_of hcs _ hfp⟩
        obtain ⟨ns, ens, hns⟩ := RefTop.sliceOf_ok (len_le hw hnl)
        obtain ⟨nr, enr, hnr⟩ := spec_imp_exists (committee_from_bytes_spec (X := X) ns)
        rw [hns] at hnr
        by_cases ht : committeeTakes X.toTables nb
        swap
        · rw [if_neg ht] at hnr
          unfold Words.joining at hq1
          rw [hfs] at hq1
          dsimp only at hq1
          rw [if_pos (fun c => ht c.1)] at hq1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hq1).symm
          cases nr with
          | Ok v => simp [okAs] at hnr
          | Err e => exact ⟨p, by simp [SignerProgram.word, SignerProgram.word.reshare, ekr, ens, enr, bind_tc_ok], hs⟩
        · rw [if_pos ht] at hnr
          cases nr with
          | Err e => simp [okAs] at hnr
          | Ok nw =>
            simp only [okAs, Except.ok.injEq] at hnr
            have hnb : bytes nw.val = nb := by rw [show nw.val = ns.val from hnr, hns]
            have hfit : CommitteeFits (bytes k.reported.committee.val) := by rw [hkr.reported.committee]; exact hrt.1
            obtain ⟨old, eold, hold⟩ := spec_imp_exists (values_hash_spec (X := X) k.reported.committee)
            obtain ⟨t, et, hti⟩ := spec_imp_exists (values_title_spec hfit)
            obtain ⟨nh, enh, hnh⟩ := spec_imp_exists (values_hash_spec (X := X) nw)
            obtain ⟨w, ew, hwd⟩ := spec_imp_exists (resharing_word_spec (X := X) t old nh k.hash)
            obtain ⟨u, eu, hu⟩ := RefTop.u64Of_ok hnn
            have hword : RefWords.WordOf (X := X) d' x nb old w := by
              refine ⟨by rw [hold, hkr.reported.committee], ?_⟩
              rw [hwd, hti, hold, hnh, hkr.reported.committee, hnb, hkr.hash]
            obtain ⟨⟨a, b⟩, e, h1, h2⟩ := spec_imp_exists (RefWords.joining_ref (X := X) hs hkey ⟨hnb, ht⟩ hword hu hq1)
            simp only at h1 h2
            refine ⟨b, ?_, h2⟩
            simp only [SignerProgram.word, SignerProgram.word.reshare, hnn, ekr, ens, enr, eold, et, enh, ew, eu, bind_tc_ok,
              if_true, e, wordShown_eq, not_true_eq_false, if_false]
            rw [← h1]; rfl
end RefCall
end Refine.MoulinMajorityFull
