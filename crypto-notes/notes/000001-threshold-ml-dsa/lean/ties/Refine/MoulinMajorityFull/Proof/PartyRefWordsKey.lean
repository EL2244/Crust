import Refine.MoulinMajorityFull.Proof.PartyRefWordsKeyBase
open Common Refine.MoulinMajorityFull.Words Rust MoulinMajority.Approvals
open moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signer.values
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

theorem approve_ref {p q} (h : SIs p q) (hd : DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max) {d ctx m d' rep c : Bytes} {x : MoulinMajority.Approvals.Report} {k : signer.values.GroupKey}
    {kept : signer.values.Kept} {msg : signer.values.Message} (hk : KeyOf d k d' rep x c) (hkept : KeptOf d' x kept)
    (hm : ctx.length ≤ 255 ∧ bytes msg.val = formatted ctx m) {y} (hy : Words.approve X.toTables q d ctx m = .ok y) :
    Signer.approve p k kept msg ⦃ r => wordOf r.1 = y.1 ∧ SIs r.2 y.2 ⦄ := by
  obtain ⟨hst, hgk, hsv⟩ := hk
  obtain ⟨-, htk, -⟩ := storedKey_takes hst
  have hfs : Words.fromStored X.toTables d = some (d', x, rep) := by
    have := storedKey_toOption X.toTables d; rw [hst] at this; exact this.symm
  have hc : ¬ 255 < ctx.length := by omega
  have hhead : ¬ (formatted ctx m).head? = some 255 := by simp [formatted]
  unfold Words.approve at hy
  rw [hfs] at hy
  dsimp only at hy
  rw [if_neg hc, if_neg hhead] at hy
  have hfirst : ∃ t, msg.val = 0#u8 :: t := by
    have e := hm.2
    rcases hv : msg.val with _ | ⟨b, t⟩
    · rw [hv] at e; simp [formatted] at e
    · rw [hv] at e
      simp only [formatted, bytes, List.map_cons, List.cons_append, List.cons.injEq] at e
      exact ⟨t, by rw [← Rust.unbyte_byte b, e.1]; rfl⟩
  obtain ⟨t, ht⟩ := hfirst
  unfold Signer.approve
  simp only [signer.values.Message.as_bytes, core.slice.Slice.first, bind_tc_ok, Code.deref_val]
  rw [ht]
  simp only [List.head?, core.option.Option.Insts.CoreCmpPartialEqOption.eq, key_share.HOLDS]
  simp [core.cmp.impls.PartialEqShared.eq]
  refine spec_bind (hgk.again hsv) fun r hr => ?_
  obtain ⟨k', rfl, hk'⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine spec_bind (holds_spec h hd hek hk'.reported) fun r hr => ?_
  subst hr
  by_cases held : Words.holds X.toTables q rep
  · rw [if_pos held] at hy
    obtain rfl := (Result.ok_injective hy).symm
    simp only [if_pos held, bind_tc_ok]
    refine spec_bind (reported_is_spec hk'.reported htk.1 kept) fun r hr => ?_
    subst hr
    unfold KeptOf at hkept
    simp only [passes, if_pos hkept, bind_tc_ok, signer.values.Reported.impl.name]
    refine spec_bind (enter_spec h _ _ none) fun p' hp' => ?_
    have e1 : Rel.dig k'.reported.name = fix 64 x.name := by rw [Rel.dig, Rust.fixed, hk'.reported.called]
    rw [e1, Code.deref_val, hm.2] at hp'
    exact (spec_ok _).2 ⟨rfl, hp'⟩
  · rw [if_neg held] at hy
    obtain rfl := (Result.ok_injective hy).symm
    simp only [if_neg held, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, h⟩

theorem vouch_ref {p q} (h : SIs p q) (hd : DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max) {rb : Bytes} {rep : signer.values.Report} (hr : bytes rep.val = rb)
    {kept : signer.values.Kept}
    (hkept : ∀ z ∈ ownKeyShare X.toTables q rb, KeptOf z.1.committee (z.1.report X.toTables) kept)
    {y} (hy : Words.vouch X.toTables q rb = .ok y) :
    Signer.vouch p rep kept ⦃ r => wordOf r.1 = y.1 ∧ SIs r.2 y.2 ⦄ := by
  unfold Signer.vouch
  refine spec_bind (own_kept_spec h hd hek _) fun o ho => ?_
  rw [Code.deref_val, hr] at ho
  unfold Words.vouch at hy
  have hk2 := hkept
  generalize ownKeyShare X.toTables q rb = z at ho hy hk2
  cases ho with
  | none =>
    obtain rfl := (Result.ok_injective hy).symm
    exact (spec_ok _).2 ⟨rfl, h⟩
  | @some a b hab =>
    obtain ⟨rep', nm, own⟩ := a
    obtain ⟨rec, w⟩ := b
    obtain ⟨hw, hn, hk⟩ := hab
    dsimp only at hy
    refine spec_bind (Out.same_spec _ _) fun c hc => ?_
    rw [Code.deref_val, Code.deref_val, hw, hr] at hc
    by_cases e : w = rb
    · rw [if_pos (hc.2 e)]
      have hkk := hk2 (rec, w) rfl
      dsimp only at hk hn
      have ek : kept = own := by
        unfold KeptOf at hkk hk; rw [← hk] at hkk
        apply Aeneas.Std.Array.ext
        unfold keptOf at hkk
        exact List.map_injective_iff.2 (fun a b e => Aeneas.Std.Array.ext _ _ (bytes_injective e)) hkk
      subst ek
      simp only [Std.lift, bind_tc_ok, core.slice.SliceArray.as_flattened]
      rw [dif_pos (by simp [Array.to_slice]; scalar_tac)]
      simp only [bind_tc_ok]
      refine spec_bind (Out.same_spec _ _) fun c2 hc2 => ?_
      rw [if_pos (hc2.2 rfl)]
      simp only [participant.Participant.marked, participant.host.Host.marked, bind_tc_ok, h.party.host]
      by_cases m : q.party.host.fault 2 = true
      swap
      · rw [if_neg fun z => m z.2] at hy
        obtain rfl := (Result.ok_injective hy).symm
        rw [if_neg m]
        exact (spec_ok _).2 ⟨rfl, h⟩
      rw [if_pos ⟨e, m⟩] at hy
      obtain rfl := (Result.ok_injective hy).symm
      rw [if_pos m]
      refine spec_bind (holding_spec _) fun msg hmsg => ?_
      rw [Code.deref_val, hr] at hmsg
      simp only [Code.vec_clone, bind_tc_ok]
      refine spec_bind (enter_spec h nm _ (some msg)) fun p' hp' => ?_
      rw [hn, Code.deref_val, hmsg] at hp'
      exact (spec_ok _).2 ⟨rfl, by simpa [hmsg] using hp'⟩
    · rw [if_neg fun z => e z.1] at hy
      obtain rfl := (Result.ok_injective hy).symm
      have : c = false := by cases c <;> simp_all
      rw [this]
      exact (spec_ok _).2 ⟨rfl, h⟩

theorem resharing_ref {p q} (h : SIs p q) (hd : DiskFits q.party.host)
    (hek : (Host.ek X.toTables q.party.host).length ≤ Usize.max) {d nb d' rep c : Bytes} {x : MoulinMajority.Approvals.Report} {n : ℕ} {k : signer.values.GroupKey}
    (hk : KeyOf d k d' rep x c) {new : Committee} (hnew : bytes new.val = nb ∧ committeeTakes X.toTables nb)
    {old word : Std.Array U8 64#usize} (hw : WordOf d' x nb old word) {runs : U64} (hr : runs.val = n)
    {y} (hy : resharing X.toTables q d nb n = .ok y) :
    Signer.approve_resharing p k old new word runs ⦃ r => wordOf r.1 = y.1 ∧ SIs r.2 y.2 ⦄ := by
  obtain ⟨hst, hgk, hsv⟩ := hk
  obtain ⟨-, htk, -⟩ := storedKey_takes hst
  have hfs : Words.fromStored X.toTables d = some (d', x, rep) := by
    have := storedKey_toOption X.toTables d; rw [hst] at this; exact this.symm
  have le : n ≤ Words.top := by rw [← hr]; unfold Words.top; scalar_tac
  have hy0 := hy
  unfold resharing at hy
  rw [hfs] at hy
  dsimp only at hy
  rw [if_neg (not_not.2 ⟨hnew.2, le⟩)] at hy
  unfold Signer.approve_resharing
  refine spec_bind (hgk.again hsv) fun r hr => ?_
  obtain ⟨k', rfl, hk'⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine spec_bind (holds_spec h hd hek hk'.reported) fun r hr => ?_
  subst hr
  by_cases held : Words.holds X.toTables q rep
  · rw [if_neg (not_not.2 held)] at hy
    simp only [if_pos held, bind_tc_ok]
    refine spec_bind (values_hash_spec _) fun a ha => ?_
    rw [hk'.reported.committee] at ha
    have hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a old = ok false := by
      simp [core.array.equality.PartialEqArray.ne, Code.array_eq, Rust.fixed, ha, hw.1]
    rw [hne, bind_tc_ok]
    simp only [Bool.false_eq_true, if_false]
    refine spec_bind (may_move_spec hk' htk.1 (by rw [hnew.1]; exact hnew.2.1) word) fun r hr => ?_
    subst hr
    rw [hnew.1]
    by_cases may : mayReshare d' nb
    · rw [if_neg (not_not.2 may)] at hy
      simp only [if_pos may, passes, if_pos hw.2, bind_tc_ok]
      by_cases z : runs = 0#u64
      · have : n = 0 := by rw [← hr, z]; rfl
        rw [if_pos this] at hy
        obtain rfl := (Result.ok_injective hy).symm
        simp only [if_pos z]
        exact (spec_ok _).2 ⟨rfl, h⟩
      · have nz : n ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [hr, e]; rfl))
        rw [resharing_reshare hfs hnew.2 le held may] at hy0
        simp only [if_neg z]
        simp only [signer.values.Reported.impl.name, Committee.as_bytes, key_share.Committee.bytes, bind_tc_ok]
        unfold Participant.approve_resharing
        simp only [bind_assoc_eq]
        refine spec_bind (approvals_reshare_spec h.party.approvals _ _ _) fun r hr => ?_
        obtain ⟨b1, a'⟩ := r
        obtain ⟨hb, ha'⟩ := hr
        have e1 : Rust.fixed 64 k'.reported.name.val = fix 64 x.name := by rw [Rust.fixed, hk'.reported.called]
        rw [e1, Code.deref_val, hnew.1, hr] at hb ha'
        unfold Words.after at hy0
        replace hy0 := (Result.ok_injective hy0)
        dsimp only at hb ha'
        refine spec_bind (Pₘ := fun r => r = (b1, { p.participant with resharings := a' })) ((spec_ok _).2 rfl) fun r e => ?_
        subst e
        have hs : SIs { p with participant := { p.participant with resharings := a' } } y.2 := by
          rw [← hy0]; exact { h with party := { h.party with approvals := ha' } }
        cases b1
        · exact (spec_ok _).2 ⟨by rw [← hy0]; simp [wordOf, ← hb], hs⟩
        · exact (spec_ok _).2 ⟨by rw [← hy0]; simp [wordOf, ← hb], hs⟩
    · rw [if_pos may] at hy
      obtain rfl := (Result.ok_injective hy).symm
      simp only [if_neg may, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
      exact (spec_ok _).2 ⟨rfl, h⟩
  · rw [if_pos held] at hy
    obtain rfl := (Result.ok_injective hy).symm
    simp only [if_neg held, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, h⟩

theorem joining_ref {p q} (h : SIs p q) {d nb d' rep c : Bytes} {x : MoulinMajority.Approvals.Report} {n : ℕ} {k : signer.values.GroupKey}
    (hk : KeyOf d k d' rep x c) {new : Committee} (hnew : bytes new.val = nb ∧ committeeTakes X.toTables nb)
    {old word : Std.Array U8 64#usize} (hw : WordOf d' x nb old word) {runs : U64} (hr : runs.val = n)
    {y} (hy : Words.joining X.toTables q d nb n = .ok y) :
    Signer.approve_joining p k old new word runs ⦃ r => wordOf r.1 = y.1 ∧ SIs r.2 y.2 ⦄ := by
  obtain ⟨hst, hgk, hsv⟩ := hk
  obtain ⟨-, htk, -⟩ := storedKey_takes hst
  have hfs : Words.fromStored X.toTables d = some (d', x, rep) := by
    have := storedKey_toOption X.toTables d; rw [hst] at this; exact this.symm
  have le : n ≤ Words.top := by rw [← hr]; unfold Words.top; scalar_tac
  have hy0 := hy
  unfold Words.joining at hy
  rw [hfs] at hy
  dsimp only at hy
  rw [if_neg (not_not.2 ⟨hnew.2, le⟩)] at hy
  unfold Signer.approve_joining
  refine spec_bind (hgk.again hsv) fun r hr => ?_
  obtain ⟨k', rfl, hk'⟩ := hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
    signer.values.GroupKey.Insts.CoreOpsDerefDerefReported.deref]
  refine spec_bind (values_hash_spec _) fun a ha => ?_
  rw [hk'.reported.committee] at ha
  have hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a old = ok false := by
    simp [core.array.equality.PartialEqArray.ne, Code.array_eq, Rust.fixed, ha, hw.1]
  rw [hne, bind_tc_ok]
  simp only [Bool.false_eq_true, if_false]
  refine spec_bind (may_move_spec hk' htk.1 (by rw [hnew.1]; exact hnew.2.1) word) fun r hr => ?_
  subst hr
  rw [hnew.1]
  by_cases may : mayReshare d' nb
  · rw [if_neg (not_not.2 may)] at hy
    simp only [if_pos may, passes, if_pos hw.2, bind_tc_ok]
    by_cases z : runs = 0#u64
    · have : n = 0 := by rw [← hr, z]; rfl
      rw [if_pos this] at hy
      obtain rfl := (Result.ok_injective hy).symm
      simp only [if_pos z]
      exact (spec_ok _).2 ⟨rfl, h⟩
    · have nz : n ≠ 0 := fun e => z (UScalar.eq_of_val_eq (by rw [hr, e]; rfl))
      rw [if_neg nz] at hy
      simp only [if_neg z]
      simp only [Committee.as_bytes, key_share.Committee.bytes, bind_tc_ok]
      refine spec_bind (party_join_spec h.party _ _ _ runs (by rw [Code.deref_val, hnew.1]; exact hnew.2.1)) fun r hr => ?_
      obtain ⟨b1, m⟩ := r
      obtain ⟨yes, no⟩ := hr
      simp only [Code.deref_val, hnew.1, hk'.reported.report, hk'.reported.committee] at yes no
      by_cases lk : q.party.host.lacks (fix 64 (committeeHash X.toTables nb)) = true
      · obtain ⟨hadd, hm⟩ := yes lk
        obtain ⟨hb, ha'⟩ := hadd
        rw [Words.joining_join hfs hnew.2 le may lk] at hy0
        unfold Words.after at hy0
        replace hy0 := Result.ok_injective hy0
        dsimp only at hb ha' hm
        rw [hr] at hb ha'
        rw [hm]
        have hs : SIs { p with participant := { p.participant with resharings := m.resharings } } y.2 := by
          rw [← hy0]; exact { h with party := { h.party with approvals := ha' } }
        cases b1
        · try dsimp only
          try simp only [Bool.false_eq_true, if_false]
          refine spec_bind (values_hash_spec new) fun a1 _ => ?_
          simp only [Participant.lacks, host.Host.lacks, bind_tc_ok]
          split <;> exact (spec_ok _).2 ⟨by rw [← hy0]; simp [wordOf, ← hb], hs⟩
        · exact (spec_ok _).2 ⟨by rw [← hy0]; simp [wordOf, ← hb], hs⟩
      · have lk' : q.party.host.lacks (fix 64 (committeeHash X.toTables nb)) = false := by simpa using lk
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (no lk')
        rw [if_pos lk] at hy
        obtain rfl := (Result.ok_injective hy).symm
        try dsimp only
        try simp only [Bool.false_eq_true, if_false]
        refine spec_bind (values_hash_spec new) fun a1 _ => ?_
        simp only [Participant.lacks, host.Host.lacks, bind_tc_ok]
        split <;> exact (spec_ok _).2 ⟨rfl, h⟩
  · rw [if_pos may] at hy
    obtain rfl := (Result.ok_injective hy).symm
    simp only [if_neg may, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (spec_ok _).2 ⟨rfl, h⟩
end RefWords
end Refine.MoulinMajorityFull
