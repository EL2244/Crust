import Refine.MoulinMajorityFull.Proof.PartyBoundsAll
import Refine.MoulinMajorityFull.Proof.PartyCounted
import Refine.MoulinMajorityFull.Proof.PartyParts
import Refine.MoulinMajorityFull.Proof.SignerProgram
import Refine.MoulinMajorityFull.Proof.Values
/-! # The relation of the translated Signer and its model -/
open Common Refine.MoulinMajorityFull.SignerProgram Rust
open MoulinMajority moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical

/-- The translated Signer p holds the model's state q at the table g, and q meets the three invariants Takes, Bounded and
Counted. -/
def partyR (E : Tables → Rust.Ext) (g : Tables) (p : Signer) (q : SignerQ batch.Ready Signing) :
    Prop :=
  Rel.SignerIs g (Parts.DutyIs (E g)) (@host.ChainDone.runOn (E g)) p q ∧ q.Takes g ∧ q.party.Bounded ∧
    q.Counted

namespace RefTop
open Aeneas.Std.WP

theorem vec_ok {b : Bytes} (h : b.length ≤ Usize.max) : ∃ v, vec b = ok v ∧ bytes v.val = b :=
  ⟨alloc.vec.Vec.from (unbytes b) (by simpa [unbytes] using h), by rw [vec, dif_pos h],
    by simp only [alloc.vec.Vec.from_val, bytes_unbytes]⟩
theorem sliceOf_ok {b : Bytes} (h : b.length ≤ Usize.max) : ∃ s, sliceOf b = ok s ∧ bytes s.val = b := by
  obtain ⟨v, e, hv⟩ := vec_ok h
  exact ⟨v.deref, by rw [sliceOf, e, bind_tc_ok], by rw [show (alloc.vec.Vec.deref v).val = v.val by simp [alloc.vec.Vec.deref]]; exact hv⟩
theorem u64Of_ok {n : ℕ} (h : n < 2 ^ 64) : ∃ u : U64, u64Of n = ok u ∧ u.val = n :=
  ⟨⟨BitVec.ofNat 64 n⟩, by rw [u64Of, dif_pos h],
    show (BitVec.ofNat 64 n).toNat = n by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h⟩
theorem mapIs_empty {K V K' V' A : Type} (o : LinearOrder K) (key : K → K') (R : V → V' → Prop) :
    Rel.MapIs o key R (⟨[]⟩ : alloc.collections.btree.map.BTreeMap K V A) (fun _ => none) :=
  ⟨List.Pairwise.nil, fun _ => .none, fun _ _ => rfl⟩

theorem party_on_spec [X : Rust.Ext] (host : participant.host.Host) (b : Slice U8) (hb : CommitteeFits (bytes b.val)) :
    Participant.on host b ⦃ m => ∃ mm, m = some mm ∧ mm.host = host ∧ mm.committee.val = b.val ∧
      mm.key_generations.val = 0 ∧ mm.messages = ⟨[]⟩ ∧ mm.signings = ⟨[]⟩ ∧ ApprovalsIs X.toTables mm.resharings {} ∧
      mm.waiting = ⟨[]⟩ ∧ mm.ready = ⟨[]⟩ ∧ mm.started.val = 0 ⦄ := by
  unfold Participant.on
  refine spec_bind (committee_read_spec b) fun o ho => ?_
  rw [if_pos hb, Option.map_eq_some_iff] at ho
  obtain ⟨r, rfl, hr⟩ := ho
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
    alloc.collections.btree.map.BTreeMapKVGlobal.new]
  refine spec_bind (approvals_default X.toTables) fun a ha => (spec_ok _).2 ⟨_, rfl, rfl, hr, rfl, rfl, rfl, ha, rfl, rfl, rfl⟩

theorem signer_on_spec [X : Rust.Ext] (m : Participant) (r : signer.values.Committee) (hr : CommitteeFits (bytes r.val))
    (c : U64) : (do let s ← Signer.on m 0#u64 r; Signer.counting_from s c) ⦃ s =>
      (∃ h', host.Host.count_from m.host c = ok h' ∧ s.participant = { m with host := h' }) ∧ s.number.val = 0 ∧
      bytes s.committee.val = X.hashed "cohort" [bytes r.val] ∧ bytes s.title.val = Approvals.titleOf (bytes r.val) ∧
      s.key_generations.val = 0 ∧ s.messages = ⟨[]⟩ ⦄ := by
  obtain ⟨a, ea, ha⟩ := spec_imp_exists (values_hash_spec r)
  obtain ⟨t, et, ht⟩ := spec_imp_exists (values_title_spec hr)
  obtain ⟨h', eh⟩ : ∃ h', host.Host.count_from m.host c = ok h' := ⟨_, rfl⟩
  simp only [Signer.on, ea, et, alloc.collections.btree.map.BTreeMapKVGlobal.new, bind_tc_ok,
    Signer.counting_from, Participant.count_from, eh, spec_ok]
  exact ⟨⟨h', rfl, rfl⟩, rfl, ha, ht, rfl, trivial⟩

variable (E : Tables → Rust.Ext)

theorem disk_eq {G : Setup} {g : Tables} {p : Signer} {q : SignerQ batch.Ready Signing}
    (h : partyR E g p q) : (signerProgram (G := G) E).disk g p = (partyQ (G := G) (qParts E)).disk g q := by
  show Host.files p.participant.host = q.party.host.files
  rw [h.1.party.host]

theorem enter_tie {g : Tables} {p : Signer} {q : SignerQ batch.Ready Signing} (h : partyR E g p q)
    (box : Box) :
    partyR E g { p with participant := { p.participant with host := (Host.enter p.participant.host box : Host) } }
      { q with party := { q.party with host := q.party.host.enter box } } := by
  obtain ⟨⟨⟨hh, hr, hk, hm, hw, ha, hwa, hre, hs⟩, hn, hro, ht, hkg, hms⟩, hT, hB, hC⟩ := h
  exact ⟨⟨⟨by simp only [hh]; rfl, hr, hk, hm, hw, ha, hwa, hre, hs⟩, hn, hro, ht, hkg, hms⟩, hT, hB, hC⟩

theorem start_ref (hE : ∀ g, (E g).toTables = g) (g : Tables) (seed hedge roster : Bytes) (c : ℕ) (box : Box)
    (q : Option (SignerQ batch.Ready Signing)) (hq : SignerQ.first g seed hedge roster c box = .ok q) :
    ∃ p, start (X := E g) seed hedge roster c box = .ok p ∧ (p = none ↔ q = none) ∧
      ∀ a b, p = some a → q = some b → partyR E g a b := by
  have hT := hE g
  unfold SignerQ.first at hq
  unfold start
  by_cases hc : c < 2 ^ 64
  swap
  · rw [if_pos hc] at hq
    cases Result.ok_injective hq
    exact ⟨none, by rw [if_pos hc], ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ h => by cases h⟩
  rw [if_neg (not_not.2 hc)] at hq
  rw [if_neg (not_not.2 hc)]
  by_cases hlen : roster.length ≤ Usize.max
  swap
  · rw [if_pos hlen] at hq; exact absurd hq Aeneas.Std.fail_not_ok
  rw [if_neg (not_not.2 hlen)] at hq
  obtain ⟨rs, ers, hrs⟩ := sliceOf_ok hlen
  rw [ers, bind_tc_ok]
  obtain ⟨made, emade, hmade⟩ := spec_imp_exists (committee_from_bytes_spec (X := E g) rs)
  rw [emade, bind_tc_ok]
  rw [hrs, hT] at hmade
  by_cases ht : Words.committeeTakes g roster
  swap
  · rw [if_pos ht] at hq
    cases Result.ok_injective hq
    rw [if_neg ht] at hmade
    cases made with
    | Ok r => simp [okAs] at hmade
    | Err e => exact ⟨none, rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ _ h => by cases h⟩
  rw [if_neg (not_not.2 ht)] at hq
  rw [if_pos ht] at hmade
  cases made with
  | Err e => simp [okAs] at hmade
  | Ok r =>
    simp only [okAs, Except.ok.injEq] at hmade
    by_cases hl : seed.length = 64 ∧ hedge.length = 64
    swap
    · rw [if_neg hl] at hq; exact absurd hq Aeneas.Std.fail_not_ok
    rw [if_pos hl] at hq
    cases Result.ok_injective hq
    obtain ⟨rb, erb, hrb⟩ := spec_imp_exists (committee_as_bytes_spec r)
    have hfit : CommitteeFits (bytes r.val) := by rw [hmade, hrs]; exact ht.1
    have hfitb : CommitteeFits (bytes rb.val) := by rw [hrb]; exact hfit
    obtain ⟨mo, emo, mm, emm, hh, hr, hk, hm, hw, ha, hwa, hre, hs⟩ :=
      spec_imp_exists (party_on_spec (X := E g) (hostOf seed hedge c box) rb hfitb)
    subst emm
    obtain ⟨u, eu, hu⟩ := u64Of_ok hc
    obtain ⟨s, es, ⟨h', eh', hsm⟩, hn, hro, hti, hkg, hmsg⟩ := spec_imp_exists (signer_on_spec (X := E g) mm r hfit u)
    obtain ⟨s0, e0, e1⟩ := okKeeps_bind_eq es
    refine ⟨some s, ?_, ⟨fun h => (by cases h), fun h => (by cases h)⟩, fun a b ha' hb' => ?_⟩
    · simp only [hl, and_self, ite_true, erb, bind_tc_ok, emo, e0, eu, e1]
    · cases ha'; cases hb'
      have hcalls : h' = hostOf seed hedge c box := by
        rw [hh] at eh'
        have e2 : host.Host.count_from (hostOf seed hedge c box) u = ok (hostOf seed hedge c box) := by
          simp only [host.Host.count_from, hostOf, hu]
        rw [e2] at eh'
        exact (Result.ok_injective eh').symm
      have hnone : (fun d : Dig => if (fun _ : Dig => false) d = true then some () else none) = fun _ => none := by
        funext d; simp
      refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hn, ?_, by rw [hti, hmade, hrs]; rfl, hkg, ?_⟩, ⟨ht, ?_, ?_⟩,
        bounded_fresh _ _ _, le_refl _, ⟨∅, le_refl _, fun _ e => by simp [SignerQ.fresh] at e⟩,
        ⟨∅, le_refl _, fun _ e => by simp [SignerQ.fresh] at e⟩⟩
      · rw [hsm]; exact hcalls
      · rw [hsm]; show bytes mm.committee.val = roster; rw [hr, hrb, hmade, hrs]
      · rw [hsm]; exact hk
      · rw [hsm, hm]; show Rel.MapIs _ _ _ _ (fun d : Dig => if (fun _ : Dig => false) d = true then some () else none)
        rw [hnone]; exact mapIs_empty _ _ _
      · rw [hsm, hw]; exact mapIs_empty _ _ _
      · rw [hsm]; rw [hT] at ha; exact ha
      · rw [hsm, hwa]; exact mapIs_empty _ _ _
      · rw [hsm, hre]; exact mapIs_empty _ _ _
      · rw [hsm]; exact hs
      · show Rust.fixed 64 s.committee.val = g.hashOf "cohort" [roster]
        rw [Rust.fixed, hro, hT, hmade, hrs]; exact fix_ofFn _
      · rw [hmsg]; exact mapIs_empty _ _ _
      · exact fun _ _ he => by simp [SignerQ.fresh] at he
      · exact fun _ _ he => by simp [SignerQ.fresh] at he

/-- Each host key of the tables' KEM fits a vector. -/
def partyGood (g : Tables) : Prop := ∀ s, (g.K.gen s).1.length ≤ Usize.max

end RefTop

end Refine.MoulinMajorityFull
