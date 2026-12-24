import Refine.MoulinMajorityFull.Proof.PartyParts
import Refine.MoulinMajorityFull.Proof.ValuesKey
import Rust.MoulinMajorityFull.Funs.SignerParty
open Common Refine.MoulinMajorityFull.Words Rust MoulinMajority.Approvals
open moulin_majority_full.participant moulin_majority_full.signer.party
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical
namespace RefWords
open Refine.MoulinMajorityFull.Code
variable [X : MoulinMajority.Rust.Ext]

abbrev SIs (p : Signer) (q : SignerQ batch.Ready signing.Signing) : Prop :=
  Rel.SignerIs X.toTables (Parts.DutyIs X) (@host.ChainDone.runOn X) p q
def wordOf {α : Type} : core.result.Result α error.Error → Shown
  | .Ok _ => .word true
  | .Err _ => .word false

def KeyOf (d : Bytes) (k : signer.values.GroupKey) (d' rep : Bytes) (x : Report) (c : Bytes) : Prop :=
  storedKey X.toTables d = .ok (d', rep, x, c) ∧ GroupKeyIs X.toTables k d' rep x c ∧ Serves X.toTables c
def KeptOf (d' : Bytes) (x : Report) (kept : signer.values.Kept) : Prop :=
  keptOf kept = [X.hashed "cohort" [d'], trOf X.toTables x, MoulinMajority.Approvals.titleOf d']
def WordOf (d' : Bytes) (x : Report) (nb : Bytes) (old word : Std.Array U8 64#usize) : Prop :=
  bytes old.val = X.hashed "cohort" [d'] ∧
       bytes word.val = X.hashed "word" [MoulinMajority.Approvals.titleOf d', X.hashed "cohort" [d'], X.hashed "cohort" [nb], trOf X.toTables x]

omit X in
theorem own_pair_ne (p : Signer) : Pair.Insts.CoreCmpPartialEqPair.ne (core.cmp.PartialEqShared
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
      (core.cmp.PartialEqShared signer.values.Title.Insts.CoreCmpPartialEqTitle) (p.committee, p.title) (p.committee, p.title) =
      ok false := by
  simp [Pair.Insts.CoreCmpPartialEqPair.ne, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    signer.values.Title.Insts.CoreCmpPartialEqTitle.eq, core.array.equality.PartialEqArray.ne, Code.array_eq]

theorem approveKey_ref {p q} (h : SIs p q) {y} (hy : Words.approveKey X.toTables q = .ok y) :
    Signer.approve_key_generation p p.committee p.title ⦃ r => wordOf r.1 = y.1 ∧ SIs r.2 y.2 ⦄ := by
  unfold Signer.approve_key_generation Participant.approve_key_generation
  rw [own_pair_ne, bind_tc_ok]
  simp only [Bool.false_eq_true, if_false, bind_assoc_eq]
  refine spec_bind (committee_hash_spec _) fun a ha => ?_
  simp only [host.Host.lacks, bind_tc_ok]
  have hl : Host.lacks p.participant.host (_root_.Rust.fixed 64 a.val) =
      q.party.host.lacks (fix 64 (committeeHash X.toTables q.party.committee)) := by
    rw [h.party.host, _root_.Rust.fixed, ha, h.party.committee]; rfl
  unfold Words.approveKey at hy
  rw [hl]
  by_cases hc : q.party.host.lacks (fix 64 (committeeHash X.toTables q.party.committee)) = true
  · rw [if_pos hc] at hy ⊢
    by_cases hk : q.party.keyGens < Words.top ∧ q.keyGens < Words.top
    · rw [if_pos hk] at hy
      obtain rfl := (Result.ok_injective hy).symm
      have k1 := h.party.keyGens
      have k2 := h.keyGens
      obtain ⟨t1, t2⟩ := hk
      simp only [Words.top] at t1 t2
      step as ⟨i, hi⟩
      simp only [if_true]
      step as ⟨j, hj⟩
      exact ⟨rfl, { h with party := { h.party with keyGens := by simp only [hi, k1] }, keyGens := by simp only [hj, k2] }⟩
    · rw [if_neg hk] at hy; exact absurd hy Aeneas.Std.fail_not_ok
  · rw [if_neg hc] at hy ⊢
    obtain rfl := (Result.ok_injective hy).symm
    simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩

end RefWords
end Refine.MoulinMajorityFull
