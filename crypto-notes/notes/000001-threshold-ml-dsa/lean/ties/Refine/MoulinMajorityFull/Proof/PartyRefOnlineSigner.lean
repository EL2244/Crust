import Refine.MoulinMajorityFull.Proof.PartyRefMaps
import Refine.MoulinMajorityFull.Proof.PartyRefOnline
import Rust.MoulinMajorityFull.Funs.SignerParty
open Common _root_.Rust MoulinMajority
open moulin_majority_full.participant moulin_majority_full.signer.party moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical alloc.collections.btree.map

def askedOf (o : Bytes) : Option (Bytes × Bytes) :=
  match (decodeParts o).filter (·.length = 3) with
  | some [rid, _, msg] => some (rid, msg)
  | _ => none

variable {X : MoulinMajority.Rust.Ext}

theorem online_from_end {T : Type} (e : End) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
      error.Error.Insts.CoreConvertFromEnd (.Err e) ⦃ out => ∃ v, out = .Err v ⦄ := by
  have : ∃ v, error.Error.Insts.CoreConvertFromEnd.from e = ok v := by
    cases e with
    | Failed t => cases t <;> exact ⟨_, rfl⟩
    | _ => exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := this
  exact spec_mono (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual_Err.spec T _ e v hv)
    fun out h => ⟨v, h⟩
theorem online_from_same {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
theorem approval_spec (rec : Std.Array U8 64#usize) (m : Slice U8) :
    approval rec m ⦃ a => Rel.dig a = SignerQ.approval X.toTables (Rel.dig rec) (bytes m.val) ⦄ := by
  unfold approval
  simp only [Aeneas.Std.lift, bind_tc_ok]
  refine spec_mono (hash_spec (spells_toStr "approval" (by decide +kernel)) _) fun a hap => ?_
  rw [hap, Rel.dig]
  show Rust.fixed (64#usize : Usize).val (arr 64#usize _).val = _
  erw [fixed_arr]
  show X.hashOf "approval" _ = X.toTables.hashOf "approval" [List.ofFn (Rel.dig rec), bytes m.val]
  rw [Rel.dig, ofFn_fixed 64 rec.val (by simp)]
  congr 1
  simp [parts, Array.make]

theorem party_batch_spec {p : Participant} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    (h : MI X p q) (r : participant.Run) (rid : Slice U8) :
    Participant.batch p r rid ⦃ o => o = (q.ready (Rel.num r)).bind fun rb =>
      if rb.base.rid.val = rid.val then some rb else none ⦄ := by
  unfold Participant.batch
  refine spec_bind (Rel.MapIs.get Rel.run_cmp h.ready r) fun o ho => ?_
  generalize q.ready (Rel.num r) = qr at ho ⊢
  cases ho with
  | none => simp only [Code.branch_none, bind_tc_ok, Code.from_residual_eq]; exact (spec_ok _).2 rfl
  | @some a b e =>
    subst e
    simp only [Code.branch_some, bind_tc_ok]
    refine spec_bind (Array.Insts.CoreCmpPartialEqShared0Slice.eq_spec core.cmp.PartialEqU8 (fun _ _ => rfl) a.base.rid rid)
      fun bb hbb => ?_
    subst hbb
    split <;> exact (spec_ok _).2 (by simp_all)

theorem party_asked_ref {p : Participant} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    (h : MI X p q) (r : participant.Run) (req : Slice U8) (hl : (bytes req.val).length < 2 ^ 61) :
    Participant.asked p r req ⦃ o => o.map (fun x => (Rel.dig x.1, bytes x.2.val)) =
      (askedOf (bytes req.val)).bind fun a => (q.ready (Rel.num r)).bind fun rb =>
        if (Parts.ops X).sid rb = a.1 then some ((Parts.ops X).keyShare rb, a.2) else none ⦄ := by
  unfold Participant.asked
  refine spec_bind (spans_spec req 3#usize) fun o ho => ?_
  have hg := Decodes.game ho hl
  cases o with
  | none =>
    simp only [Code.branch_none, bind_tc_ok, Code.from_residual_eq]
    refine (spec_ok _).2 ?_
    simp only [Option.map_none]
    unfold askedOf
    split
    · next rid x msg e =>
      exfalso
      revert e; cases hd : decodeParts (bytes req.val) with
      | none => simp [Option.filter]
      | some ps => intro e; have := hg ps hd; simp [Option.filter] at e; exact this e.1
    · rfl
  | some l =>
    obtain ⟨ps, hps, hlen, hparts⟩ := hg
    simp only [Code.branch_some, bind_tc_ok]
    obtain ⟨a0, a1, a2, rfl⟩ : ∃ a0 a1 a2, ps = [a0, a1, a2] := by
      match ps, hlen with | [a0, a1, a2], _ => exact ⟨_, _, _, rfl⟩
    have hask : askedOf (bytes req.val) = some (a0, a2) := by simp [askedOf, hps, Option.filter]
    rw [hask]
    simp only [Option.bind_some]
    refine Code.vec_part_bind hparts 0#usize (by simp) fun ridS hrid => ?_
    refine Code.vec_part_bind hparts 2#usize (by simp) fun msgS hmsg => ?_
    replace hrid : bytes ridS.val = a0 := by simpa using hrid
    replace hmsg : bytes msgS.val = a2 := by simpa using hmsg
    refine spec_bind (party_batch_spec h r ridS) fun o1 ho1 => ?_
    subst ho1
    cases q.ready (Rel.num r) with
    | none => simp only [Option.bind_none, Code.branch_none, bind_tc_ok, Code.from_residual_eq]; exact (spec_ok _).2 rfl
    | some rb =>
      have hiff : (Parts.ops X).sid rb = a0 ↔ rb.base.rid.val = ridS.val := by
        show bytes rb.base.rid.val = a0 ↔ _; rw [← hrid]; exact bytes_inj
      simp only [Option.bind_some]
      by_cases c : rb.base.rid.val = ridS.val
      · rw [if_pos c, if_pos (hiff.2 c)]
        simp only [Code.branch_some, bind_tc_ok]
        exact (spec_ok _).2 (by simp [Rel.dig, Parts.ops, hmsg])
      · rw [if_neg c, if_neg (mt hiff.1 c)]
        simp only [Code.branch_none, bind_tc_ok, Code.from_residual_eq]
        exact (spec_ok _).2 rfl

theorem signer_own (p : Signer) (i : U64) (r : participant.Run) :
    Signer.own p (i, r) = ok (if i = p.number then .Ok r else .Err .NoSuchRun) := by
  unfold Signer.own
  show (if i = p.number then ok (core.result.Result.Ok r) else ok (core.result.Result.Err error.Error.NoSuchRun)) = _
  split <;> rfl

theorem signer_own_val {p : Signer} {s : SignerQ batch.Ready Signing} (h : SI X p s) (i : U64)
    (r : participant.Run) : (i = p.number) ↔ (s.own (i.val, Rel.num r)).isSome := by
  unfold SignerQ.own
  rw [← h.number]
  constructor
  · rintro rfl; simp
  · intro e; split at e
    · exact UScalar.eq_of_val_eq ‹_›
    · simp at e

theorem result_ok_spec {α ε : Type} (r : core.result.Result α ε) :
    core.result.Result.ok r = ok (match r with | .Ok x => some x | .Err _ => none) := by
  cases r <;> rfl

theorem signer_asked_ref {p : Signer} {s : SignerQ batch.Ready Signing} (h : SI X p s)
    (hb : signer.party.Run) (op : alloc.vec.Vec U8) (hl : (bytes op.val).length < 2 ^ 61) :
    Signer.asked p hb op ⦃ o => o.map (fun x => (Rel.dig x.1, bytes x.2.val)) =
      (s.own ((hb.1 : U64).val, Rel.num hb.2)).bind fun b => (askedOf (bytes op.val)).bind fun a =>
        (s.party.ready b).bind fun rb => if (Parts.ops X).sid rb = a.1 then some ((Parts.ops X).keyShare rb, a.2) else none ⦄ := by
  obtain ⟨i, r⟩ := hb
  unfold Signer.asked
  rw [signer_own, bind_tc_ok]
  have hown := signer_own_val h i r
  by_cases c : i = p.number
  · simp only [if_pos c, bind_tc_ok, result_ok_spec, Code.branch_some]
    have e : s.own (i.val, Rel.num r) = some (Rel.num r) := by
      unfold SignerQ.own; rw [if_pos (by rw [← h.number, c])]
    rw [e, Option.bind_some]
    refine spec_mono (party_asked_ref h.party r _ (by simpa [Code.deref_val] using hl)) fun o ho => ?_
    simpa [Code.deref_val] using ho
  · simp only [if_neg c, bind_tc_ok, result_ok_spec, Code.branch_none, Code.from_residual_eq]
    have e : s.own (i.val, Rel.num r) = none := by
      cases hh : s.own (i.val, Rel.num r) with
      | none => rfl
      | some _ => exact absurd (hown.2 (by simp [hh])) c
    exact (spec_ok _).2 (by simp [e])

end Refine.MoulinMajorityFull.RefOnline
