import Refine.MoulinMajorityFull.Proof.PartyRefOnlineOpen
import Refine.MoulinMajorityFull.Proof.PartyRefOnlineSigner
open Common Rust
open moulin_majority_full.signer.party moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.RefOnline
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Classical alloc.collections.btree.map

variable {X : MoulinMajority.Rust.Ext}

theorem online_shape {s : SignerQ batch.Ready Signing} {b : ℕ} {rid tries msg : Bytes} {yw}
    (h : SignerQ.online X.toTables (Parts.ops X) (Parts.run X) s b rid tries msg = .ok yw) :
    yw.2.2 = { s with party := yw.2.2.party } := by
  have k : OkKeeps (fun z : Except EndQ StepQ × ℕ × SignerQ batch.Ready Signing =>
      z.2.2 = { s with party := z.2.2.party }) (SignerQ.online X.toTables (Parts.ops X) (Parts.run X) s b rid tries msg) := by
    unfold SignerQ.online
    split
    · exact okKeeps_pure rfl
    · split
      · exact okKeeps_pure rfl
      · dsimp only
        split
        · exact okKeeps_fail _
        · exact okKeeps_pure rfl
        · refine okKeeps_bind fun y => ?_
          obtain ⟨r, x, m⟩ := y
          rcases x with e | y
          · exact okKeeps_pure rfl
          · exact okKeeps_pure rfl
  exact k _ h

theorem signer_open_online_ref (hs : SoundRef X) (hbg : BeginRef X) (hdr : DropRef X)
    {p : Signer} {s : SignerQ batch.Ready Signing} (h : SI X p s)
    (hsz : p.participant.signings.items.length < Usize.max) (hn : p.participant.waiting.items.length ≤ Usize.max)
    (hb : signer.party.Run) (op : alloc.vec.Vec U8) (hl : (bytes op.val).length < 2 ^ 61) {y}
    (hq : s.openOnline X.toTables (Parts.ops X) (Parts.run X) ((hb.1 : U64).val, Rel.num hb.2) (bytes op.val) = .ok y) :
    Signer.open_signing p hb op ⦃ z => startedShown z.1 = y.1 ∧ SI X z.2 y.2 ⦄ := by
  obtain ⟨i, r⟩ := hb
  unfold Signer.open_signing
  step with hs p.participant s.party h.party as ⟨r, m, hr1, hr2, hmi⟩
  unfold SignerQ.openOnline at hq
  rcases hsq : s.party.sound with ⟨e, m'⟩
  rw [hsq] at hq hr1 hmi
  cases e with
  | error e' =>
    have hr : r = .Err .Source := by
      rcases hr2 with rfl | rfl
      · exact absurd (hr1.1 rfl) (by simp)
      · rfl
    subst hr
    simp only [pure] at hq
    cases Result.ok_injective hq
    simp only [online_branch_err, bind_tc_ok]
    refine spec_bind (online_from_end .Source) fun out ⟨v, hv⟩ => ?_
    subst hv
    exact (spec_ok _).2 ⟨rfl, { h with party := hmi }⟩
  | ok u =>
    cases u
    obtain rfl : r = .Ok () := hr1.2 rfl
    have hm' : m' = s.party ∧ s.party.host.sound = true := by
      unfold PartyQ.sound at hsq; split at hsq
      · cases hsq; exact ⟨rfl, ‹_›⟩
      · cases hsq
    obtain ⟨rfl, hsnd⟩ := hm'
    simp only [online_branch_ok, bind_tc_ok]
    simp only at hq
    have h' : SI X { p with participant := m } s := { h with party := hmi }
    step with signer_asked_ref h' (i, r) op hl as ⟨o, ho⟩
    split at hq
    · rename_i _ _ b rid tries message heq1 heq2
      have hask : askedOf (bytes op.val) = some (rid, message) := by simp [askedOf, heq2]
      have ho1 : s.own ((i : U64).val, Rel.num r) = some b := heq1
      have hi : i = p.number := (signer_own_val h i r).2 (by simp [ho1])
      have hbr : b = Rel.num r := by
        unfold SignerQ.own at ho1; rw [if_pos (by rw [← h.number, hi])] at ho1; exact (Option.some.inj ho1).symm
      subst hbr
      rw [ho1, Option.bind_some, hask, Option.bind_some] at ho
      split at hq
      · rename_i rb hrb
        rw [hrb, Option.bind_some] at ho
        by_cases hrid : (Parts.ops X).sid rb = rid
        · rw [if_pos hrid] at ho
          obtain ⟨⟨rec, msgSl⟩, rfl⟩ : ∃ x, o = some x := by cases o <;> simp_all
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
          obtain ⟨hrec, hmsg⟩ := ho
          simp only [online_ok_or_some, online_branch_ok, bind_tc_ok]
          step with approval_spec rec msgSl as ⟨a, ha⟩
          step with Rel.MapIs.contains_key Rel.dig_cmp h.messages a as ⟨bb, hbb⟩
          rw [ha, hrec, hmsg] at hbb
          by_cases c : bb = true
          · rw [if_pos c]
            rw [if_pos ⟨hrid, hbb ▸ c⟩] at hq
            obtain ⟨yw, hyw, hrest⟩ := okKeeps_bind_eq hq
            have hshape := online_shape hyw
            simp only [signer_own, bind_tc_ok, if_pos hi, online_branch_ok]
            have hd : (MoulinMajority.decodeParts (bytes (alloc.vec.Vec.deref op).val)).filter (·.length = 3) = some [rid, tries, message] := by
              simpa [Code.deref_val] using heq2
            have hsz' : m.signings.items.length < Usize.max := by
              rw [MapIs_length hmi.phases h.party.phases]; exact hsz
            have hn' : m.waiting.items.length ≤ Usize.max := by
              rw [MapIs_length hmi.waiting h.party.waiting]; exact hn
            step with party_online_ref hs hbg hdr hmi hsz' hn' hsnd r (alloc.vec.Vec.deref op)
              (by simpa [Code.deref_val] using hl) hd hyw as ⟨r3, m1, hst, hmi1⟩
            obtain ⟨x, rr, sw⟩ := yw
            dsimp only at hshape hst hmi1 hrest
            have hSI : SI X { p with participant := m1 } sw := by
              rw [hshape]; exact { h with party := hmi1 }
            cases r3 with
            | Err e =>
              simp only [StartIs] at hst
              subst hst
              simp only [pure] at hrest
              cases Result.ok_injective hrest
              simp only [online_branch_err, bind_tc_ok]
              refine spec_bind (online_from_end e) fun out ⟨v, hv⟩ => ?_
              subst hv
              exact (spec_ok _).2 ⟨rfl, hSI⟩
            | Ok val1 =>
              obtain ⟨run, st⟩ := val1
              simp only [StartIs] at hst
              obtain ⟨hrr, rfl⟩ := hst
              subst hrr
              simp only [online_branch_ok, bind_tc_ok]
              cases st with
              | Send msg1 =>
                simp only [stepOf, pure] at hrest
                cases Result.ok_injective hrest
                refine (spec_ok _).2 ⟨?_, hSI⟩
                simp only [startedShown]
                rw [hshape]
                show _ = Shown.started (some (s.number, Rel.num run)) _
                rw [← h.number]
              | _ => simp [stepOf] at hrest
          · rw [if_neg c]
            rw [if_neg (fun hc => c (hbb ▸ hc.2))] at hq
            simp only [pure] at hq; cases Result.ok_injective hq
            exact (spec_ok _).2 ⟨rfl, h'⟩
        · rw [if_neg hrid] at ho
          have : o = none := by cases o <;> simp_all
          subst this
          rw [if_neg (fun hc => hrid hc.1)] at hq
          simp only [pure] at hq; cases Result.ok_injective hq
          simp only [online_ok_or_none, online_branch_err, bind_tc_ok, online_from_same]
          exact (spec_ok _).2 ⟨rfl, h'⟩
      · rename_i hrb
        rw [hrb, Option.bind_none] at ho
        have : o = none := by cases o <;> simp_all
        subst this
        simp only [pure] at hq; cases Result.ok_injective hq
        simp only [online_ok_or_none, online_branch_err, bind_tc_ok, online_from_same]
        exact (spec_ok _).2 ⟨rfl, h'⟩
    · rename_i hnot
      have hR : ((s.own ((i : U64).val, Rel.num r)).bind fun b => (askedOf (bytes op.val)).bind fun a =>
          (s.party.ready b).bind fun rb => if (Parts.ops X).sid rb = a.1 then some ((Parts.ops X).keyShare rb, a.2)
            else none) = none := by
        cases ho1 : s.own ((i : U64).val, Rel.num r) with
        | none => rfl
        | some b =>
          simp only [Option.bind_some]
          cases ha : askedOf (bytes op.val) with
          | none => rfl
          | some a =>
            exfalso
            unfold askedOf at ha
            split at ha
            · rename_i rid t msg hf; exact hnot b rid t msg ho1 hf
            · cases ha
      rw [hR] at ho
      have : o = none := by cases o <;> simp_all
      subst this
      simp only [pure] at hq; cases Result.ok_injective hq
      simp only [online_ok_or_none, online_branch_err, bind_tc_ok, online_from_same]
      exact (spec_ok _).2 ⟨rfl, h'⟩
end Refine.MoulinMajorityFull.RefOnline
