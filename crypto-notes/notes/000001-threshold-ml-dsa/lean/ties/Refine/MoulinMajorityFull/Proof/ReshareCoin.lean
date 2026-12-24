import Refine.MoulinMajorityFull.Proof.CheckCut
import Refine.MoulinMajorityFull.Proof.CheckPlan
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Class
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkSendWait
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.ReplayForm
import Refine.MoulinMajorityFull.Proof.ReshareListBridge
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
open Common MoulinMajority
open moulin_majority_full.link.received
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games Moulin.Proof moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem landed_one_listed {H H'' : Here G} {y : Landing G} {fs : alloc.vec.Vec wire.Field} {ld : Received}
    (hO : SendOut fs ld H'' y) (hf : HeadFrame H H'' false y) (htr : H.l.attempts = 0) {f : MoulinMajority.Field G}
    (hfl : H.l.task.rounds.getD H.l.n [] = [f]) (hnd : (f.senders H.l.task).Nodup)
    (hl : (∃ z, f = .list z) ∨ ∃ w a b z m, f = .echo w a b z m) :
    ∃ kept common private', LandedIs ld H.l.task H.l.n kept [f] common private' ∧ CommonFits H.l.task [f] common ∧
      ld.fields = fs ∧ ∀ k (hk : k < (f.senders H.l.task).length), y.lst ((f.senders H.l.task)[k]) =
        MoulinMajority.unpack (f.entry H.l.task (f.senders H.l.task)[k])
          (pieceAt (fieldForms (·.common H.l.task) [f] 0) k (bytesOf (·.common H.l.task) [f] 0 common)) := by
  obtain ⟨kept, common, private', hL, hfs, -, hcut⟩ := hO
  have hn : y.n = H.l.n := hf.n
  have ht : H''.l.task = H.l.task := hf.t
  have htr'' : ({ H''.l with n := y.n } : Link G).attempts = 0 := by
    show H''.l.attempts = 0; rw [hf.attempts, htr]
  have hF : ({ H''.l with n := y.n } : Link G).fields = [f] := by
    rw [Coordinator.Again.fields_of htr'']
    show H''.l.task.rounds.getD y.n [] = [f]
    rw [ht, hn, hfl]
  rw [hF, ht, hn] at hL
  have hc : f.common H.l.task = (f.senders H.l.task).map fun j => (f.entry H.l.task j, 0) := common_listed hl
  have hs : ∀ s φ, f ≠ .sum s φ := by
    rintro s φ rfl
    rcases hl with ⟨z, h⟩ | ⟨w, a, b, z, m, h⟩ <;> cases h
  have e1 := (Check.cut_one hF hcut).2
  have hfit : CommonFits H.l.task [f] common := by
    unfold CommonFits formsOf
    simpa [ht] using e1
  refine ⟨kept, common, private', hL, hfit, hfs, fun k hk => ?_⟩
  obtain ⟨w, a, c, hr⟩ := hf.common
  have hlst : y.lst = y.r.list := hf.list rfl
  have e2 := Check.list_one (l' := H''.l) hF hcut (by simpa [ht] using hnd) (by simpa [ht] using hc) hs rfl w a c k
    (by simpa [ht] using hk)
  simp only [ht] at e2
  rw [hlst, hr, e2]
  congr 1
  rw [pieceAt_bytesOf _ _ _ (by simp) _ (by simp [fieldForms, hc, hk])]
  simp [formsOf]

omit X in
theorem AtZero.congr {F K : Type} {I : field.Scalar F} {R : F → K → Prop} {ld : Received} {i k : Usize}
    {side : quorum.Side} {n : ℕ} {z z' : ℕ → K} {ok ok' : Prop} (h : AtZero I R ld i side k n z ok)
    (hz : ∀ g < n, z g = z' g) (hok : ok ↔ ok') : AtZero I R ld i side k n z' ok' :=
  spec_mono h fun _ ⟨ht, hb⟩ => ⟨ht.congr hz, hb.trans hok⟩

omit X in
theorem length_le_128 (hG : G.Ok) {ls : List (Party G)} (hls : ls.Nodup) (hx : Set.InjOn G.point {j | j ∈ ls}) :
    ls.length ≤ 128 := by
  have hn : (ls.map G.point).Nodup := hls.map_on fun a ha b hb e => hx ha hb e
  have hsub : (ls.map G.point).toFinset ⊆ Finset.Icc 1 128 := fun p hp => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact Finset.mem_Icc.2 (hG.1 j)
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hn, List.length_map] at this
  simpa using this

def coinEcho (t : MoulinMajority.Task G) : MoulinMajority.Field G := .echo "coin" t.partyList (t.partyList ++ t.receiverList) [(false, 16), (true, 32)]

theorem coin_reads (hG : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) (hnp : NewPoints t) {ld : Received} {n : ℕ}
    {kept : Bool} {common private' : Bytes} (hL : LandedIs ld t n kept [coinEcho t] common private')
    (hc : CommonFits t [coinEcho t] common) (hfrom : ∀ h0, (ld.fields.val[0]'h0).from = .Old) {lst : Party G → Vals}
    (hlst : ∀ k (hk : k < ((coinEcho t).senders t).length), lst (((coinEcho t).senders t)[k]) =
      MoulinMajority.unpack ((coinEcho t).entry t ((coinEcho t).senders t)[k])
        (pieceAt (fieldForms (·.common t) [coinEcho t] 0) k (bytesOf (·.common t) [coinEcho t] 0 common))) :
    ∃ (okP okQ : Prop) (z : Vals),
      AtZero field.Fp.Insts.Moulin_majority_fullFieldScalar Check.IsP ld 0#usize .Old 0#usize 16 (fun k => (z k).1) okP ∧
      AtZero field.Fq.Insts.Moulin_majority_fullFieldScalar Check.IsQ ld 0#usize .Old 1#usize 32 (fun k => (z k).2) okQ ∧
      (okP ∧ okQ ↔ (fit G.point t.parties t.f lst).isSome) ∧
      ∀ c, fit G.point t.parties t.f lst = some c → (∀ k < 16, (c 0 k).1 = (z k).1) ∧ ∀ k < 32, (c 0 k).2 = (z k).2 := by
  have hA := Check.apart_olds hG ht
  have hS : sideParties t .Old = t.partyList := rfl
  have hsend : (coinEcho t).senders t = t.partyList := rfl
  have hent : ∀ j, (coinEcho t).entry t j = [(false, 16), (true, 32)] := fun j => by simp [coinEcho, Field.entry]
  have h128 := length_le_128 hG hA.1 hA.2.1
  have h0 : (0#usize : Usize).val < ld.fields.val.length := by rw [hL.fields.length_eq]; simp
  have hsub : (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).1 ≤ (placesOf t .Old).1 ∧
      (placesOf t .Old).2 ≤ (placesOf t (ld.fields.val[(0#usize : Usize).val]'h0).from).2 := by
    have e : (ld.fields.val[(0#usize : Usize).val]'h0).from = .Old := hfrom h0
    rw [e]; exact ⟨le_rfl, le_rfl⟩
  have hl : (∃ f, [coinEcho t][(0#usize : Usize).val] = .list f) ∨
      ∃ w a b f m, [coinEcho t][(0#usize : Usize).val] = .echo w a b f m := .inr ⟨_, _, _, _, _, rfl⟩
  have hlst' : ∀ k (hk : k < ([coinEcho t][(0#usize : Usize).val].senders t).length),
      lst (([coinEcho t][(0#usize : Usize).val].senders t)[k]) =
      MoulinMajority.unpack ([coinEcho t][(0#usize : Usize).val].entry t ([coinEcho t][(0#usize : Usize).val].senders t)[k])
        (pieceAt (fieldForms (·.common t) [coinEcho t] (0#usize : Usize).val) k
          (bytesOf (·.common t) [coinEcho t] (0#usize : Usize).val common)) := hlst
  have hP := at_zero_listed fpLaws (fun _ => rfl) fp_bits (by decide) hG hnp hL hc 0#usize (by simp) hl .Old hsub
    0#usize (pre := []) (post := [(true, 32)]) (y := (false, 16)) (fun j _ => hent j) rfl rfl
    (by simp [Form.size, width]; scalar_tac) (fun v g => (v g).1)
    (fun bs hb g hg => by rw [Bits.taken_unpack false hb (by simpa using hg)]; rfl) lst hlst'
    (by rw [hS]; exact hA.2.2.2) (by rw [hS]; exact h128) (by decide)
    (by rw [hS]; exact numL_nodup_fst hA.1 hA.2.1 hA.2.2.1)
  have hQ := at_zero_listed fqLaws (fun _ => rfl) fq_bits' (by decide) hG hnp hL hc 0#usize (by simp) hl .Old hsub
    1#usize (pre := [(false, 16)]) (post := []) (y := (true, 32)) (fun j _ => hent j) rfl rfl
    (by simp [Form.size, width]; scalar_tac) (fun v g => (v g).2)
    (fun bs hb g hg => by rw [Bits.taken_unpack true hb (by simpa using hg)]; rfl) lst hlst'
    (by rw [hS]; exact hA.2.2.2) (by rw [hS]; exact h128) (by decide)
    (by rw [hS]; exact numL_nodup_snd hA.1 hA.2.1 hA.2.2.1)
  have eP : ∀ j g, g < 16 → ((cut (span (false, 16)) (skip (Form.span []) (lst j))) g).1 = (lst j g).1 := by
    intro j g hg; simp [cut, skip, span, Form.span, hg]
  have eQ : ∀ j g, g < 32 → ((cut (span (true, 32)) (skip (Form.span [(false, 16)]) (lst j))) g).2 = (lst j g).2 := by
    intro j g hg; simp [cut, skip, span, Form.span, hg]
  refine ⟨Check.Cols G.point t.partyList t.f 16 fun j g => (lst j g).1, Check.Cols G.point t.partyList t.f 32 fun j g => (lst j g).2,
    fun g => (Check.zeroOf G.point t.partyList t.f fun j => (lst j g).1, Check.zeroOf G.point t.partyList t.f fun j => (lst j g).2),
    ?_, ?_, ?_, ?_⟩
  · refine AtZero.congr hP (fun g hg => ?_) (Check.cols_congr _ _ _ _ _ fun j _ g hg => eP j g hg)
    show Check.zeroOf _ _ _ _ = Check.zeroOf _ _ _ _
    congr 1; funext j; exact eP j g hg
  · refine AtZero.congr hQ (fun g hg => ?_) (Check.cols_congr _ _ _ _ _ fun j _ g hg => eQ j g hg)
    show Check.zeroOf _ _ _ _ = Check.zeroOf _ _ _ _
    congr 1; funext j; exact eQ j g hg
  · have hcut : ∀ j ∈ t.partyList, lst j = cut (16, 32) (lst j) := fun j hj => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      have e := hlst k hk
      simp only [hent] at e
      change lst t.partyList[k] = _ at e
      rw [e]
      exact Check.unpack_cut _ _
    have := Check.fit_cols G.point t.partyList t.f (16, 32) hcut
    rw [show t.partyList.toFinset = t.parties from Finset.sort_toFinset _ _] at this
    exact this.symm
  · intro c hfit
    rw [show t.parties = t.partyList.toFinset from (Finset.sort_toFinset _ _).symm] at hfit
    exact ⟨fun k _ => (fitted_zero_fst hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hfit k).symm,
      fun k _ => (fitted_zero_snd hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hfit k).symm⟩

end Refine.MoulinMajorityFull
