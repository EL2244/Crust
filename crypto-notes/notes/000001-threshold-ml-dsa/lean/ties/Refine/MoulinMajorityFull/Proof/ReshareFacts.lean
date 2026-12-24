import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CoordinatorLocal
import Refine.MoulinMajorityFull.Proof.DealTakeFinal
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.KeyRunBase
import Refine.MoulinMajorityFull.Proof.KeyStaged
import Refine.MoulinMajorityFull.Proof.LinkK1TailMeets
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.OpenSpecEntry
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Refine.MoulinMajorityFull.Proof.QuorumOf
import Refine.MoulinMajorityFull.Proof.ReshareDealParty
import Refine.MoulinMajorityFull.Proof.ReshareFields
import Refine.MoulinMajorityFull.Proof.ReshareSentPads
import Refine.MoulinMajorityFull.Proof.ReshareSentVals
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.WireReaders
import MoulinMajority.Proof.PostPlan
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem namedArcs_k1 {H H1 : Here G} (ht : H.l.task.Ok) (hK1 : K1Frame H H1) : NamedArcs H1 := by
  refine namedArcs_of_arcOf H1 fun j hj => ?_
  have hm := other_of_partner hj
  have hnd : (H1.l.task.partyList ++ H1.l.task.receiverList).Nodup := allParties_nodup (hK1.t ▸ ht)
  obtain ⟨hne, hj'⟩ := hnd.mem_erase_iff.1 hm
  rw [hK1.t] at hj'
  rw [hK1.party] at hne
  exact hK1.named j hj' hne

theorem dealKeys_k1 {H H1 : Here G} (ht : H.l.task.Ok) (hK1 : K1Frame H H1) (b : Bool) : DealKeys H1 b :=
  dealArcs_of (namedArcs_k1 ht hK1) b

omit X in
theorem plain_tabs {H : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (hk : H.l.task = .reshare S key ρ)
    (hi : H.l.party ∈ H.l.task.parties) {pts : dealt.Points} (h : dealPts pts H) :
    Tab IsP (alloc.vec.Vec.deref pts.plain).val 32 (fun k => (H.l.task.plan.points H.l.task H.l.party H.own false k).1) ∧
    Tab IsQ (alloc.vec.Vec.deref pts.plain_q).val 64 (fun k => (H.l.task.plan.points H.l.task H.l.party H.own false k).2) := by
  obtain ⟨h1, -, -, -, g1, g2, -, -⟩ := h
  have hs : H.l.party ∈ H.l.task.holders false := by
    rw [hk] at hi ⊢
    simp only [Task.holders, Bool.false_eq_true, if_false, Task.dealers]
    exact (Finset.mem_sort _).2 hi
  obtain ⟨m1, m2⟩ := h1 hs
  have c : H.l.task.plan.count H.l.task false = (32, 64) := by rw [hk]; rfl
  rw [c] at m1 m2
  have e1 : (alloc.vec.Vec.deref pts.plain).val = pts.plain.val := by simp [alloc.vec.Vec.deref]
  have e2 : (alloc.vec.Vec.deref pts.plain_q).val = pts.plain_q.val := by simp [alloc.vec.Vec.deref]
  rw [e1, e2]
  exact ⟨show Tab IsP pts.plain.val 32 _ from reshare_tab_of_map g1 m1, show Tab IsQ pts.plain_q.val 64 _ from reshare_tab_of_map g2 m2⟩

omit X in
theorem parts_tabs (ok : G.Ok) {H1 H3 : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (hk : H1.l.task = .reshare S key ρ)
    (ht : H1.l.task.Ok) (hi : H1.l.party ∈ H1.l.task.parties) (hF : DealFrame H1 H3 2)
    {parts : secret.Secret (alloc.vec.Vec field.Fp) × secret.Secret (alloc.vec.Vec field.Fq)} (hDP : DealParts H1 parts) :
    Tab IsP (alloc.vec.Vec.deref parts.1).val 2960 (fun k => (resharePart H3.l.task H3.l.party H3.own k).1) ∧
    Tab IsQ (alloc.vec.Vec.deref parts.2).val 1312 (fun k => (resharePart H3.l.task H3.l.party H3.own k).2) := by
  have hdl : H1.l.party ∈ H1.l.task.dealers := by
    rw [hk] at hi ⊢; simp only [Task.dealers]; exact (Finset.mem_sort _).2 hi
  have hnk : H1.l.party ∉ H1.l.task.holders true := by
    intro h
    have hne : H1.l.task.receivers ≠ ∅ := by have h := ht; rw [hk] at h ⊢; exact h.2.2.2.2.2.ne_empty
    simp only [Task.holders, if_true, if_neg hne, Finset.mem_sort] at h
    exact olds_news_disjoint ht ((Finset.mem_sort _).2 hi) ((Finset.mem_sort _).2 h)
  obtain ⟨g1, r1, g2, r2⟩ := hDP hdl
  simp only [if_neg hnk] at r1 r2
  have c1 : (H1.l.task.plan.count H1.l.task true).1 = 2960 := by rw [hk]; rfl
  have c2 : (H1.l.task.plan.count H1.l.task true).2 = 1312 := by rw [hk]; rfl
  rw [dealCount, if_pos rfl, totalsL_range _ (width_pos ok ht), c1] at r1
  rw [dealCount, if_neg (by decide), totalsL_range _ (width_pos ok ht), c2] at r2
  have hkeys : H3.own.streams = H1.own.streams := by
    funext j; show (H3.streams j).getD 0 = (H1.streams j).getD 0; rw [hF.named]
  have ep : ∀ k, resharePart H3.l.task H3.l.party H3.own k = resharePart H1.l.task H1.l.party H1.own k := by
    intro k; unfold resharePart PartyState.curve; rw [hkeys, hF.t, hF.party]
  have e1 : (alloc.vec.Vec.deref parts.1).val = parts.1.val := by simp [alloc.vec.Vec.deref]
  have e2 : (alloc.vec.Vec.deref parts.2).val = parts.2.val := by simp [alloc.vec.Vec.deref]
  rw [e1, e2]
  refine ⟨(show Tab IsP parts.1.val 2960 _ from reshare_tab_of_map g1 r1).congr fun k hk => ?_,
    (show Tab IsQ parts.2.val 1312 _ from reshare_tab_of_map g2 r2).congr fun k hk => ?_⟩
  · rw [ep, resharePart, outputs_fst, c1, if_pos hk]; simp
  · rw [ep, resharePart, outputs_snd, c2, if_pos hk]; simp

omit X in
theorem placeParty_of {t : MoulinMajority.Task G} {p : ℕ} {j d : Party G} (h : partyOfPlace t p = some j) : placeParty t p d = j := by
  unfold placeParty; unfold partyOfPlace at h
  rw [List.getD_eq_getElem?_getD, show (t.partyList ++ t.receiverList)[p]? = (allParties t)[p]? from rfl] at *
  rw [h]; rfl

theorem late_ready {H H1 H3 : Here G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} {place : ℕ} (hk : H.l.task = .reshare S key ρ)
    (ht : H.l.task.Ok) (hi : H.l.party ∈ H.l.task.parties) (hK1 : K1Frame H H1) (hAG : ArcsGood H1) (hF : DealFrame H1 H3 2)
    (hrid : H3.l.sid = H1.l.sid) (hpl : partyOfPlace H3.l.task place = some H3.l.party) :
    LateReady H3 place (2960, 1312) := by
  have et : H3.l.task = H.l.task := hF.t.trans hK1.t
  have es : H3.l.party = H.l.party := hF.party.trans hK1.party
  have ht3 : H3.l.task.Ok := et ▸ ht
  have hnd : (H3.l.task.partyList ++ H3.l.task.receiverList).Nodup := allParties_nodup ht3
  have hdl : H3.l.party ∈ H3.l.task.dealers := by
    rw [et, es, hk] at *; simp only [Task.dealers]; exact (Finset.mem_sort _).2 hi
  have hG3 : ArcsGood H3 := hAG.keep hF.keys hF.runs hrid hF.t hF.party
  have hpart : ∀ j ∈ H3.l.task.parties, j ≠ H3.l.party → j ∈ (H3.l.task.partyList ++ H3.l.task.receiverList).erase H3.l.party := fun j hj hne =>
    hnd.mem_erase_iff.2 ⟨hne, List.mem_append_left _ ((Finset.mem_sort _).2 hj)⟩
  have hpl' : placeParty H3.l.task place H3.l.party = H3.l.party := placeParty_of hpl
  have hold : ∀ p ∈ sidePlaces H3.l.task .Old, p ≠ place →
      placeParty H3.l.task p H3.l.party ∈ (H3.l.task.partyList ++ H3.l.task.receiverList).erase H3.l.party := by
    intro p hp hne
    simp only [sidePlaces, placesOf, Finset.mem_Ico] at hp
    have hpl2 : p < (allParties H3.l.task).length := by simp [allParties]; omega
    have e : placeParty H3.l.task p H3.l.party = (allParties H3.l.task)[p] := by
      unfold placeParty; rw [List.getD_eq_getElem _ _ hpl2]
    rw [e]
    refine hnd.mem_erase_iff.2 ⟨fun h => hne ?_, List.getElem_mem _⟩
    obtain ⟨l1, g1⟩ := List.getElem?_eq_some_iff.1 (show (allParties H3.l.task)[place]? = _ from hpl)
    exact (hnd.getElem_inj_iff).1 (h.trans g1.symm)
  have hun : ∀ b : Bool, ∀ c < 2 ^ 21, ∀ p ∈ sidePlaces H3.l.task .Old, p ≠ place →
      (pairStream H3 place p (modulus b)).Unspent' (modulus b) 0 c := by
    intro b c hc p hp hne
    unfold pairStream
    rcases le_total place p with h | h
    · rw [min_eq_left h, max_eq_right h, hpl']
      exact hG3.late (hold p hp hne) (.inl ⟨rfl, rfl⟩) b hc
    · rw [min_eq_right h, max_eq_left h, hpl']
      exact hG3.late (hold p hp hne) (.inr ⟨rfl, rfl⟩) b hc
  refine ⟨fun j hj hne => ?_, fun j hj hne => ?_, ?_, fun p hp hne => hun false _ (by norm_num) p hp hne,
    fun p hp hne => hun true _ (by norm_num) p hp hne⟩
  · unfold Task.partners; rw [if_pos (.inl hdl)]; exact hpart j hj hne
  · rw [hF.keys]
    rw [et] at hj
    rw [es] at hne
    have : j ∈ allParties H.l.task := by
      simp only [allParties]; exact List.mem_append_left _ ((Finset.mem_sort _).2 hj)
    exact hK1.keys j this hne
  · exact namedArcs_keep (namedArcs_k1 ht hK1) hF.named hF.keys hF.runs hrid hF.t hF.party

end Refine.MoulinMajorityFull
