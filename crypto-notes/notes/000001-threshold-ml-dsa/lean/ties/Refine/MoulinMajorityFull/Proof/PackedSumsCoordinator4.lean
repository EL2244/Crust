import Refine.MoulinMajorityFull.Proof.PackedSumsCoordinator2
import Refine.MoulinMajorityFull.Proof.PackedSumsCoordinator3
import Refine.MoulinMajorityFull.Proof.PackedSumsPoints4
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]
variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

theorem layout_sums_proof (L : Laws I m) (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (hdg : dg ≤ 255)
    (hw : 0 < wd) (seat : U8) (told_all : Slice F) (hg : ∀ x ∈ told_all.val, L.good x)
    (hl : ∀ i < ds.length, ∀ g < dealingsN wd ct, seat.val ∈ toldN ss dg (ds.getD i 0) g →
      (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * i + ss.idxOf seat.val) 0 +
        ((List.range g).filter (fun g' => decide (seat.val ∈ toldN ss dg (ds.getD i 0) g'))).length < told_all.val.length)
    (hout : ((openD ss dg (dealingsN wd ct) seat.val).map (servedN wd ct)).sum < 2 ^ 32) :
    lay.sums I seat told_all ⦃ v =>
      let D := dealingsN wd ct; let j := seat.val
      let E : ℕ → ℕ → ZMod m := fun i g => (told_all.val.map L.val).getD ((startsN ds ss dg D).getD ((ss.length + 1) * i + ss.idxOf j) 0 +
        ((List.range g).filter (fun g' => decide (j ∈ toldN ss dg (ds.getD i 0) g'))).length) 0
      (∀ x ∈ v.val, L.good x) ∧
      v.val.map L.val = (openD ss dg D j).flatMap (fun g => (List.range (servedN wd ct g)).map (fun r =>
        ∑ i ∈ range ds.length, ((ds.getD i 0 : ZMod m) ^ r) * (if j ∈ toldN ss dg (ds.getD i 0) g then E i g else 0))) ⦄ := by
  have hsm := hf.small
  have hss := ss_small hf
  have hsn : lay.parties.val.Nodup := parties_nodup h hf
  have hsl := parties_len h
  have hdl : lay.dealers.val.length = ds.length := by rw [← h.dealers, List.length_map]
  unfold packed.sums.Layout.sums
  step with sums_place_vec_spec lay.parties hsn seat as ⟨jj, hjj⟩
  have hmem : seat ∈ lay.parties.val ↔ seat.val ∈ ss := by rw [← h.parties, val_mem]
  split
  · rename_i e
    have hnm : seat ∉ lay.parties.val := by
      intro hm; rw [if_pos hm] at hjj
      have : jj.val = lay.parties.val.length := by rw [e]; simp
      have := List.idxOf_lt_length_iff.2 hm; omega
    have hj : seat.val ∉ ss := fun x => hnm (hmem.2 x)
    simp [alloc.vec.Vec.new, openD, hj]
  · rename_i e
    have hm : seat ∈ lay.parties.val := by
      by_contra hm; rw [if_neg hm] at hjj; exact e (UScalar.eq_of_val_eq (by rw [hjj]; simp))
    have hj : seat.val ∈ ss := hmem.1 hm
    have hjv : jj.val = ss.idxOf seat.val := by rw [hjj, if_pos hm, ← idxOf_map_val, h.parties]
    have hjr : jj.val < ss.length := by rw [hjv]; exact List.idxOf_lt_length_iff.2 hj
    step with layout_open_dealings_spec h hf hdg seat as ⟨o, hO⟩
    step with layout_output_weights_proof L h as ⟨w3, hw3a, hw3b⟩
    have hstl : lay.starts.val.length = (ss.length + 1) * ds.length := by
      have := congrArg List.length h.starts; simp [startsN] at this; exact this
    step with coordinator_next_spec lay.starts (alloc.vec.Vec.len lay.parties) jj (alloc.vec.Vec.len lay.dealers)
      (by simp [hsl]; omega) (by simp [hsl, hdl, hstl]) as ⟨nx, hnx⟩
    obtain ⟨t, et, ht1, ht2⟩ := spec_imp_exists L.zero
    simp only [et, bind_tc_ok]
    step with alloc.vec.from_elem_spec _ t (alloc.vec.Vec.len lay.dealers) (L.clone t) as ⟨col, hcol, hcoll⟩
    obtain ⟨cellf, hcellf⟩ : ∃ c : ℕ → Bool, c = fun x => (tellingN ds ss dg).getD x false := ⟨_, rfl⟩
    have htl : (tellingN ds ss dg).length = ss.length * ds.length * ss.length := by simp [tellingN]
    have htel : lay.telling.val = (List.range ((alloc.vec.Vec.len lay.parties).val * (alloc.vec.Vec.len lay.dealers).val *
        (alloc.vec.Vec.len lay.parties).val)).map cellf := by
      rw [h.telling]
      apply List.ext_getElem
      · simp [htl, hsl, hdl]
      · intro n h1 h2; simp [hcellf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    have hta : ∀ g i, i < ds.length → tellsAt cellf (alloc.vec.Vec.len lay.dealers).val (alloc.vec.Vec.len lay.parties).val jj.val g i =
        decide (seat.val ∈ toldN ss dg (ds.getD i 0) g) := by
      intro g i hi
      unfold tellsAt; simp only [hcellf]
      have hsv : (alloc.vec.Vec.len lay.parties).val = ss.length := by simp [hsl]
      have hdv : (alloc.vec.Vec.len lay.dealers).val = ds.length := by simp [hdl]
      rw [hsv, hdv, telling_at ds ss dg g i jj.val hi hjr, hjv, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hj),
        List.getElem_idxOf]
    obtain ⟨O, hOdef⟩ : ∃ O, O = openD ss dg (dealingsN wd ct) seat.val := ⟨_, rfl⟩
    rw [← hOdef] at hO hout ⊢
    have hOp : O.Pairwise (· < ·) := by
      rw [hOdef]; unfold openD; split_ifs; exact List.pairwise_lt_range.filter _
    have htc : ∀ k < O.length, ∀ i < ds.length,
        toldCount cellf (alloc.vec.Vec.len lay.dealers).val (alloc.vec.Vec.len lay.parties).val jj.val O k i =
        ((List.range (O.getD k 0)).filter (fun g' => decide (seat.val ∈ toldN ss dg (ds.getD i 0) g'))).length := by
      intro k hk i hi
      unfold toldCount
      rw [List.getD_eq_getElem _ _ hk, ← filter_lt_take O hOp k hk]
      have hmem' : O[k] ∈ O := List.getElem_mem hk
      generalize O[k] = gk at hmem' ⊢
      have e : (O.filter (fun x => decide (x < gk))).filter
          (fun g => tellsAt cellf (alloc.vec.Vec.len lay.dealers).val (alloc.vec.Vec.len lay.parties).val jj.val g i) =
          (O.filter (fun x => decide (x < gk))).filter (fun g' => decide (seat.val ∈ toldN ss dg (ds.getD i 0) g')) := by
        apply List.filter_congr; intro g _; rw [hta g i hi]
      rw [e, hOdef]
      rw [hOdef] at hmem'
      exact told_count_open ss hf.ss_nodup dg (dealingsN wd ct) seat.val (ds.getD i 0) gk hj (openD_lt hmem').le
    have hsv : (alloc.vec.Vec.len lay.parties).val = ss.length := by simp [hsl]
    have hdv : (alloc.vec.Vec.len lay.dealers).val = ds.length := by simp [hdl]
    have hst : ∀ i < ds.length, (lay.starts.val.map (·.val)).getD (((alloc.vec.Vec.len lay.parties).val + 1) * i + jj.val) 0 =
        (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * i + ss.idxOf seat.val) 0 := by
      intro i hi; rw [h.starts, hsv, hjv]
    have hOD : ∀ g ∈ O, g < dealingsN wd ct := by rw [hOdef]; exact fun g hg => openD_lt hg
    step with coordinator_open_spec L h hw told_all hg (alloc.vec.Vec.len lay.dealers) (alloc.vec.Vec.len lay.parties) jj
      (by rw [hsv]; omega) (by rw [hsv]; exact hjr) (by rw [hsv, hdv]; exact ⟨hss, hsm.1⟩) ⟨hsm.2.2.1, hsm.2.1⟩ cellf htel
      (fun i => (lay.starts.val.map (·.val)).getD (((alloc.vec.Vec.len lay.parties).val + 1) * i + jj.val) 0) o O hO hOD
      (by
        intro k hk i hi ht
        rw [hdv] at hi
        rw [hta _ _ hi] at ht
        rw [htc k hk i hi, hst i hi]
        exact hl i hi _ (hOD _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)) (of_decide_eq_true ht))
      w3 (fun w hw' => by obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hw'; exact (hw3b r hr).1) hw3a nx hnx col
      (by rw [hcol]; simp) (fun y hy => by rw [hcol] at hy; rw [List.eq_of_mem_replicate hy]; exact ht1) hout as ⟨res, hr1, hr2⟩
    refine ⟨hr1, ?_⟩
    rw [hr2]
    have hfm : ∀ {β : Type} (f : ℕ → List β), O.flatMap f = (List.range O.length).flatMap (fun k => f (O.getD k 0)) := by
      intro β f
      have hO' : (List.range O.length).map (fun k => O.getD k 0) = O := by simpa using map_range_getD O id
      conv_lhs => rw [← hO']
      rw [List.flatMap_map]
    rw [hfm]
    apply List.flatMap_congr
    intro k hk
    rw [List.mem_range] at hk
    apply List.map_congr_left
    intro q hq
    rw [List.mem_range] at hq
    have hqw : q < w3.val.length := by rw [hw3a]; exact lt_of_lt_of_le hq (servedN_le _ _ _)
    have hws : (w3.val.map fun w => w.val.map L.val).getD q [] =
        (List.range ds.length).map (fun i => ((ds.getD i 0 : ℕ) : ZMod m) ^ q) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hqw]
      simp only [Option.map_some, Option.getD_some]
      rw [(hw3b _ hqw).2]
      have hR : (List.range ds.length).map (fun i => ((ds.getD i 0 : ℕ) : ZMod m) ^ q) =
          ds.map (fun x => ((x : ℕ) : ZMod m) ^ q) := map_range_getD ds (fun x => ((x : ℕ) : ZMod m) ^ q)
      rw [hR]
      clear hR
      generalize ds = l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons] at ih ⊢; rw [← ih]; rfl
    unfold colAt
    simp only [hdv, hsv] at hta htc hst ⊢
    rw [hws, weighL_range, sum_range_listZ]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    rw [hta _ _ hi, htc k hk i hi, hst i hi]
    simp only [decide_eq_true_eq]
end Refine.MoulinMajorityFull.Packed
