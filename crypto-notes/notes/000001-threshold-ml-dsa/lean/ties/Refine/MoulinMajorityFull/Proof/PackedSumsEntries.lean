import Refine.MoulinMajorityFull.Proof.PackedSumsCalls
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

theorem startsN_getD (ds ss : List ℕ) (dg D i j : ℕ) (hi : i < ds.length) (hj : j ≤ ss.length) :
    (startsN ds ss dg D).getD ((ss.length + 1) * i + j) 0 =
      ((List.range i).map fun a => ((List.range ss.length).map fun b => tellsN ds ss dg D a b).sum).sum +
        ((List.range j).map fun b => tellsN ds ss dg D i b).sum := by
  have hx : (ss.length + 1) * i + j < (ss.length + 1) * ds.length := by nlinarith
  unfold startsN
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx]
  simp only [Option.map_some, Option.getD_some]
  have h1 : ((ss.length + 1) * i + j) / (ss.length + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have h2 : ((ss.length + 1) * i + j) % (ss.length + 1) = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2]

theorem layout_entries_proof (h : SumsIs lay ds ss dg wd ct) (hf : Fits ds ss wd ct) (dealer : U8) :
    lay.entries dealer ⦃ r => r.val = if dealer.val ∈ ds then
      (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * ds.idxOf dealer.val + ss.length) 0 -
        (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * ds.idxOf dealer.val) 0 else 0 ⦄ := by
  have hdn : lay.dealers.val.Nodup := by have := hf.ds_nodup; rw [← h.dealers] at this; exact this.of_map _
  have hdl : lay.dealers.val.length = ds.length := by rw [← h.dealers, List.length_map]
  have hsl := parties_len h
  have hmem : dealer ∈ lay.dealers.val ↔ dealer.val ∈ ds := by rw [← h.dealers, val_mem]
  have hidx : ds.idxOf dealer.val = lay.dealers.val.idxOf dealer := by rw [← h.dealers, idxOf_map_val]
  have hstl : lay.starts.val.length = (ss.length + 1) * ds.length := by
    have := congrArg List.length h.starts; simp [startsN] at this; exact this
  unfold packed.sums.Layout.entries
  step with sums_place_vec_spec lay.dealers hdn dealer as ⟨a, ha⟩
  split
  · rename_i e
    have hnm : dealer ∉ lay.dealers.val := by
      intro hm; rw [if_pos hm] at ha
      have : a.val = lay.dealers.val.length := by rw [e]; simp
      have := List.idxOf_lt_length_iff.2 hm; omega
    simp [show dealer.val ∉ ds from fun x => hnm (hmem.2 x)]
  · rename_i e
    have hm : dealer ∈ lay.dealers.val := by
      by_contra hm; rw [if_neg hm] at ha; exact e (UScalar.eq_of_val_eq (by rw [ha]; simp))
    have ha' : a.val = ds.idxOf dealer.val := by rw [ha, if_pos hm, hidx]
    have hai : a.val < ds.length := by rw [ha', hidx, ← hdl]; exact List.idxOf_lt_length_iff.2 hm
    have hgs : ∀ k (hk : k < lay.starts.val.length), (lay.starts.val[k]).val = (startsN ds ss dg (dealingsN wd ct)).getD k 0 := by
      intro k hk
      rw [← h.starts, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    have hb1 : (ss.length + 1) * a.val + ss.length < (ss.length + 1) * ds.length := by nlinarith
    have hbig := pkUsizeBig
    have hsmall := hf.small
    have hss := ss_small hf
    have hsl' : (alloc.vec.Vec.len lay.parties).val = ss.length := by simp [hsl]
    have hb2 : (ss.length + 1) * a.val ≤ 129 * 128 := by have := hsmall.1; nlinarith
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    have v5 : i5.val = (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * ds.idxOf dealer.val + ss.length) 0 := by
      rw [hi5, hgs _ (by rw [hi4, hi3, hi2, hsl', hstl]; exact hb1), hi4, hi3, hi2, hsl', ha']
    have v8 : i8.val = (startsN ds ss dg (dealingsN wd ct)).getD ((ss.length + 1) * ds.idxOf dealer.val) 0 := by
      rw [hi8, hgs _ (by rw [hi7, hi6, hsl', hstl]; omega), hi7, hi6, hsl', ha']
    have hle : i8.val ≤ i5.val := by
      rw [v5, v8, ← ha']
      have e0 := startsN_getD ds ss dg (dealingsN wd ct) a.val 0 hai (Nat.zero_le _)
      rw [Nat.add_zero] at e0
      rw [e0, startsN_getD ds ss dg (dealingsN wd ct) a.val ss.length hai le_rfl]
      simp
    step as ⟨z, hz⟩
    rw [hz, v5, v8, if_pos (hmem.1 hm)]
end Refine.MoulinMajorityFull.Packed
