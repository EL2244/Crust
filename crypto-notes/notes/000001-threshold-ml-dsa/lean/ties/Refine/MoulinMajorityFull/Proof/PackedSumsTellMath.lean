import Refine.MoulinMajorityFull.Proof.PackedSumsCoordinator3
import Refine.MoulinMajorityFull.Proof.PackedSumsCover5
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset

theorem weighL_lagrL_eq_lagZ {m : ℕ} [Fact m.Prime] (pts : List ℕ) (hpd : (pts.map (fun p : ℕ => (p : ZMod m))).Nodup)
    (v : ℕ → ZMod m) (cv : List (ZMod m)) (hcv : ∀ a < pts.length, cv.getD a 0 = v a) (hcl : pts.length ≤ cv.length)
    (x : ZMod m) : weighL (lagrL (pts.map (fun p : ℕ => (p : ZMod m))) x) cv = lagZ pts v x := by
  classical
  set n := pts.length with hn
  set vv : ℕ → ZMod m := fun k => ((pts.getD k 0 : ℕ) : ZMod m) with hvv
  have hps : pts.map (fun p : ℕ => (p : ZMod m)) = (List.range n).map vv := by
    rw [hvv, hn]; exact (map_range_getD pts (fun p : ℕ => (p : ZMod m))).symm
  have hinj : Set.InjOn vv {j | j ∈ List.range n} := by
    intro a ha b hb e
    simp only [Set.mem_ofPred_eq, List.mem_range] at ha hb
    have h1 : (pts.map (fun p : ℕ => (p : ZMod m)))[a]'(by simp; omega) = (pts.map (fun p : ℕ => (p : ZMod m)))[b]'(by simp; omega) := by
      simp only [List.getElem_map]
      simp only [hvv, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at e
      exact e
    exact (hpd.getElem_inj_iff).1 h1
  rw [weighL_eq, lagrL_length, List.length_map, Nat.min_eq_left hcl]
  unfold lagZ
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hcv k hk, mul_comm]
  congr 1
  have hwk : (lagrL (pts.map (fun p : ℕ => (p : ZMod m))) x).getD k 0 =
      wtL (pts.map (fun p : ℕ => (p : ZMod m))) (vv k) x := by
    rw [lagrL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.map_some, Option.getD_some, hvv]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp
  rw [hwk, hps, wtL, prod_filter_map (List.range n) List.nodup_range vv hinj (List.mem_range.2 hk),
    prod_filter_map (List.range n) List.nodup_range vv hinj (List.mem_range.2 hk)]
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr (by ext b; simp [hn]) (fun b _ => rfl)

open Aeneas Aeneas.Std

theorem map_filter_range_idx {β : Type} (l : List U8) (hl : l.Nodup) (p : U8 → Bool) (f : ℕ → β) :
    ((List.range l.length).filter (fun k => p (l.getD k 0#u8))).map f = (l.filter p).map (fun x => f (l.idxOf x)) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.filter_cons]
    have e : ((List.range l.length).filter ((fun k => p ((a :: l).getD k 0#u8)) ∘ Nat.succ)) =
        (List.range l.length).filter (fun k => p (l.getD k 0#u8)) := by
      apply List.filter_congr; intro k _; simp
    rw [e]
    have e2 : (l.filter p).map (fun x => f ((a :: l).idxOf x)) = (l.filter p).map (fun x => (f ∘ Nat.succ) (l.idxOf x)) := by
      apply List.map_congr_left; intro x hx
      have hxa : x ≠ a := fun h => hna (h ▸ List.mem_of_mem_filter hx)
      simp [Ne.symm hxa]
    have hih := ih (List.nodup_cons.1 hl).2 (f ∘ Nat.succ)
    split_ifs with h1 h2 h2
    · simp only [List.map_cons, List.map_map]; rw [hih, e2]; simp
    · simp at h1 h2; rw [h1] at h2; exact absurd h2 (by simp)
    · simp at h1 h2; rw [h1] at h2; exact absurd h2 (by simp)
    · simp only [List.map_map]; rw [hih, e2]

open moulin_majority_full
variable {F : Type} {I : field.Scalar F}

theorem filter_map_val (l tl : List U8) :
    (l.map (·.val)).filter (fun x => decide (x ∉ tl.map (·.val))) = (l.filter (fun x => decide (x ∉ tl))).map (·.val) := by
  rw [List.filter_map]; congr 1
  apply List.filter_congr; intro x _
  simp only [Function.comp, val_mem]

theorem turn_value {m : ℕ} [Fact m.Prime] (L : Laws I m) (seats : List U8) (hsn : seats.Nodup) (ds : List ℕ) (hm : Distinct m ds)
    (hss : ∀ x ∈ seats, x.val ∈ ds) (dg q : ℕ) (dealer : U8) (others : List U8)
    (ho : others = seats.filter (fun x => decide (x ≠ dealer)))
    (streams : List F) (D g : ℕ) (hq : g % seats.length = q)
    (fixing : List ℕ) (hfx : fixing = (List.range others.length).filter (fun k => decide (others.getD k 0#u8 ∉ toldB seats dg q dealer)))
    (colV : List (ZMod m)) (hcol : colV.take fixing.length = fixing.map (fun k => (streams.map L.val).getD (D * k + g) 0))
    (hcl : fixing.length ≤ colV.length) (x : ZMod m) :
    weighL (lagrL ((others.filter (fun y => decide (y ∉ toldB seats dg q dealer))).map (fun y => ((y.val : ℕ) : ZMod m))) x) colV =
      polyZ (seats.map (·.val)) dg dealer.val (fun o g => (streams.map L.val).getD (D * o + g) 0) g x := by
  set tl := toldB seats dg q dealer with htl
  set keep := others.filter (fun y => decide (y ∉ tl)) with hkeep
  have hon : others.Nodup := by rw [ho]; exact hsn.filter _
  have hoN : othersN (seats.map (·.val)) dealer.val = others.map (·.val) := by
    rw [ho, othersN, List.filter_map]; congr 1; apply List.filter_congr; intro y _
    simp only [Function.comp, ne_eq, decide_eq_decide]
    exact not_congr ⟨fun e => map_val_injective e, fun e => by rw [e]⟩
  have htN : toldN (seats.map (·.val)) dg dealer.val g = tl.map (·.val) := by
    rw [htl, toldB_val _ hsn, ← toldN_mod, List.length_map, hq]
  have hfN : fixingN (seats.map (·.val)) dg dealer.val g = keep.map (·.val) := by
    rw [fixingN, hoN, htN, filter_map_val]
  have hfix : fixing = keep.map (fun y => others.idxOf y) := by
    have := map_filter_range_idx others hon (fun y => decide (y ∉ tl)) id
    simp only [List.map_id] at this
    rw [hfx]; exact this
  have hkl : fixing.length = keep.length := by rw [hfix, List.length_map]
  unfold polyZ
  rw [hfN]
  have hP : keep.map (fun y => ((y.val : ℕ) : ZMod m)) = (keep.map (·.val)).map (fun p : ℕ => (p : ZMod m)) := by
    rw [List.map_map]; rfl
  rw [hP]
  apply weighL_lagrL_eq_lagZ
  · have hdsc : (ds.map (fun p : ℕ => (p : ZMod m))).Nodup := (List.nodup_cons.1 hm).2
    have hinj := List.inj_on_of_nodup_map hdsc
    have hkn : (keep.map (·.val)).Nodup := ((hon.filter _).map map_val_injective)
    refine hkn.map_on ?_
    intro a ha b hb e
    obtain ⟨ya, hya, rfl⟩ := List.mem_map.1 ha
    obtain ⟨yb, hyb, rfl⟩ := List.mem_map.1 hb
    have hya' : ya ∈ seats := by rw [ho] at hkeep; exact List.mem_of_mem_filter (List.mem_of_mem_filter (hkeep ▸ hya))
    have hyb' : yb ∈ seats := by rw [ho] at hkeep; exact List.mem_of_mem_filter (List.mem_of_mem_filter (hkeep ▸ hyb))
    exact hinj (hss _ hya') (hss _ hyb') e
  · intro a ha
    simp only [List.length_map] at ha
    have haf : a < fixing.length := by omega
    have hac : a < colV.length := by omega
    rw [List.getD_eq_getElem _ _ hac]
    have h1 : colV[a] = (colV.take fixing.length)[a]'(by simp; omega) := by rw [List.getElem_take]
    rw [h1]
    simp only [hcol, List.getElem_map]
    have hk : (keep.map (·.val)).getD a 0 = (keep[a]'ha).val := by
      rw [List.getD_eq_getElem _ _ (by simpa using ha)]; simp
    rw [hoN, hk, idxOf_map_val]
    congr 3
    simp only [hfix, List.getElem_map]
  · simp only [List.length_map]; omega
end Refine.MoulinMajorityFull.Packed
