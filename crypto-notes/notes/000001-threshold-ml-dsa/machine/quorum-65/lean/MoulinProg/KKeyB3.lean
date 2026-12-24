import MoulinProg.KKeyB1
import MoulinProg.KKeyB2
/-! Contracts: the reply to round 5 of a key generation. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

variable {R : Par} {i : Place} {hd px A d : Vec} {sh : Val → FP} {zz : Nat → FP} (hg : R.kind = .keygen) (hh : HdrK R i hd px A) (hd' : IsD R d)
theorem kbFold (f : Nat → FP) {m : Nat} (hm : m < 256) : (unslot fun k => f (min k (648 - k))).coeff m = foldV f m := by
  unfold unslot foldV laurent lauV
  rw [Sig.NP.coeff_ofCoeffs _ hm, kbSum, kbSum, kbOm]
theorem keyGam_spec {r : Vec} {o : Nat} {f : Nat → FP} (hr : r.size = 256) (ba : Bnd A 256) (sa : A.size < 2 ^ 40) (h : W8 A o 325 f) :
    j_keyGam.Does O [o] [r, A] fun _ out => IsV (out 0) 256 (foldV f) := by
  have h1 := h.1
  vc_start
  vc_call ld8 O h ba rfl rfl (by first | omega | exact size_zeros | (simp only [size_zeros]; omega) | (rw [size_slice] <;> first | omega | (simp only [size_splice, size_zeros]; omega))) (by decide)
  have G0 := h_j_ld
  vc_for ∀ t, t < 648 → t < 325 ∨ t < k → rd v t = (f (min t (648 - t))).val
  · intro t ht h'
    rw [rd_splice_in (by omega) (by have := G0.1; omega) (by rw [size_zeros]; omega), show min t (648 - t) = t by omega]
    exact G0.2 t (by omega)
  · vc
    intro t ht h'
    by_cases c : t = k
    · subst c
      rw [rd_wr_same (by omega), inv _ (by omega) (by omega), show min (648 - t) (648 - (648 - t)) = min t (648 - t) by omega]
    · rw [rd_wr_ne c]; exact inv t ht (by omega)
  have G1 : IsV v 648 fun t => f (min t (648 - t)) := ⟨sz_v, fun t ht => inv t ht (by omega)⟩
  clear inv
  vc_call slottab_spec O size_zeros
  vc_call unslots_spec O hr G1 h_j_slottab
  vc
  exact h_j_unslots.1.congr fun m hm => kbFold f hm
include hg hh hd'
theorem keyOut_spec {y : Vec} (hy : IsP y 3141 fun j => zz (28092 + j)) (hB : W8 A (oB R) 3253 fun n => sh (.inr n)) :
    j_keyOut.Does O [] [A, y, d] fun _ out => Only A (out 0) [(8192, 44032)] ∧
      W8 (out 0) 8192 4480 fun n => if n < 2816 then outK sh zz n (28092 + n) else if n < 2944 then gamV sh zz (n - 2816) else 0 := by
  obtain ⟨n0, n1, n3, n4, n5, n6, n11, n7, sa, sa', ba⟩ := keyNums hg hh
  obtain ⟨sd, d0, d1, d3, d4, d5, d6, d11⟩ := keyD hd'
  rw [n0] at d0; rw [n1] at d1; rw [n3] at d3; rw [n4] at d4; rw [n5] at d5; rw [n6] at d6; rw [n11] at d11
  have sy : y.size = 3141 := hy.1
  have bY : Bnd y 16291530649 := IsV.bnd hy
  vc_start
  vc_call plus_spec O ba sa' (IsV.slice hy (o := 0) (m := 2816) (by omega))
    (hB.at (k := 98) (l := 2816) (g := fun j => sh (.inr (98 + j))) (by omega) (by omega) fun _ _ => rfl) (by omega) (by omega)
  obtain ⟨o1, w1⟩ := h_j_plus
  have s1 := o1.1
  have B1 : W8 a (oB R) 3253 fun n => sh (.inr n) := kpKeep o1 hB (by omega)
  vc_call plus_spec O o1.2.1 (by omega) (IsV.slice hy (o := 2816) (m := 325) (by omega))
    (B1.at (k := 2914) (l := 325) (g := fun j => sh (.inr (2914 + j))) (by omega) (by omega) fun _ _ => rfl) (by omega) (by omega)
  obtain ⟨o2, w2⟩ := h_j_plus
  have s2 := o2.1
  vc_call keyGam_spec O (f := fun k => outK sh zz (2816 + k) (30908 + k)) size_zeros o2.2.1 (by omega) (Wd.congr (s := 8) w2 fun k _ => by
    rw [outK, show 98 + (2816 + k) = 2914 + k by omega, show 28092 + (2816 + k) = 30908 + k by omega])
  have G2 : IsV g 256 (gamV sh zz) := h_j_keyGam
  vc_call kkSt O (G2.slice (o := 0) (m := 128) (by omega)) o2.2.1 30720 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o3, w3⟩ := h_j_st
  have s3 := o3.1
  vc_call kbZero O (n := 1536) o3.2.1 31744 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o4, w4⟩ := h_bzero
  vc
  refine ⟨(((((KFr.refl (S := fun u => 8192 ≤ u ∧ u < 44032) ba).step o1 fun _ _ _ => by omega).step o2 fun _ _ _ => by omega).step o3
    fun _ _ _ => by omega).step o4 fun _ _ _ => by omega).only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      omega, ?_⟩
  refine W8.cat (n := 2944) (m := 1536) (W8.cat (n := 2816) (m := 128) (kpKeep o4 (kpKeep o3 (kpKeep o2 w1 (by omega)) (by omega)) (by omega))
    (kpKeep o4 w3 (by omega)) (by omega) (fun j hj => ?_) fun j hj => ?_) w4 (by omega) (fun _ _ => rfl) fun j hj => ?_
  · simp only [if_pos hj, outK, Nat.zero_add]
  · simp only [if_neg (show ¬ 2816 + j < 2816 by omega), if_pos (show 2816 + j < 2944 by omega), Nat.add_sub_cancel_left, Nat.zero_add]
  · simp only [if_neg (show ¬ 2944 + j < 2816 by omega), if_neg (show ¬ 2944 + j < 2944 by omega)]
theorem key6_spec (hΓ : W8 A 30720 128 (gamV sh zz)) (hw : W8 A (oZ R + 249864) 325 fun k => wireK sh zz (1564 + k) (31233 + k)) :
    j_key6.Does O [] [A, d] fun _ out =>
      Only A (out 0) [(oX R + 128288, oX R + 130328), (oY R + 128288, oY R + 130328), (oZ R + 277104, oZ R + 277112)] ∧
      W8 (out 0) (oX R + 128288) 255 (sqK sh zz) ∧ W8 (out 0) (oY R + 128288) 255 (sqK sh zz) ∧
      W8 (out 0) (oZ R + 277104) 1 fun _ => gamW sh zz 0 := by
  obtain ⟨n0, n1, n3, n4, n5, n6, n11, n7, sa, sa', ba⟩ := keyNums hg hh
  obtain ⟨sd, d0, d1, d3, d4, d5, d6, d11⟩ := keyD hd'
  rw [n0] at d0; rw [n1] at d1; rw [n3] at d3; rw [n4] at d4; rw [n5] at d5; rw [n6] at d6; rw [n11] at d11
  rw [n6] at hw
  vc_start
  vc_call ld8 O hΓ ba rfl rfl (by first | omega | exact size_zeros | (simp only [size_zeros]; omega) | (rw [size_slice] <;> first | omega | (simp only [size_splice, size_zeros]; omega))) (by decide)
  have G0 : ∀ t, t < 128 → rd (splice (zeros 256) 0 g') t = (gamV sh zz t).val := fun t ht => by
    rw [rd_splice_in (by omega) (by have := h_j_ld.1; omega) (by rw [size_zeros]; omega)]
    exact h_j_ld.2 t ht
  have sg : (splice (zeros 256) 0 g').size = 256 := size_splice.trans size_zeros
  have bg : Bnd (splice (zeros 256) 0 g') 16291530649 := (Bnd.zeros (by decide)).splice (IsV.bnd h_j_ld)
  generalize splice (zeros 256) 0 g' = g0 at G0 sg bg ⊢
  vc_for ∀ n, rd x n = if n < 2 * j then (sqK sh zz n).val else 0
  · exact fun n => rd_zeros.trans (if_neg (by omega)).symm
  · vc
    intro n
    by_cases c1 : n = 2 * j + 1
    · subst c1
      rw [rd_wr_same (by rw [size_wr]; omega), if_pos (by omega), G0 _ (by omega), sqK, if_pos (by omega), if_neg (by omega),
        show (2 * j + 1) / 2 = j by omega, if_pos (by omega)]
    by_cases c0 : n = 2 * j
    · subst c0
      rw [rd_wr_ne c1, rd_wr_same (by omega), if_pos (by omega), G0 _ (by omega), sqK, if_pos (by omega), if_pos (by omega),
        show 2 * j / 2 = j by omega]
    · rw [rd_wr_ne c1, rd_wr_ne c0, inv n]
      split <;> split <;> first | rfl | omega
  have X1 : IsV (wr x 126 (rd g0 64)) 128 (sqK sh zz) := ⟨size_wr.trans sz_x, fun n hn => by
    show rd _ n = (sqK sh zz n).val
    by_cases c : n = 126
    · subst c; rw [rd_wr_same (by omega), G0 _ (by omega), sqK, if_pos (by decide), if_pos (by decide)]
    by_cases c' : n = 127
    · subst c'; rw [rd_wr_ne c, inv, if_neg (by decide), sqK, if_pos (by decide), if_neg (by decide), if_neg (by decide), Zp.val_zero]
    · rw [rd_wr_ne c, inv, if_pos (by omega)]⟩
  clear inv
  vc_step 1
  vc_call kkSt O X1 ba 696104 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o1, w1⟩ := h_j_st
  have s1 := o1.1
  vc_call kkSt O X1 o1.2.1 873680 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o2, w2⟩ := h_j_st
  have s2 := o2.1
  vc_call keyGam_spec O sg o2.2.1 (by omega) (W8.cast (kpKeep o2 (kpKeep o1 hw (by omega)) (by omega)) (by omega))
  have G2 : IsV g 256 (gamW sh zz) := h_j_keyGam
  have b2 : Bnd g 16291530649 := G2.bnd
  vc_call kkSt O (G2.slice (o := 1) (m := 127) (by omega)) o2.2.1 697128 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o3, w3⟩ := h_j_st
  have s3 := o3.1
  vc_call kkSt O (G2.slice (o := 1) (m := 127) (by omega)) o3.2.1 874704 (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o4, w4⟩ := h_j_st
  have s4 := o4.1
  vc_call kkSt1 O (G2.2 0 (by decide)) o4.2.1 1200072 (by omega) (by omega) (by omega)
  obtain ⟨o5, w5⟩ := h_j_st8
  vc
  have q : ∀ j, j < 127 → gamW sh zz (1 + j) = sqK sh zz (128 + j) := fun j _ => by
    rw [sqK, if_neg (by omega), show 128 + j - 127 = 1 + j by omega]
  refine ⟨((((((KFr.refl (S := fun u => (696104 ≤ u ∧ u < 698144) ∨ (873680 ≤ u ∧ u < 875720) ∨ (1200072 ≤ u ∧ u < 1200080)) ba).step o1
    fun _ _ _ => by omega).step o2 fun _ _ _ => by omega).step o3 fun _ _ _ => by omega).step o4 fun _ _ _ => by omega).step o5
    fun _ _ _ => by omega).only fun n hn => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hn
      omega, ?_, ?_, w5.cast (by omega)⟩
  · exact W8.cast (W8.cat (n := 128) (m := 127) (kpKeep o5 (kpKeep o4 (kpKeep o3 (kpKeep o2 w1 (by omega)) (by omega)) (by omega)) (by omega))
      (kpKeep o5 (kpKeep o4 w3 (by omega)) (by omega)) (by omega) (fun _ _ => rfl) q) (by omega)
  · exact W8.cast (W8.cat (n := 128) (m := 127) (kpKeep o5 (kpKeep o4 (kpKeep o3 w2 (by omega)) (by omega)) (by omega))
      (kpKeep o5 w4 (by omega)) (by omega) (fun _ _ => rfl) q) (by omega)
end Threshold.JPf
