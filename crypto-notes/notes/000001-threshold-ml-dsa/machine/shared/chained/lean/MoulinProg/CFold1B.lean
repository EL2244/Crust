import MoulinProg.CFold1A
/-! The factors of one column. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

/-- The weights of the pieces before column p. -/
def Wst (D : RowD) (γ : EP) (w ix : Vec) (p : Nat) : Prop := w.size = 7776 ∧ ix.size = 972 ∧ ∀ j, j < 972 →
  IsE XP (slice w (8 * j) 8) (scE * γ ^ (D.w0 + rd ix j)) ∧ (D.m * j + p < D.n → rd ix j ≤ D.ι (D.m * j + p))
noncomputable def RowD.yb (D : RowD) (t : Nat) : FP := if t < D.n then D.v t else 0
noncomputable def RowD.yt (D : RowD) (t : Nat) : EP := if D.n ≤ t ∧ t < D.n + D.nt then D.ty (t - D.n) else 0
theorem RowD.y_eq (D : RowD) (t : Nat) : D.y t = XP.emb (D.yb t) + D.yt t := by
  unfold RowD.y RowD.yb RowD.yt
  by_cases a : t < D.n
  · rw [if_pos a, if_pos a, if_neg (by omega)]; grind
  · rw [if_neg a, if_neg a, XP.hom.zero]
    by_cases b : t < D.n + D.nt
    · rw [if_pos b, if_pos (by omega)]; grind
    · rw [if_neg b, if_neg (by omega)]; grind
theorem c_cancel {r s a b : FP} (hs : s ≠ 0) (h : r * s = a * (s * b)) : r = a * b := by grind
theorem c_dist (f x a b : EP) : f + x * a + x * b = f + x * (a + b) := by grind
theorem c_dist0 (f x a : EP) : f + x * a = f + x * (a + 0) := by grind
theorem c_comm (a b : EP) : a * b = b * a := by grind
theorem c_zeros : IsE XP (zeros 8) 0 := ⟨by rw [size_zeros, dimP], fun k hk => by show _ = (XP.coord 0 k).val; rw [rd_zeros, XP.coord_zero k hk]; rfl⟩
/-- Row j of x is put, and the rows before it stay. -/
theorem rows_put {x s : Vec} {j : Nat} {F : Nat → EP} (sx : x.size = 7776) (hj : j < 972) (h : ∀ i, i < j → IsE XP (slice x (8 * i) 8) (F i))
    (hs : IsE XP s (F j)) : ∀ i, i < j + 1 → IsE XP (slice (splice x (8 * j) s) (8 * i) 8) (F i) := fun i hi => by
  have s8 : s.size = 8 := hs.1.trans dimP
  by_cases e : i = j
  · subst e; rw [slice_splice_same s8 (by omega)]; exact hs
  · rw [slice_splice_out (by omega)]; exact h i (by omega)

variable (O : Oracle) {D : RowD} {sx tl q : Vec} (H : RowOk D sx tl q)
include H
theorem right_spec {y : Vec} {p : Nat} (sy : y.size = 7776) (hp : p < 4096) :
    j_right.Does O [p] [y, tl, q] fun _ out => (out 0).size = 7776 ∧ RowsE (out 0) 972 fun j => D.yt (D.m * j + p) := by
  obtain ⟨q7, q8, q9, q11⟩ := H.par
  obtain ⟨m1, m2, nn, nt, w0⟩ := H.sizes
  obtain ⟨st, tt⟩ := H.tail
  obtain ⟨l, hl, -⟩ := H.seg
  have sq := hl.size
  vc_start
  vc_for ∀ i, i < j → IsE XP (slice y (8 * i) 8) (D.yt (D.m * i + p))
  · intro i hi; omega
  · have mj : rd q 11 * j ≤ 2559 * 972 := Nat.mul_le_mul (by omega) (by omega)
    vc_step 1
    rw [q11] at ht
    vc_split
    · have r := (tt (t - D.n) (by omega)).2
      rw [← q7] at r
      vc
      refine rows_put (by omega) (by omega) inv ?_
      rw [RowD.yt, ← ht, if_pos (by omega), ← q7]; exact r
    · vc
      refine rows_put (by omega) (by omega) inv ?_
      rw [RowD.yt, ← ht, if_neg (by omega), size_slice (by omega)]; exact c_zeros
  · vc
    exact ⟨by omega, RowsE.of_rows (by omega) fun k hk => inv k (by omega)⟩

theorem left_spec {x w ix xb g gam : Vec} {γ : EP} {p : Nat} (sx' : x.size = 7776) (hw : Wst D γ w ix p) (sb : xb.size = 7776)
    (hb : ∀ j, j < 972 → rd xb (8 * j + p % 8) = (if D.m * j + p < D.n then D.u (D.m * j + p) else 0).val) (hg : IsW g (scE * γ))
    (hγ : IsE XP gam γ) (hp : p < 4096) : j_left.Does O [p] [x, w, ix, xb, tl, g, gam, q] fun r out => (out 0).size = 7776 ∧
      RowsE (out 0) 972 (fun j => D.x γ (D.m * j + p)) ∧ Wst D γ (out 1) (out 2) (p + 1) ∧ r ≤ 1 ∧
      (r ≠ 1 → ∀ j, j < 972 → D.yt (D.m * j + p) = 0) := by
  obtain ⟨q7, q8, q9, q11⟩ := H.par
  obtain ⟨m1, m2, nn, nt, w0⟩ := H.sizes
  obtain ⟨st, tt⟩ := H.tail
  obtain ⟨l, hl, -⟩ := H.seg
  have sq := hl.size
  obtain ⟨sw, si, hw⟩ := hw
  have sg := hg.1
  have sa : gam.size = 8 := hγ.1.trans dimP
  vc_start
  vc_step 1
  vc_for (∀ i, i < j → IsE XP (slice x (8 * i) 8) (D.x γ (D.m * i + p))) ∧ wide ≤ 1 ∧ (wide ≠ 1 → ∀ i, i < j → D.yt (D.m * i + p) = 0) ∧
    ∀ i, i < 972 → IsE XP (slice w (8 * i) 8) (scE * γ ^ (D.w0 + rd ix i)) ∧
      (D.m * i + (p + if i < j then 1 else 0) < D.n → rd ix i ≤ D.ι (D.m * i + (p + if i < j then 1 else 0)))
  · exact ⟨fun i hi => by omega, by omega, fun _ i hi => by omega, fun i hi => by simpa using hw i hi⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have mj : rd q 11 * j ≤ 2559 * 972 := Nat.mul_le_mul (by omega) (by omega)
    have jn : j < 972 := by omega
    have keep : ∀ i, i < 972 → ¬ (i = j ∧ D.m * j + p < D.n) → IsE XP (slice w (8 * i) 8) (scE * γ ^ (D.w0 + rd ix i)) ∧
        (D.m * i + (p + if i < j + 1 then 1 else 0) < D.n → rd ix i ≤ D.ι (D.m * i + (p + if i < j + 1 then 1 else 0))) := fun i hi hn => by
      refine ⟨(i4 i hi).1, ?_⟩
      by_cases e : i = j
      · subst e; intro _; omega
      · have := (i4 i hi).2
        by_cases e' : i < j
        · rw [if_pos e'] at this; rw [if_pos (by omega)]; exact this
        · rw [if_neg e'] at this; rw [if_neg (by omega)]; exact this
    vc_step 1
    rw [q11] at ht
    vc_split
    · have tn : t < D.n := by omega
      have w1 := (i4 j jn).1
      have w2 := (i4 j jn).2
      rw [if_neg (Nat.lt_irrefl _), Nat.add_zero, ← ht] at w2
      have ib := (H.mono (Nat.le_refl t) tn).2
      vc_call wnext_spec O H w1 hg hγ tn (w2 tn)
      obtain ⟨r1, r2⟩ := h_j_wnext
      have r3 : IsE XP w' (scE * γ ^ (D.w0 + D.ι t)) := by
        have := w2 tn
        rw [show D.w0 + D.ι t = D.w0 + rd ix j + (D.ι t - rd ix j) by omega, Lean.Grind.Semiring.pow_add, ← Lean.Grind.Semiring.mul_assoc]; exact r2
      have s8 : w'.size = 8 := r3.1.trans dimP
      have hb1 := hb j jn
      rw [← ht, if_pos tn] at hb1
      have hb2 : rd xb (8 * j + p % 8) < 16291530649 := by rw [hb1]; exact val_lt _
      have bw : Bnd w' 16291530649 := IsV.bnd r3
      vc_step 2
      have ba : a < 2 ^ 42 := by rw [ha]; exact Nat.lt_trans hb2 (by decide)
      vc_for (∀ z, z < 8 * j → rd x z = rd x₀ z) ∧ ∀ c, 8 * j + c < k → rd x (8 * j + c) = (XP.coord (D.x γ t) c).val
      · exact ⟨fun _ _ => rfl, fun c hc => by omega⟩
      · obtain ⟨k, rfl⟩ : ∃ i, k = 8 * j + i := ⟨k - 8 * j, by omega⟩
        have rw' : rd (splice w (8 * j) w') (8 * j + k) = rd w' k := rd_splice_add (by omega) (by omega)
        have bk := bw k
        vc
        refine ⟨fun z hz => by rw [rd_wr_ne (by omega)]; exact inv.1 z hz, fun c hc => ?_⟩
        rw [rd_wr]; split
        · have e : c = k := by omega
          subst e
          have d : c < XP.dim := by rw [dimP]; omega
          first | (have hm := h_j_montw) | (have hm := h_j_montp)
          have a0 := hm.2
          rw [← val_nat (p := Fields.P) hm.1]
          refine congrArg _ ?_
          have n0 := sc_ne Md.P
          have u : (nat (rd w' c) : FP) = sc Fields.P * XP.coord (γ ^ (D.w0 + D.ι t)) c := by rw [IsV.get r3 d, nat_val, scE, XP.coord_smul _ _ _ d]
          rw [RowD.x, if_pos tn, c_comm, XP.coord_smul _ _ _ d]
          rw [u, ha, show p % 2 ^ 3 = p % 8 from rfl, hb1, nat_val] at a0
          exact c_cancel n0 a0
        · exact inv.2 c (by omega)
      · vc
        refine ⟨fun i hi => ?_, i2, fun h i hi => ?_, fun i hi => ?_⟩
        · by_cases e : i = j
          · subst e
            rw [← ht]
            exact ⟨by rw [size_slice (by omega), dimP], fun c hc => by rw [dimP] at hc; rw [rd_slice_lt hc]; exact inv.2 c (by omega)⟩
          · rw [slice_congr (by omega) fun c hc => inv.1 _ (by omega)]; exact i1 i (by omega)
        · by_cases e : i = j
          · subst e; rw [RowD.yt, if_neg (by omega)]
          · exact i3 h i (by omega)
        · by_cases e : i = j
          · subst e
            rw [slice_splice_same s8 (by omega), rd_wr_same (by omega), r1, if_pos (by omega)]
            exact ⟨r3, fun h => (H.mono (by omega) h).1⟩
          · rw [slice_splice_out (by omega), rd_wr_ne e]; exact keep i hi fun h => e h.1
    · vc_split
      · have r := (tt (t - D.n) (by omega)).1
        rw [← q7] at r
        vc
        refine ⟨rows_put (by omega) (by omega) i1 ?_, by omega, fun h => absurd (by omega) h, fun i hi => keep i hi (by omega)⟩
        rw [RowD.x, ← ht, if_neg (by omega), if_pos (by omega), ← q7]; exact r
      · vc
        refine ⟨rows_put (by omega) (by omega) i1 ?_, i2, fun h i hi => ?_, fun i hi => keep i hi (by omega)⟩
        · rw [RowD.x, ← ht, if_neg (by omega), if_neg (by omega), size_slice (by omega)]; exact c_zeros
        · by_cases e : i = j
          · subst e; rw [RowD.yt, if_neg (by omega)]
          · exact i3 h i (by omega)
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    vc
    refine ⟨by omega, RowsE.of_rows (by omega) fun k hk => i1 k (by omega), ⟨by omega, by omega, fun i hi => ?_⟩, i2, fun h i hi => i3 h i (by omega)⟩
    have := i4 i hi
    rwa [if_pos (by omega)] at this
end Threshold.JPf
