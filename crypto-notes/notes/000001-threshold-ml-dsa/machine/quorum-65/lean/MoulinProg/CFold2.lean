import MoulinProg.CFold2A
import MoulinProg.CDen
/-! The second fold at all its points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

/-- The coefficients of X j, then those of Y j. -/
noncomputable def twoE (X Y : Nat → EP) (j k : Nat) : FP := if k < 12 then XP.coord (X j) k else XP.coord (Y j) (k - 12)
theorem c_distinct {n : Nat} (h : n ≤ 10240) : Distinct (nat : Nat → FP) (List.range n) :=
  distinct_nat List.nodup_range fun i hi => by have := List.mem_range.1 hi; show i < 16291530649; omega
theorem thru_far {m y : Nat} (X : Nat → EP) (hy : m + 1 ≤ y) (hP : y < 10240) {k : Nat} (hk : k < 12) : XP.coord (thru m X (natE y)) k =
    lprod (List.range (m + 1)) (fun k => nat (y - k)) *
      lsum (List.range (m + 1)) fun j => (nat (y - j))⁻¹ * (den nat (List.range (m + 1)) j * XP.coord (X j) k) := by
  rw [thru, interp, coord_lsum _ _ hk, ← lsum_mul_left]
  refine lsum_congr fun j hj => ?_
  rw [show lag natE (List.range (m + 1)) j (natE y) = _ from (XP.hom.lag nat _ j (nat y)).symm, XP.coord_smul _ _ _ (by rw [dimP]; exact hk),
    lag_far (List.mem_range.1 hj) hy (by omega)]
  grind
theorem c_halves {r : Vec} {x y : EP} {f : Nat → FP} (h : IsV r 24 f) (e : ∀ k, k < 12 → f k = XP.coord x k ∧ f (12 + k) = XP.coord y k) :
    IsE XP (slice r 0 12) x ∧ IsE XP (slice r 12 12) y := by
  have a := h.slice (o := 0) (m := 12) (by decide)
  have b := h.slice (o := 12) (m := 12) (by decide)
  unfold IsE; rw [dimP]
  exact ⟨a.congr fun k hk => by rw [Nat.zero_add, (e k hk).1], b.congr fun k hk => (e k hk).2⟩

variable (O : Oracle)
theorem fold2_spec {h sx : Vec} {ox oy m c : Nat} {X Y : Nat → EP} (hh : h.size = 122880) (hm : 1 ≤ m ∧ m ≤ 5119) (hx : WE sx ox (m + 1) X)
    (hy : WE sx oy (m + 1) Y) (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40) (hc : c ≤ m) (h0 : ∀ j, c < j → j ≤ m → X j = 0 ∧ Y j = 0) :
    j_fold2.Does O [ox, oy, m, c] [h, sx] fun _ out =>
      (out 0).size = 122880 ∧ RowsE (out 0) (2 * m) fun i => thru m X (pt2 i) * thru m Y (pt2 i) := by
  have hx1 := hx.1
  have hy1 := hy.1
  generalize hG : (fun i => thru m X (pt2 i) * thru m Y (pt2 i)) = G
  have G1 : ∀ j, j ≤ m → j ≠ 1 → G (j - bit (j ≠ 0)) = X j * Y j := fun j h1 h2 => by
    have D : Distinct natE (List.range (m + 1)) := XP.hom.distinct (c_distinct (by omega))
    have e : pt2 (j - bit (j ≠ 0)) = natE j := by
      unfold pt2; congr 1
      by_cases z : j = 0
      · rw [bit_neg (by omega)]; simp [z]
      · rw [bit_pos z, if_neg (by omega)]; omega
    subst hG
    show thru m X _ * thru m Y _ = _
    rw [e, thru, thru, interp_pt D _ (List.mem_range.2 (by omega)), interp_pt D _ (List.mem_range.2 (by omega))]
  have G2 : ∀ e, G (m + e) = thru m X (natE (m + 1 + e)) * thru m Y (natE (m + 1 + e)) := fun e => by
    subst hG
    show thru m X (pt2 _) * thru m Y (pt2 _) = _
    rw [pt2, if_neg (by omega), show m + e + 1 = m + 1 + e by omega]
  clear hG
  vc_start
  vc_for ∀ z, z < k → rd x z = z
  · intro z hz; omega
  · vc
    intro z hz; rw [rd_wr]; split
    · omega
    · exact inv z (by omega)
  have x1 : ∀ o n, o + n ≤ 2 * m + 1 → IsV (slice x o n) n fun k => (nat (o + k) : FP) := fun o n hn =>
    ⟨size_slice (by omega), fun k hk => by
      rw [rd_slice_lt hk, inv _ (by omega)]; exact (val_nat (p := Fields.P) (by show o + k < 16291530649; omega)).symm⟩
  vc_call deni_spec O (n := m + 1) size_zeros size_zeros (by omega)
  obtain ⟨d1, -⟩ := h_j_deni
  have d2 : ∀ j, j ≤ m → rd (splice (zeros 5120) 0 d') j = (sc Fields.P * den nat (List.range (m + 1)) j).val := fun j hj => by
    have := d1.1
    rw [rd_splice_in (by omega) (by omega) (by rw [size_zeros]; omega), Nat.sub_zero, d1.get (show j < m + 1 by omega)]
  have d3 : (splice (zeros 5120) 0 d').size = 5120 := by simp
  generalize splice (zeros 5120) 0 d' = dd at *
  vc_step 1
  vc_call binv_spec O Md.P (x1 1 (2 * m) (by omega)) (size_slice (by omega))
    (fun i hi => nat_ne_zero (by omega) (by show 1 + i < 16291530649; omega)) (by omega)
  obtain ⟨i1, -⟩ := h_j_binv
  have i2 : ∀ z, 1 ≤ z → z ≤ 2 * m → rd (splice x 1 iv') z = (sc Fields.P * (nat z)⁻¹).val := fun z h1 h2 => by
    have := i1.1
    rw [rd_splice_in (by omega) (by omega) (by omega), i1.get (by omega), show 1 + (z - 1) = z by omega]
  have i3 : (splice x 1 iv').size = 10240 := by rw [size_splice]; omega
  have i0 : rd (splice x 1 iv') 0 = 0 := by rw [rd_splice_out (by omega)]; exact inv 0 (by omega)
  generalize splice x 1 iv' = ivv at *
  vc_for ∀ z, 1 ≤ z → z < k → rd x z = (sc Fields.P * (nat z)⁻¹ * nat (2 ^ 17)).val
  · intro z _ hz; omega
  · have b : rd ivv k < 16291530649 := by
      by_cases c : k = 0
      · rw [c, i0]; decide
      · rw [i2 k (by omega) (by omega)]; exact c_val_lt _
    vc_call j_montp.spec O (rd ivv k) 7234573954 (by omega) (by decide)
    vc
    intro z h1 h2
    by_cases c : z = k
    · subst c; rw [rd_wr_same (by omega)]; exact eq_valP h_j_montp.1 (by rw [up17 h_j_montp.2, i2 z h1 (by omega), nat_val])
    · rw [rd_wr_ne c]; exact inv z h1 (by omega)
  have i4 := fun z h1 (h2 : z ≤ 2 * m) => And.intro (i2 z h1 h2) (inv z h1 (by omega))
  have i5 := And.intro i3 sz_x
  generalize hV : (fun z => den nat (List.range (m + 1)) (z / 24) * twoE X Y (z / 24) (z % 24)) = V
  have V1 : ∀ j k, k < 24 → V (24 * j + k) = den nat (List.range (m + 1)) j * twoE X Y j k := fun j k hk => by
    subst hV; show den _ _ _ * twoE _ _ _ _ = _
    rw [show (24 * j + k) / 24 = j by omega, show (24 * j + k) % 24 = k by omega]
  clear hV
  have V0 : ∀ j k, c < j → j ≤ m → k < 24 → V (24 * j + k) = 0 := fun j k h1 h2 hk => by
    rw [V1 j k hk, twoE, (h0 j h1 h2).1, (h0 j h1 h2).2]
    split <;> rw [XP.coord_zero _ (by rw [dimP]; omega)] <;> grind
  vc_for (∀ i, i + 1 < j ∨ i = 0 ∧ 0 < j → IsE XP (slice h (12 * i) 12) (G i)) ∧ Bnd a0 131072 ∧ Bnd a1 131072 ∧
    ∀ z, z < 24 * j → rd a0 z = (V z).val % 2 ^ 17 ∧ rd a1 z = (V z).val / 2 ^ 17
  · exact ⟨fun i hi => by omega, Bnd.zeros (by decide), Bnd.zeros (by decide), fun z hz => by omega⟩
  · obtain ⟨k1, k2, k3, k4⟩ := inv
    vc_call ld_spec O Md.P (size_slice (by omega)) (hx.row (k := j) (by omega)) bs.slice (by decide)
    have l1 := h_j_ld
    have z1 := l1.1
    have z2 : (splice r 0 r').size = 24 := by rw [size_splice]; omega
    have z3 : slice (splice r 0 r') 0 12 = r' := slice_splice_same z1 (by omega)
    generalize splice r 0 r' = r1 at *
    generalize r' = ra at *
    vc_call ld_spec O Md.P (size_slice (by omega)) (hy.row (k := j) (by omega)) bs.slice (by decide)
    have l2 := h_j_ld
    have z4 := l2.1
    have R : IsV (splice r1 12 r') 24 (twoE X Y j) := ⟨by rw [size_splice]; omega, fun k hk => by
      show _ = (twoE X Y j k).val
      unfold twoE; split
      · next e => rw [rd_splice_out (by omega), ← l1.get e, ← z3, rd_slice_lt e, Nat.zero_add]
      · rw [rd_splice_in (by omega) (by omega) (by omega), l2.get (by omega)]⟩
    have R1 := R.1
    generalize splice r1 12 r' = r2 at *
    obtain ⟨h1, h2⟩ := c_halves (x := X j) (y := Y j) R fun k hk => by unfold twoE; rw [if_pos hk, if_neg (by omega), Nat.add_sub_cancel_left]; exact ⟨rfl, rfl⟩
    vc_cut h.size = 122880 ∧ ∀ i, i + 1 < j + 1 ∨ i = 0 ∧ 0 < j + 1 → IsE XP (slice h (12 * i) 12) (G i)
    · vc_split
      · have bl : bit (j ≠ 0) ≤ 1 := bit_le
        have bj : bit (j ≠ 0) ≤ j := by unfold bit; split <;> omega
        vc_call emul_spec O Md.P extOk_P ((size_slice (by omega)).trans dimP.symm) h1 h2
        rw [← G1 j (by omega) (by omega)] at h_j_emul
        have s8 : h'.size = 12 := h_j_emul.1.trans dimP
        vc
        refine ⟨by rw [size_splice]; omega, fun i hi => ?_⟩
        by_cases e : i = j - bit (j ≠ 0)
        · rw [e, slice_splice_same s8 (by omega)]; exact h_j_emul
        · rw [slice_splice_out (by omega)]
          refine k1 i ?_
          unfold bit at e; split at e <;> omega
      · vc
        exact ⟨by omega, fun i hi => k1 i (by omega)⟩
    · obtain ⟨u1, u2⟩ := hcut
      vc_call vscale_spec O Md.P R (d2 j (by omega))
      have r3 := h_j_vscale
      have r4 := r3.1
      vc_for Bnd a0 131072 ∧ Bnd a1 131072 ∧ ∀ z, z < 24 * j + k → rd a0 z = (V z).val % 2 ^ 17 ∧ rd a1 z = (V z).val / 2 ^ 17
      · exact ⟨k2, k3, k4⟩
      · have r5 : rd r k = (V (24 * j + k)).val := by rw [r3.get (show k < 24 by omega), V1 j k (by omega)]
        have r6 : rd r k < 16291530649 := by rw [r5]; exact val_lt _
        vc
        refine ⟨inv.1.wr (by omega), inv.2.1.wr (by omega), fun z hz => ?_⟩
        by_cases e : z = 24 * j + k
        · subst e; rw [rd_wr_same (by omega), rd_wr_same (by omega), r5]; exact ⟨rfl, rfl⟩
        · rw [rd_wr_ne e, rd_wr_ne e]; exact inv.2.2 z (by omega)
      · vc
        exact ⟨u2, inv.1, inv.2.1, fun z hz => inv.2.2 z (by omega)⟩
  obtain ⟨k1, k2, k3, k4⟩ := inv
  vc_call j_up.spec O (p := Fields.P) 1 Md.P (by decide)
  vc_for n < Fields.P ∧ (nat n : FP) = sc Fields.P * lprod (List.range k) fun t => nat (0 + 1 + t)
  · exact ⟨h_j_up.1, h_j_up.2⟩
  · vc_call j_mul.spec O (p := Fields.P) _ _ Md.P inv.1 (by show 1 + k < 16291530649; omega)
    vc
    exact ⟨h_j_mul.1, by rw [h_j_mul.2, inv.2, c_lprod_succ]; grind⟩
  vc_for (∀ i, i < m + e → IsE XP (slice h (12 * i) 12) (G i)) ∧ n < Fields.P ∧
    (nat n : FP) = sc Fields.P * lprod (List.range (m + 1)) fun t => nat (e + 1 + t)
  · exact ⟨fun i hi => k1 i (by omega), inv⟩
  · obtain ⟨IE, n1, n0⟩ := inv
    · have n2 := n0
      rw [c_lprod_rev, lprod_congr (g := fun k => nat (m + 1 + e - k)) fun t ht => by have := List.mem_range.1 ht; congr 1; omega] at n2
      vc_call far_top O (by assumption) (by assumption) (by assumption) i5 k2 k3 k4 i4 hm.2 (by omega) hc V0
      vc_call vscale_spec O Md.P h_j_far (by rw [← n2, val_nat n1])
      obtain ⟨h1, h2⟩ := c_halves (x := thru m X (natE (m + 1 + e))) (y := thru m Y (natE (m + 1 + e))) h_j_vscale fun k hk => by
        rw [thru_far X (by omega) (by omega) hk, thru_far Y (by omega) (by omega) hk]
        constructor <;> refine congrArg _ (lsum_congr fun j _ => ?_)
        · rw [V1 j k (by omega), twoE, if_pos hk]
        · rw [V1 j (12 + k) (by omega), twoE, if_neg (by omega), Nat.add_sub_cancel_left]
      vc_call emul_spec O Md.P extOk_P ((size_slice (by omega)).trans dimP.symm) h1 h2
      rw [← G2 e] at h_j_emul
      have s8 : h'.size = 12 := h_j_emul.1.trans dimP
      have ie := i2 (e + 1) (by omega) (by omega)
      vc_call j_mul.spec O (p := Fields.P) _ _ Md.P n1 (by show e + m + 2 < 16291530649; omega)
      have m1 := h_j_mul
      vc_call j_montp.spec O _ _ (Nat.lt_trans m1.1 (by decide)) (by rw [ie]; exact val_lt _)
      vc
      refine ⟨fun i hi => ?_, h_j_montp.1, cancel_sc Md.P ?_⟩
      · by_cases ce : i = m + e
        · rw [ce, slice_splice_same s8 (by omega)]; exact h_j_emul
        · rw [slice_splice_out (by omega)]; exact IE i (by omega)
      · have sh := dn_shift e (m + 1)
        have z := Lean.Grind.Field.mul_inv_cancel (nat_ne_zero (p := Fields.P) (a := e + 1) (by omega) (by show e + 1 < 16291530649; omega))
        rw [show e + 1 + (m + 1) = e + m + 2 by omega] at sh
        rw [h_j_montp.2, m1.2, n0, ie, nat_val]
        grind
  · vc
    exact ⟨by omega, RowsE.of_rows (by omega) fun k hk => inv.1 k (by omega)⟩
end Threshold.JPf
