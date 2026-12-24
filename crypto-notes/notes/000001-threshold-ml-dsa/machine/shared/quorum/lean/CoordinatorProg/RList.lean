import CoordinatorProg.RListA
/-! Lists. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem lw_pts {y : Vec} (H : Hd o s hd) (hu : u < s.S.length) (sy : y.size = 129) (h : ∀ v, v ≤ u → rd y v = (ptAt s v).val) :
    ∀ v, v ≤ u + 1 → rd (wr y (u + 1) (rd hd (384 + u) + 1)) v = (ptAt s v).val := fun v hv => by
  have := H.ok
  by_cases e : v = u + 1
  · subst e; rw [rd_wr_same (by omega)]; exact (H.pt hu).1.symm
  · rw [rd_wr_ne e]; exact h v (by omega)
variable (H : Hd o s hd) (S : PartySlots s D sec) (hk : k < 5)
include H S hk
theorem solve_spec (hx : x.size = 10320 ∧ Bnd x 256) : r_solve.Does O [k] [x, sec, hd] fun r out => (out 0).size = 10320 ∧ Bnd (out 0) 256 ∧
    match decode ptP s.f (2 * s.f + 1) (s.len k) (s.S.filter (has D k ·)) (entry s D k) with
    | none => r = 0 ∧ out 0 = x
    | some c => r = 1 ∧ ListAt s { D with C := upd D.C k (some c) } k (out 0) 0 := by
  obtain ⟨-, -, p2, -, p4, -⟩ := H.nums
  have ok := H.ok
  have ln := H.sizes.2.2.2.1 k
  have ea := lw_entAt H hk
  have ss := S.1
  have bs := S.2.1
  have sh := H.size
  have bh := H.bnd
  obtain ⟨c, rfl⟩ : ∃ c, c = x := ⟨_, rfl⟩
  obtain ⟨sc, bc⟩ := hx
  vc_start
  vc_call len_spec O H
  vc_call entat_spec O hk
  vc
  vc_for m ≤ u ∧ m = ((s.S.take u).filter (has D k ·)).length ∧ Heap a x ptP ((s.S.take u).filter (has D k ·)) n (entry s D k) ∧
    ∀ v, v ≤ u → rd y v = (ptAt s v).val
  · exact ⟨Nat.le_refl _, rfl, nofun, fun v hv => by rw [Nat.le_zero.1 hv, rd_zeros]; exact Zp.val_zero.symm⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    have hu : u < s.S.length := by omega
    have y1 := lw_pts H hu sz_y i4
    have nm : n * m + n ≤ 1280 := by have := Nat.mul_le_mul (show n ≤ 10 by omega) (show m ≤ 127 by omega); omega
    rw [lw_filter H hu]
    vc_step 1
    vc_call has_spec O H S hk hu
    vc_split
    · have w1 := (lw_entry H S hk hu).1
      rw [← h_r_size, ← h_r_entat] at w1
      vc_call fun (b : Vec) (h1 : b.size = n) => ld_spec O Md.P h1 w1.2.2 w1.2.1 (by omega)
      vc
      rw [if_pos (decide_eq_true (bit_eq_one.1 (h_r_has ▸ hc)))]
      exact ⟨by omega, by rw [List.length_append, ← i2]; exact hm, i3.snoc i2 h_j_ld (by omega) (by omega) (H.pt hu).1.symm, y1⟩
    · vc
      rw [if_neg (by simpa using fun z => hc (h_r_has.trans (bit_pos z))), List.append_nil]
      exact ⟨by omega, i2, i3, y1⟩
  · obtain ⟨i1, i2, i3, i4⟩ := inv
    rw [List.take_of_length_le (by omega)] at i2 i3
    have mn : m * n ≤ 1280 := by have := Nat.mul_le_mul (show m ≤ 128 by omega) (show n ≤ 10 by omega); omega
    have wn : (w + 1) * n ≤ 1290 := by have := Nat.mul_le_mul (show w + 1 ≤ 129 by omega) (show n ≤ 10 by omega); omega
    obtain ⟨g1, g2⟩ := i3.grid i2 (by omega) (by omega)
    have mem : ∀ i ∈ s.S.filter (has D k ·), ptP i ≠ 0 ∧ (entry s D k i).length = n := fun i hi => by
      obtain ⟨u, hu, rfl⟩ := H.pos (List.mem_filter.1 hi).1
      exact ⟨(H.pt hu).2.2.1, h_r_size ▸ (lw_entry H S hk hu).2 (of_decide_eq_true (List.mem_filter.1 hi).2)⟩
    have hy : IsV (slice y 0 (w + 1)) (w + 1) (ptAt s) := ⟨size_slice (by omega), fun v hv => by
      rw [rd_slice_lt hv, Nat.zero_add]; exact i4 v (by omega)⟩
    vc_call sift_spec O Md.P (d := f) (need := 2 * f + 1) (H.nodup.2.1.filter _) (fun i hi => (mem i hi).1) (by omega) (fun i hi => (mem i hi).2)
      (by omega) (by omega) g2 g1
    obtain ⟨-, -, -, r0, r1⟩ := h_r_sift
    rw [← h_r_size, ← p2, ← hf]
    cases hd : decode ptP f (2 * f + 1) n (s.S.filter (has D k ·)) (entry s D k) with
    | none =>
      have := r0.2 hd
      vc_split
      · omega
      · vc
        exact ⟨sc, bc, bit_neg (by omega), rfl⟩
    | some g =>
      have rn : r ≠ 0 := fun z => by rw [r0.1 z] at hd; cases hd
      vc_split
      · vc_call fun (b : Vec) (h1 : b.size = (w + 1) * n) => all_spec O Md.P (r1 g hd).1 hy h1 (by omega) (by omega) (by omega)
        vc_call fun (b : Vec) (h1 : b.size = 8 * ((w + 1) * n)) => st_spec O Md.P h_r_all h1 (by omega)
        vc
        refine ⟨by rw [size_splice, sc], bc.splice h_j_st.2.1, bit_pos rn, fun g' e z => ?_, fun u hu => ?_⟩
        · cases (show some g = some g' from (if_pos rfl : upd D.C k (some g) k = _).symm.trans e)
          exact h_r_size ▸ decode_len hd z
        · have l : n * u + n ≤ (w + 1) * n := by
            rw [Nat.mul_comm (w + 1), ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          have q := ((h_j_st.2.2.splice (a := c) (u := 0) (by omega)).sub (k := n * u) l)
          rw [← h_r_size, Nat.mul_assoc]
          refine q.congr fun t ht => ?_
          rw [(lp_row_div ht).1, (lp_row_div ht).2]
          simp only [val, upd, if_true, Option.map_some, Option.getD_some]
      · exact absurd rn hc
theorem list_spec (L : Lists s D cb) (G : St s D st) : r_list.Does O [k] [sec, cb, st, hd] fun _ out =>
    PartySlots s (sift s D k) (out 0) ∧ Lists s (sift s D k) (out 1) ∧ St s (sift s D k) (out 2) := by
  obtain ⟨-, -, p2, -, p4, -⟩ := H.nums
  have ok := H.ok
  have ln := H.sizes.2.2.2.1 k
  have ea := lw_entAt H hk
  have ss := S.1
  have sh := H.size
  have bh := H.bnd
  have sc := L.1
  have bc := L.2.1
  have sg := G.size
  have bg := G.bnd
  have kn := G.known.1 k hk
  obtain ⟨y, hy⟩ : ∃ y, y = (D.C k).or (decode ptP s.f (2 * s.f + 1) (s.len k) (s.S.filter (has D k ·)) (entry s D k)) := ⟨_, rfl⟩
  vc_start
  vc_cut Lists s { D with C := upd D.C k y } cb ∧ St s { D with C := upd D.C k y } st
  · vc_split
    · have n0 : D.C k = none := by cases e : D.C k with | none => rfl | some _ => rw [e] at kn; rw [kn] at hc; cases hc
      rw [n0, Option.none_or] at hy
      vc_call solve_spec O H S hk (x := slice cb (10320 * k) 10320) ⟨size_slice (by omega), bc.slice⟩
      obtain ⟨q1, q2, q3⟩ := h_r_solve
      rw [← hy] at q3
      cases y with
      | none =>
        obtain ⟨q3, q4⟩ := q3
        vc
        refine ⟨?_, G.known' hk (show _ = 0 by omega)⟩
        rw [q4, splice_slice]; exact L.of (by rw [← n0]; exact lw_upd D k)
      | some c =>
        obtain ⟨q3, q4⟩ := q3
        vc
        exact ⟨L.set H hk ⟨q1, q2⟩ q4, G.known' hk (show _ = 1 by omega)⟩
    · obtain ⟨c, e⟩ : ∃ c, D.C k = some c := by cases e : D.C k with | some c => exact ⟨c, rfl⟩ | none => rw [e] at kn; exact absurd kn hc
      rw [e, Option.some_or, ← e] at hy
      vc
      rw [hy, lw_upd]; exact ⟨L, G⟩
  · obtain ⟨L', G'⟩ := hcut
    have k1 : rd st (8 + k) = y.isSome.toNat := (G'.known.1 k hk).trans (congrArg (·.isSome.toNat) (if_pos rfl : upd D.C k y k = y))
    have bc' := L'.2.1
    unfold sift
    dsimp only
    rw [← hy]
    cases y with
    | none =>
      have n0 : D.C k = none := (Option.or_eq_none_iff.1 hy.symm).1
      rw [← n0, lw_upd] at L' G'
      vc_split
      · rw [k1] at hc; cases hc
      · vc
        exact ⟨S, L', G'⟩
    | some c =>
      vc_split
      · vc_call len_spec O H
        vc_step 1
        vc_call entat_spec O hk
        vc_for PartySlots s (D.brand (s.S.take u) fun i => has D k i ∧ entry s D k i ≠ c (ptP i)) sec
        · exact lw_start S _
        · have hu : u < s.S.length := by omega
          have w1 := lw_entry H inv hk hu
          have w2 := L'.row H hk (u := u + 1) hu
          have hs := has_spec O H inv hk hu
          have bs := inv.2.1
          have lc := (L'.2.2 k hk).1 c (if_pos rfl) (ptP (s.at u))
          unfold has at hs w1
          unfold Out.entry at w1
          rw [lw_partySlot H hu] at hs w1
          have en : 8 * s.len k = n := by omega
          rw [en] at w1 w2
          rw [← h_r_entat] at w1
          have eq := lw_words (n := s.len k) ⟨w1.1.1.trans en.symm, w1.1.2⟩ ⟨size_slice (by omega) |>.trans en.symm, bc'.slice, w2.1⟩
          vc_call hs
          vc_step 1
          have key : r_has_r = 1 ∧ same_r = 0 ↔ has D k (s.at u) ∧ entry s D k (s.at u) ≠ c (ptP (s.at u)) := by
            rw [h_r_has, h_same, lw_one, bit_eq_zero, eq]
            refine and_congr_right fun z => not_congr ?_
            rw [Out.entry, lw_ext (z := 0) (w1.2 z) lc]
            simp only [val, upd, if_true, Option.map_some, Option.getD_some, ptAt, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          vc_split
          · vc
            exact lw_yes H hu inv (key.1 hc)
          · vc
            exact lw_no H hu inv fun z => hc (key.2 z)
        · vc
          rw [List.take_of_length_le (by omega)] at inv
          refine ⟨inv.congr fun u _ => ?_, L'.of rfl, G'.partySlot _⟩
          dsimp only
          refine lw_brand ?_
          simp only [List.mem_filter, decide_eq_true_eq, and_assoc]
      · exact absurd k1 hc
end Threshold.RPf
