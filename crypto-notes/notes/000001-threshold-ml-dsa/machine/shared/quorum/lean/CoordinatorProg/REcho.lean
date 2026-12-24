import CoordinatorProg.REchoA
/-! Parts of calls. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {D : PhaseCoord} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
variable (H : Hd o s hd) {y : Nat} (B : Blank out y)
include H B
theorem vec_spec (L : Lists s D cb) (hk : k < 5) (hu : u < s.S.length) (hy : y + 53 ≤ 12288) : r_vec.Does O [k, u, y] [out, cb, hd] fun r z =>
    Put out (z 0) y (encV ((common s D k).ents (s.at u))) r ∧ r ≤ y + 53 := by
  have sh := H.size
  have bh := H.bnd
  have so := B.1
  have sc := L.1
  have bc := L.2.1
  have w := H.ok.2.2.1
  obtain ⟨l1, l2, -⟩ := H.sizes.2.2.2.1 k
  obtain ⟨r1, r2⟩ := L.row H hk (u := u + 1) (by omega)
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  have lp : lenP (s.len k) ≤ 45 := by unfold lenP; omega
  rw [ec_ent (H.mem hu).1, ec_vec _ (by rw [length_tab]; omega), length_tab]
  rw [show ptAt s (u + 1) = ptP (s.at u) from if_neg (by omega)] at r1
  have ls := len_spec O H (k := k)
  generalize s.len k = N at *
  vc_start
  vc_call ls
  subst h_r_size
  vc_call j_lenp.spec O _ (show n < 2 ^ 32 by omega)
  vc_call ld_spec O Md.P (a := Lang.zeros n) size_zeros r1 bc.slice (by omega)
  vc_step 1
  vc_call pack_spec O Md.P (a := v') (s := slice out (y + 8) l) h_j_ld (by rw [size_slice (by omega), lenZ_P, h_j_lenp]) (by omega)
  vc
  rw [encZ_P] at h_j_pack
  have p0 := B.mid (z := y) (m := 0) (n := 7) (v := n) rfl (by omega) (by omega)
  have p1 := (B.put p0).splice sz_out' (by omega) (Pf.bnd_of_bytes h_j_pack (encZ_P _ ▸ encZ_bytes _))
  exact ⟨(p0.trans p1).cast (by rw [h_j_pack]) rfl, by omega⟩
theorem common_spec (L : Lists s D cb) (hk : k < 5) (hy : y ≤ 4) : r_common.Does O [k, y] [out, cb, hd] fun r z =>
    Put out (z 0) y (encC (common s D k)) r ∧ y + 11 ≤ r ∧ r ≤ y + 6923 := by
  have sh := H.size
  have bh := H.bnd
  have so := B.1
  have sc := L.1
  have w := H.ok.2.2.1
  have n4 := H.nums.2.2.2.2.1
  have p0 := B.mid (z := y + 8) (n := 1) (v := s.S.length) rfl (by omega) (by omega)
  rw [ec_common H]
  vc_start
  vc
  rw [n4]
  have B0 := (B.put p0).mono (e := y) (by omega)
  vc_for Put out₀ out y₀ ((s.S.take u).flatMap fun z => [z.val] ++ encV ((common s D k).ents z)) y ∧ y ≤ y₀ + 54 * u
  · exact ⟨B0.nil (by omega), by omega⟩
  · obtain ⟨i1, i2⟩ := inv
    have hu : u < s.S.length := by omega
    have pl := H.place u hu
    have p1 := (B0.put i1).wr (v := rd hd (384 + u)) (by omega) (bh _)
    vc_step 1
    vc_call vec_spec O H ((B0.put i1).put p1) L hk hu (by omega)
    vc
    rw [H.take hu, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← pl]
    exact ⟨i1.trans (p1.trans h_r_vec.1), by omega⟩
  · obtain ⟨i1, i2⟩ := inv
    vc
    rw [n4, List.take_length] at i1
    have := i1.has.2
    exact ⟨((p0.cast rfl (by omega)).trans i1).trans ((B0.put i1).zeros (by omega)), by omega, by omega⟩
variable (S : PartySlots s D sec) (hi : i < s.S.length)
include S hi
theorem slots_spec {c n d : Nat} {t : Place → Bytes} (hn : n ≤ 64 ∧ d ≤ 1 ∧ c ≤ 131584 ∧ y + 127 * (d + n) ≤ 12288)
    (ht : ∀ u, u < s.S.length → u ≠ i → (slice (partySlotOf sec u) (c + n * s.slot (s.at u) (s.at i)) n).toList = t (s.at u)) :
    r_slots.Does O [i, c, n, d, y] [out, sec, hd] fun r z => r ≤ y + 127 * (d + n) ∧ Put out (z 0) y ((s.peers (s.at i)).flatMap fun v =>
      (if d = 1 then [v.val] else []) ++ if (D.partySlot (s.at i)).gave v then t v else Out.zeros n) r := by
  have sh := H.size
  have bh := H.bnd
  have so := B.1
  have ss := S.1
  have bs := S.2.1
  have w := H.ok.2.2.1
  have n4 := H.nums.2.2.2.2.1
  obtain ⟨h1, h2, h3, h4⟩ := hn
  generalize hF : (fun v : Place => (if d = 1 then [v.val] else []) ++ if (D.partySlot (s.at i)).gave v then t v else Out.zeros n) = F
  vc_start
  vc
  vc_for Put out₀ out y₀ ((ecBefore s i u).flatMap F) y ∧ y = y₀ + (ecBefore s i u).length * (d + n)
  · exact ⟨B.nil (by omega), by simp [ecBefore]⟩
  · obtain ⟨i1, i2⟩ := inv
    have hu : u < s.S.length := by omega
    have st := ec_step H hi hu
    vc_split
    · have ne : u ≠ i := by omega
      rw [if_neg ne] at st
      have ln := Nat.mul_le_mul_right (d + n) (ec_len H hi (u + 1))
      rw [st, List.length_append, List.length_singleton, Nat.succ_mul] at ln
      have pl := H.place u hu
      have B1 := B.put i1
      have g := ec_gave H S hi hu
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = out := ⟨_, rfl⟩
      vc_cut Put Z out y (if d = 1 then [(s.at u).val] else []) (y + d)
      · vc
        · rw [if_pos hc, hc, hZ, ← pl]; exact B1.wr (by omega) (bh _)
        · rw [if_neg hc, show d = 0 by omega, hZ]; exact B1.nil (by omega)
      subst hZ
      have B2 := B1.put hcut
      have fin : ∀ q z, Put out z (y + d) q (y + d + n) → q = (if (D.partySlot (s.at i)).gave (s.at u) then t (s.at u) else Out.zeros n) →
          Put out_0 z y_0 ((ecBefore s i (u + 1)).flatMap F) (y + d + n) ∧ y + d + n = y_0 + (ecBefore s i (u + 1)).length * (d + n) := fun q z p e => by
        rw [st, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_singleton, Nat.succ_mul]
        exact ⟨i1.trans ((hcut.trans p).cast (by rw [e, ← hF]) rfl), by omega⟩
      vc_split
      · vc_call slot_spec O H hi hu ne.symm
        obtain ⟨e1, e2⟩ := h_r_slot
        have m1 : n * r_slot_r ≤ 64 * 127 := Nat.mul_le_mul h1 (by omega)
        have e3 := ht u hu ne
        rw [← e1, ← partySlot_slice (by omega), ← Nat.add_assoc] at e3
        have s3 : (slice sec (262144 * u + c + n * r_slot_r) n).size = n := size_slice (by omega)
        have s4 : (slice out (y + d) n).size = n := size_slice (by omega)
        vc
        rw [hy]
        exact fin _ _ (B2.splice s3 (by omega) bs.slice) (e3.trans (if_pos (g.1 hc)).symm)
      · vc
        rw [hy]
        exact fin _ _ (B2.zeros (by omega)) (if_neg fun e => hc (g.2 e)).symm
    · vc
      rw [st, if_pos (by omega), List.append_nil]
      exact ⟨i1, i2⟩
  · obtain ⟨i1, i2⟩ := inv
    vc
    have ln := Nat.mul_le_mul_right (d + n) (ec_len H hi (rd hd 4))
    rw [n4, ec_end] at i1
    exact ⟨by omega, i1⟩
theorem echo_spec (L : Lists s D cb) (hk : k < 2) (hy : y ≤ 4) : r_echo.Does O [i, k, y] [out, sec, cb, hd] fun r z =>
    Put out (z 0) y (echo s D k (s.at i) []) r ∧ r ≤ 11200 := by
  have sh := H.size
  have bh := H.bnd
  have so := B.1
  have sc := L.1
  have w := H.ok
  have n4 := H.nums.2.2.2.2.1
  rw [ec_echo H hi, List.append_nil]
  vc_start
  vc_call common_spec O H B L (by omega) hy
  vc_step 1
  obtain ⟨p0, a1, a2⟩ := h_r_common
  rw [n4]
  have p1 := (B.put p0).mid (z := y + 22) (n := 1) (v := s.S.length - 1) rfl (by omega) (by omega)
  vc_call slots_spec O H (y := y + 24) ((B.put p0).put p1) S hi (c := 98304 + 4096 * k) (n := 32) (d := 1) (t := fun v => etag s D k v (s.at i))
    (by omega) (fun u hu ne => by
      have := H.slot hi hu ne.symm
      exact ((S.2.2 u hu).data.tags k hk).slab (by split at this <;> omega) (by rw [(S.2.2 u hu).data.size]; omega))
  vc
  exact ⟨(p0.trans p1).trans h_r_slots.2, by omega⟩
theorem terms_spec (L : Lists s D cb) (hj : j < 3) (hy : y = 4) : r_terms.Does O [i, j] [out, sec, cb, hd] fun r z => r ≤ 6300 ∧
    Put out (z 0) 4 (encP ((s.peers (s.at i)).flatMap fun v => (val D (2 + j) (ptP v)).headD 0 ::
      if (D.partySlot (s.at i)).gave v then term s D (s.at i) j v else List.replicate 10 0)) r := by
  have sh := H.size
  have bh := H.bnd
  have so := B.1
  have sc := L.1
  have bc := L.2.1
  have ss := S.1
  have bs := S.2.1
  have w := H.ok
  have n4 := H.nums.2.2.2.2.1
  have fp : FermatPrime 16291530649 := inferInstanceAs (FermatPrime Fields.P)
  obtain ⟨z1, z2, -⟩ := H.sizes
  subst hy
  generalize hF : (fun v : Place => (val D (2 + j) (ptP v)).headD 0 :: if (D.partySlot (s.at i)).gave v then term s D (s.at i) j v else List.replicate 10 0) = F
  vc_start
  vc
  vc_for c = ((ecBefore s i u).flatMap F).length ∧ c = 11 * (ecBefore s i u).length ∧ ∀ z, rd v z = (((ecBefore s i u).flatMap F).getD z 0).val
  · exact ⟨rfl, rfl, fun z => rd_zeros⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have hu : u < s.S.length := by omega
    have st := ec_step H hi hu
    vc_split
    · have ne : u ≠ i := by omega
      rw [if_neg ne] at st
      have ln := ec_len H hi (u + 1)
      rw [st, List.length_append, List.length_singleton] at ln
      have g := ec_gave H S hi hu
      have hv := L.head H hj (u := u + 1) (by omega)
      rw [show ptAt s (u + 1) = ptP (s.at u) from if_neg (by omega)] at hv
      vc_step 2
      rw [← h_load64.1] at hv
      have fin : ∀ (R : List FP) z, R.length = 10 → R = (if (D.partySlot (s.at i)).gave (s.at u) then term s D (s.at i) j (s.at u) else List.replicate 10 0) →
          rd z c = load64_r → (∀ w, w < 10 → rd z (c + 1 + w) = (R.getD w 0).val) → (∀ w, w < c ∨ c + 11 ≤ w → rd z w = rd v w) →
          c + 11 = ((ecBefore s i (u + 1)).flatMap F).length ∧ c + 11 = 11 * (ecBefore s i (u + 1)).length ∧
            ∀ w, rd z w = (((ecBefore s i (u + 1)).flatMap F).getD w 0).val := fun R z a1 a2 a3 a4 a5 => by
        rw [st, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_append,
          show F (s.at u) = (val D (2 + j) (ptP (s.at u))).headD 0 :: R by rw [a2, ← hF], List.length_cons, List.length_singleton]
        exact ⟨by omega, by omega, ec_grow i1 a1 i3 (a3.trans hv) a4 a5⟩
      vc_split
      · have gv := g.1 hc
        vc_call slot_spec O H hi hu ne.symm
        obtain ⟨e1, e2⟩ := h_r_slot
        vc_call fun z h => ld_spec O Md.P (a := z) h (ec_term H S hi hu hj e1 e2) bs.slice (by decide)
        vc
        rw [hc]
        refine fin _ _ (length_tab ..) (if_pos gv).symm ?_ (fun w hw => ?_) fun w hw => ?_
        · rw [rd_splice_out (by omega), rd_wr_same (by omega)]
        · rw [rd_splice_add (by omega) (by rw [size_wr]; omega)]; exact h_j_ld.get hw
        · rw [rd_splice_out (by omega), rd_wr_ne (by omega)]
      · have gv := mt g.2 hc
        vc
        rw [hc]
        refine fin _ _ List.length_replicate (if_neg gv).symm (rd_wr_same (by omega)) (fun w hw => ?_) fun w hw => rd_wr_ne (by omega)
        rw [rd_wr_ne (by omega), i3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), List.getElem?_replicate, if_pos hw]
        rfl
    · vc
      rw [st, if_pos (by omega), List.append_nil]
      exact ⟨i1, i2, i3⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have ln := ec_len H hi (rd hd 4)
    rw [n4, ec_end] at i1 i3
    generalize (s.peers (s.at i)).flatMap F = Z at i1 i3
    vc_call j_lenp.spec O _ (show c < 2 ^ 32 by omega)
    have lp : l ≤ 6290 := by rw [h_j_lenp]; unfold lenP; omega
    vc_call pack_spec O Md.P (a := slice v 0 c) (s := slice out 4 l) (f := (Z.getD · 0))
      ⟨size_slice (by omega), fun z hz => by rw [rd_slice_lt hz, Nat.zero_add, i3]⟩ (by rw [size_slice (by omega), lenZ_P, h_j_lenp]) (by omega)
    vc
    rw [encZ_P, i1, ← eq_tab rfl] at h_j_pack
    exact ⟨by omega, (B.splice sz_out' (by omega) (Pf.bnd_of_bytes h_j_pack (encZ_P _ ▸ encZ_bytes _))).cast h_j_pack rfl⟩
end Threshold.RPf
