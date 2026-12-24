import MoulinProg.KLogA
/-! Contracts: the log and the message of a Reveal. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM MM.Pg Threshold.Lang Threshold.JCode Threshold.Code Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Val Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)

theorem kl_half : (nat 14958002397 : FP) = sc Fields.P * 2⁻¹ := by
  have h : (nat 14958002397 : FP) * 2 = 2 ^ 44 := val_inj (by decide +kernel)
  have e := Lean.Grind.Field.mul_inv_cancel (a := (2 : FP)) fun c => absurd (congrArg Zp.val c) (by decide +kernel)
  rw [sc_P, ← h]
  generalize (2 : FP)⁻¹ = y at e
  generalize (nat 14958002397 : FP) = x
  calc x = x * (2 * y) := by rw [e]; grind
    _ = _ := by grind
theorem kl_pads_D {R : Par} {i : Place} {o : Ops} {rid : Y} {s : Strm} {key : E2E.Vec} {hd ks : Vec} (kb : KB R) (ok : R.Ok) (hh : Params R i hd)
    (hk : Keys o R i rid s key hd ks) (hi : i ∈ R.D) {r : Nat} (hr : r < 32) : R.places.take (2 * rd hd 3 + 1) = R.D ∧ 2 * rd hd 3 + 1 ≤ R.places.length ∧
      R.places.length ≤ 256 ∧ R.places.Nodup ∧ PadSrc o i R.D (.show r) rid ks s.p ∧ labByte (.show r) = 4 + r ∧ Distinct (ptZ Fields.P) R.D := by
  have up : ¬ R.pk := fun h => kb.elim (fun e => by rw [h.1] at e; cases e) fun e => h.2 e.2
  have nr : R.kind ≠ .reshare := fun h => kb.elim (fun e => by rw [h] at e; cases e) fun e => by rw [h] at e; cases e.1
  obtain ⟨-, -, h3, -, h5, h6, -, h8⟩ := places_small up ok hh
  obtain ⟨h9, h10⟩ := h8 nr
  have f3 := hh.par.2.2.1
  refine ⟨by rw [f3, h10, Par.D, if_neg nr], by rw [f3, ← h9]; exact h6.length_le, h3, h5, (hk.pads (fun j hj e => ?_) ?_).1, ?_, ?_⟩
  · simp only [partners, if_pos (Or.inl hi : i ∈ R.D ∨ R.pk), List.mem_filter, decide_eq_true_eq]
    exact ⟨h6.subset hj, e⟩
  · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩)
  · show 4 + r % 32 = _
    omega
  · exact distinct_pt Md.P (h5.sublist h6.sublist) (.inl fun j hj => ok.S_old j (h10 ▸ h6.subset hj))
section
variable {a : Vec} (ba : Bnd a 256) (sa : a.size < 2 ^ 40)
include ba sa
theorem kseg_spec {t x y z n m w : Nat} {f g l : Nat → FP} {c : FP} (hx : W8 a x (m * n) f) (hy : W8 a y (m * n) g) (hz : W8 a z n l)
    (hm : m ≤ 127) (hw : w = (sc Fields.P * c).val) (ht : t + 8 * n ≤ a.size) (h : x + 8 * (m * n) ≤ t ∧ y + 8 * (m * n) ≤ t ∧ z + 8 * n ≤ t) :
    j_kseg.Does O [t, x, y, z, n, m, w] [a] fun _ out => Only a (out 0) [(t, t + 8 * n)] ∧
      W8 (out 0) t n fun j => c * (lsum (List.range m) (fun k => f (m * j + k) * g (m * j + k)) + l j) := by
  have hp := mdP
  have fp := fpP
  have bw : w < 16291530649 := hw ▸ val_lt _
  vc_start
  vc_for Bnd v 16291530649 ∧ Only a₀ a [(t, t + 8 * j)] ∧ W8 a t j fun j => c * (lsum (List.range m) (fun k => f (m * j + k) * g (m * j + k)) + l j)
  · exact ⟨Bnd.zeros (by decide), Only.refl ba _, kl_nil (t := t) (by omega)⟩
  · have b0 := inv.2.1.2.1
    have s0 := inv.2.1.1
    have e1 : m * j + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    have e2 : 8 * m * j = 8 * (m * j) := Nat.mul_assoc ..
    have wx := kl_get8 (kl_only1 inv.2.1 hx (by omega)) e1 (x := x + 8 * m * j) (by omega) rfl
    have wy := kl_get8 (kl_only1 inv.2.1 hy (by omega)) e1 (x := y + 8 * m * j) (by omega) rfl
    have wz := kl_one8 (kl_only1 inv.2.1 hz (by omega)) (k := j) (by omega) rfl
    vc_call fun x h1 h3 => ld_spec O Md.P (a := x) (n := m) h1 wx h3 (by omega)
    have U := h_j_ld
    vc_call fun x h1 h3 => ld_spec O Md.P (a := x) (n := m) h1 wy h3 (by omega)
    have V := kl_splice (IsV.of_bnd (p := Fields.P) sz_v inv.1) h_j_ld (o := 0) (by omega)
    vc_call dot1_spec O Md.P (o := 0) (s := 1) (u := fun k => (sc Fields.P)⁻¹ * f (m * j + k)) (U.congr fun k _ => sc_inv _) V (by omega) (by omega) (by omega)
    have b1 : j_dot1_r < 16291530649 := h_j_dot1 ▸ val_lt _
    vc_step 2
    have e3 : load64_r = (l j).val := h_load64.1.trans wz
    have b3 : load64_r < 16291530649 := e3 ▸ val_lt _
    vc
    have e4 : (nat j_up_r : FP) = lsum (List.range m) fun k => f (m * j + k) * g (m * j + k) := by
      rw [h_j_up.2, h_j_dot1, nat_val, ← lsum_mul_left]
      refine lsum_congr fun k hk => ?_
      have := List.mem_range.1 hk
      rw [if_pos (by omega), show 0 + 1 * k - 0 = k by omega, ← Lean.Grind.Semiring.mul_assoc, ← sc_inv]
    have e5 := val_of h_j_montp.1 (sc_cancel (x := lsum (List.range m) (fun k => f (m * j + k) * g (m * j + k)) + l j) (c := c)
      (h_j_montp.2.trans (by rw [h_j_add.2, e4, e3, hw, nat_val, nat_val])))
    refine ⟨V.bnd, kl_put8 (l := 1) (G := fun _ => (lsum (List.range m) (fun k => f (m * j + k) * g (m * j + k)) + l j) * c) inv.2
      ⟨h_j_st8.1, h_j_st8.2.1, by have := h_j_st8.1; omega, fun i hi => ?_⟩ (fun i hi => ?_) (by omega) rfl rfl⟩
    · obtain rfl : i = 0 := by omega
      exact h_j_st8.2.2.trans e5
    · obtain rfl : i = 0 := by omega
      exact Lean.Grind.CommSemiring.mul_comm ..
  · vc; exact inv.2
variable {R : Par} {i : Place} {o : Ops} {rid : Y} {s : Strm} {key : E2E.Vec} {hd ks : Vec}
theorem showw_spec (hO : Tied O o) (kb : KB R) (ok : R.Ok) (hh : Params R i hd) (hk : Keys o R i rid s key hd ks) (hi : i ∈ R.D)
    {t u n r : Nat} {f : Nat → FP} (hr : rd hd 9 + 1 = r) (hr' : r < 32) (hf : W8 a u n f) (hn : n ≤ 122880) (hx : t + lenP n ≤ u) :
    j_showw.Does O [t, u, n] [a, hd, ks] fun _ out => Only a (out 0) [(t, t + lenP n)] ∧
      Has (out 0) t (encP (addPad s.p (.show r) R.D i (tab n f))) := by
  obtain ⟨g1, g2, g3, -, g5, g6, -⟩ := kl_pads_D kb ok hh hk hi hr'
  have s1 := hf.1
  have sh := hh.size
  have bh := hh.bnd
  have sk := hk.size
  have l5 : 5 + rd hd 9 = labByte (.show r) := by omega
  rw [kl_addPad_tab]
  vc_start
  vc_for Bnd v 16291530649 ∧ Only a₀ a [(t, t + lenP (min n (512 * b)))] ∧
    Has a t (encP (tab (min n (512 * b)) fun k => f k + padAt s.p (.show r) R.D i k))
  · exact ⟨Bnd.zeros (by decide), Only.refl ba _, by rw [show min n (512 * 0) = 0 by omega]; exact ⟨by show t + 0 ≤ _; omega, rfl⟩⟩
  · have b0 := inv.2.1.2.1
    have s0 := inv.2.1.1
    vc_split
    · have e0 : min n (512 * b) = 512 * b := by omega
      rw [e0] at inv
      vc_step 1
      have m1 : m ≤ 512 ∧ 512 * b + m ≤ n ∧ min n (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
      have l1 : lenP (512 * b) = 2304 * b ∧ 2304 * b + lenP m ≤ lenP n ∧ lenP (512 * b + m) = 2304 * b + lenP m := by unfold lenP; omega
      have w := kl_get8 (kl_only1 inv.2.1 hf (by omega)) m1.2.1 (x := u + 4096 * b) (by omega) rfl
      vc_call fun x h1 h3 => ld_spec O Md.P (a := x) (n := m) h1 w h3 (by omega)
      have V := kl_splice (IsV.of_bnd (p := Fields.P) sz_v inv.1) h_j_ld (o := 0) (by omega)
      have pd := pad_spec O hO Md.P hh hk.rid_at hk.size hk.bnd g2 (by omega) (g1.symm ▸ g5) V (b := b) (by omega)
      rw [← l5] at pd
      vc_call pd
      vc_step 1
      obtain ⟨rfl, -⟩ := h_j_bytes
      have l2 : lenZ 16291530649 m = lenP m := lenZ_P m
      vc_call pack_spec O Md.P (s := slice a (t + 2304 * b) (lenZ 16291530649 m)) (h_j_pad.slice (o := 0) (m := m) (by omega))
        (size_slice (by omega)) (by omega)
      vc
      rw [m1.2.2]
      refine ⟨h_j_pad.bnd, kl_putP inv.2 (by omega) h_j_pack (fun k hk => ?_) rfl (by omega) (by omega)⟩
      simp only [Nat.zero_add, Nat.sub_zero, if_pos (show 0 ≤ k ∧ k < m from ⟨by omega, hk⟩), g1, Nat.add_assoc]
    · vc
      rwa [show min n (512 * (b + 1)) = min n (512 * b) by omega]
  · vc
    rw [show min n (512 * 240) = n by omega] at inv
    exact inv.2
theorem squares_spec (hO : Tied O o) (kb : KB R) (ok : R.Ok) (hh : Params R i hd) (hk : Keys o R i rid s key hd ks) (hi : i ∈ R.D)
    {t u n : Nat} {f : Nat → FP} (hf : W8 a u n f) (hn : n ≤ 512 * 4000) (hx : u + 8 * n ≤ t) (ht : t + lenP n ≤ a.size) :
    j_squares.Does O [t, u, n] [a, hd, ks] fun _ out => Only a (out 0) [(t, t + lenP n)] ∧
      Has (out 0) t (encP (addPad s.p (.show 3) R.D i (tab n fun k => R.wt ptP i * (f k * f k)))) := by
  obtain ⟨g1, g2, g3, g4, g5, -, g7⟩ := kl_pads_D kb ok hh hk hi (r := 3) (by decide)
  obtain ⟨y0, hy0⟩ : ∃ y0, y0 = u := ⟨u, rfl⟩
  subst hy0
  have sh := hh.size
  have bh := hh.bnd
  have sk := hk.size
  have hp := mdP
  have fp := fpP
  rw [kl_addPad_tab]
  vc_start
  vc_call wt_spec O Md.P hh g2 g3 g4 (g1.symm ▸ g7)
  have b1 : j_wt_r < 16291530649 := h_j_wt ▸ val_lt _
  vc_step 1
  have ew : w = (sc Fields.P * (sc Fields.P * R.wt ptP i)).val :=
    val_of h_j_up.1 (by rw [h_j_up.2, h_j_wt, nat_val, g1]; rfl)
  vc_for Bnd u 16291530649 ∧ Only a₀ a [(t, t + lenP (min n (512 * b)))] ∧
    Has a t (encP (tab (min n (512 * b)) fun k => R.wt ptP i * (f k * f k) + padAt s.p (.show 3) R.D i k))
  · exact ⟨Bnd.zeros (by decide), Only.refl ba _, by rw [show min n (512 * 0) = 0 by omega]; exact ⟨by show t + 0 ≤ _; omega, rfl⟩⟩
  · have b0 := inv.2.1.2.1
    have s0 := inv.2.1.1
    vc_split
    · have e0 : min n (512 * b) = 512 * b := by omega
      rw [e0] at inv
      vc_step 1
      have m1 : m ≤ 512 ∧ 512 * b + m ≤ n ∧ min n (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
      have l1 : lenP (512 * b) = 2304 * b ∧ 2304 * b + lenP m ≤ lenP n ∧ lenP (512 * b + m) = 2304 * b + lenP m := by unfold lenP; omega
      have w' := kl_get8 (kl_only1 inv.2.1 hf (by omega)) m1.2.1 (x := y0 + 4096 * b) (by omega) rfl
      vc_call fun x h1 h3 => ld_spec O Md.P (a := x) (n := m) h1 w' h3 (by omega)
      have U := kl_splice (IsV.of_bnd (p := Fields.P) sz_u inv.1) h_j_ld (o := 0) (by omega)
      vc_step 1
      vc_call vmont_spec O Md.P U (U.congr fun k _ => sc_inv _)
      vc_call vscale_spec O Md.P h_j_vmont ew
      have pd := pad_spec O hO Md.P (l := .show 3) hh hk.rid_at hk.size hk.bnd g2 (by omega) (g1.symm ▸ g5) h_j_vscale (b := b) (by omega)
      rw [show labByte (.show 3) = 7 from rfl] at pd
      vc_call pd
      vc_step 1
      obtain ⟨rfl, -⟩ := h_j_bytes
      have l2 : lenZ 16291530649 m = lenP m := lenZ_P m
      vc_call pack_spec O Md.P (s := slice a (t + 2304 * b) (lenZ 16291530649 m)) (h_j_pad.slice (o := 0) (m := m) (by omega))
        (size_slice (by omega)) (by omega)
      vc
      rw [m1.2.2]
      refine ⟨U.bnd, kl_putP inv.2 (by omega) h_j_pack (fun k hk => ?_) rfl (by omega) (by omega)⟩
      have e := sc_inv (f (512 * b + k))
      simp only [Nat.zero_add, Nat.sub_zero, if_pos (show 0 ≤ k ∧ k < m from ⟨by omega, hk⟩), g1]
      generalize (sc Fields.P)⁻¹ * f (512 * b + k) = y at e ⊢
      rw [e]; grind
    · vc
      rwa [show min n (512 * (b + 1)) = min n (512 * b) by omega]
  · vc
    rw [show min n (512 * 4000) = n by omega] at inv
    exact inv.2
variable {r d x : Vec} {N n m : Nat} {sh : Val → FP} {z : Nat → FP} (hd' : d.size = 18) (hr : Roots r N z) (br : Bnd r 256) (hN : N < 2 ^ 30)
  (hA : W8 a (rd d 0) N fun k => sh (.inl k)) (hZ : rd d 0 + 8 * N ≤ rd d 6 ∧ rd d 6 + 8 * N ≤ a.size) (hx : x.size = m)
  (he : n % 2 = 0) (hm : n + m ≤ N)
include hd' hr br hN hA hZ hx he hm
theorem signs_spec (h : m ≤ 512) : j_signs.Does O [n] [x, a, r, d] fun _ out => IsP (out 0) m (fun k => sgV sh z (n + k)) ∧
    Only a (out 1) [(rd d 6 + 8 * n, rd d 6 + 8 * (n + m))] ∧ W8 (out 1) (rd d 6 + 8 * n) m fun k => z (n + k) := by
  have ln : (tab N fun k => LK.lowRoot (z k)).length = N := kl_length_tab' ..
  have hh : Has r 0 (encZ (tab N fun k => LK.lowRoot (z k))) := by
    have e := hr.1.eq_of_length (by rw [kl_length_encP, ln, ← hr.2.1]; simp)
    rw [encZ_P, ← e]; exact ⟨by simp, List.take_of_length_le (Nat.le_refl _)⟩
  have ch := hh.chunk (k := n) (m := m) he (by omega)
  have l1 : lenZ Fields.P n = 9 * (n / 2 ^ 1) := by rw [lenZ_P, lenP]; omega
  rw [l1, Nat.zero_add] at ch
  have c1 : 9 * (n / 2 ^ 1) + lenZ 16291530649 m ≤ lenP N := hr.2.1 ▸ ch.1
  have c2 := hr.2.1
  have hp := mdP
  have fp := fpP
  have rt : ∀ k, k < m → LK.lowRoot (z (n + k)) * LK.lowRoot (z (n + k)) = z (n + k) ∧ LK.lowRoot (z (n + k)) ≠ 0 := fun k hk => by
    have q := hr.2.2 (n + k) (by omega)
    have e := (LK.lowRoot_spec q).1
    exact ⟨e, fun c => q.1 (by rw [← e, c]; grind)⟩
  vc_start
  vc_step 2
  obtain ⟨rfl, -⟩ := h_j_bytes
  vc_call fun y h1 => unpack_spec O Md.P (a := y) (n := m) (l := (tab N fun k => LK.lowRoot (z k)).drop n) h1 (size_slice ch.1) (by simp [tab]; omega) ch.2 (by omega)
  have X : IsV x' m fun k => LK.lowRoot (z (n + k)) := h_j_unpack.congr fun k hk => by
    simp [tab, List.getD_eq_getElem?_getD, show n + k < N by omega]
  have bx := X.bnd
  vc_for ∀ j, j < k → rd y j = (z (n + j)).val
  · exact fun _ h => absurd h (Nat.not_lt_zero _)
  · vc
    intro j hj
    by_cases c : j = k
    · rw [c, rd_wr_same (by omega)]
      exact val_of h_j_mul.1 (by rw [h_j_mul.2, X.nat (by omega), (rt k (by omega)).1])
    · rw [rd_wr_ne c]; exact inv j (by omega)
  · have Y : IsV (slice y 0 m) m fun k => z (n + k) := ⟨size_slice (by omega), fun k hk => by rw [rd_slice_lt hk, Nat.zero_add]; exact inv k hk⟩
    vc_call fun s h1 => st_spec O Md.P (s := s) Y h1 (by omega)
    vc_call fun s h1 => binv_spec O Md.P (t := s) X h1 (fun k hk => (rt k hk).2) (by omega)
    have pt := kl_put8 (m := 0) (F := fun k => z (n + k)) (o := rd d 6 + 8 * n) ⟨Only.refl ba _, kl_nil (t := rd d 6 + 8 * n) (by omega)⟩ h_j_st
      (fun k _ => by rw [Nat.zero_add]) (by omega) rfl (Nat.zero_add m).symm
    have w := kl_get8 (kl_only1 pt.1 hA (by omega)) (k := n) (m := m) (by omega) rfl rfl
    have w0 := kl_get8 hA (k := n) (m := m) (by omega) rfl rfl
    have bp := pt.1.2.1
    first
      | vc_call fun y h1 h3 => ld_spec O Md.P (a := y) (n := m) h1 w0 h3 (by omega)
      | vc_call fun y h1 h3 => ld_spec O Md.P (a := y) (n := m) h1 w h3 (by omega)
    vc_call vmont_spec O Md.P h_j_ld h_j_binv.1
    vc
    refine ⟨h_j_vmont.congr fun k _ => Lean.Grind.CommSemiring.mul_comm .., ?_, pt.2⟩
    rw [show rd d 6 + 8 * (n + m) = rd d 6 + 8 * n + 8 * m by omega]; exact pt.1
theorem bits_spec : j_bits.Does O [n] [x, a, r, d] fun _ out => IsP (out 0) m (fun k => bitV sh z (n + k)) ∧
    Only a (out 1) [(rd d 6 + 8 * n, rd d 6 + 8 * (n + m))] ∧ W8 (out 1) (rd d 6 + 8 * n) m fun k => z (n + k) := by
  obtain ⟨M, hM⟩ : ∃ M, M = m := ⟨m, rfl⟩
  subst hM
  have hp := mdP
  have fp := fpP
  vc_start
  vc_for (∀ k, k < min M (512 * b) → rd s k = (sgV sh z (n + k)).val) ∧ Only a₀ a [(rd d 6 + 8 * n, rd d 6 + 8 * n + 8 * min M (512 * b))] ∧
    W8 a (rd d 6 + 8 * n) (min M (512 * b)) fun k => z (n + k)
  · exact ⟨fun _ h => absurd h (by omega), Only.refl ba _, by omega, fun _ h => absurd h (by omega)⟩
  · have b0 := inv.2.1.2.1
    have s0 := inv.2.1.1
    have e0 : min M (512 * b) = 512 * b := by omega
    rw [e0] at inv
    vc_step 1
    have m1 : m ≤ 512 ∧ 512 * b + m ≤ M ∧ min M (512 * (b + 1)) = 512 * b + m := by rw [hm]; split <;> omega
    vc_call fun y h1 => signs_spec O b0 (by omega) (x := y) (n := n + 512 * b) (m := m) hd' hr br hN (kl_only1 inv.2.1 hA (by omega)) (by omega) h1
      (by omega) (by omega) m1.1
    vc
    rw [m1.2.2]
    obtain ⟨q1, q2, q3⟩ := h_j_signs
    refine ⟨fun k hk => ?_, inv.2.1.trans q2 fun x hx => .inr ⟨_, List.mem_singleton.2 rfl, ?_⟩, w8_iff.2 (Wd.join (w8_iff.1 (kl_only1 q2 inv.2.2 (by omega))) ?_)⟩
    · by_cases c : k < 512 * b
      · rw [rd_splice_out (.inl c)]; exact inv.1 k c
      · rw [rd_splice_in (by omega) (by have := q1.1; omega) (by omega), q1.2 _ (by omega)]
        show (sgV sh z (n + 512 * b + (k - 512 * b))).val = _
        rw [show n + 512 * b + (k - 512 * b) = n + k by omega]
    · rcases List.mem_cons.1 hx with rfl | hx
      · dsimp only; omega
      · rw [List.mem_singleton.1 hx]; dsimp only; omega
    · rw [show rd d 6 + 8 * n + 8 * (512 * b) = rd d 6 + 8 * (n + 512 * b) by omega]
      exact (w8_iff.1 q3).congr fun k _ => by rw [Nat.add_assoc]
  · rw [show min M (512 * ((M + 511) / 2 ^ 9)) = M by omega] at inv
    have I := inv
    vc_for ∀ j, j < M → rd s j = if j < k then (bitV sh z (n + j)).val else (sgV sh z (n + j)).val
    · exact fun j hj => by rw [if_neg (by omega)]; exact I.1 j hj
    · have e1 := inv k (by omega)
      rw [if_neg (by omega)] at e1
      have b1 : rd s k < 16291530649 := e1 ▸ val_lt _
      vc
      intro j hj
      by_cases c : j = k
      · rw [c, rd_wr_same (by omega), if_pos (by omega)]
        refine val_of h_j_montp.1 ((sc_cancel (h_j_montp.2.trans (by rw [kl_half]))).trans ?_)
        rw [nat_add, e1, nat_val, bitV, show (nat 1 : FP) = 1 from rfl]; grind
      · rw [rd_wr_ne c, inv j hj]
        by_cases c' : j < k
        · rw [if_pos c', if_pos (by omega)]
        · rw [if_neg c', if_neg (by omega)]
    · vc
      refine ⟨⟨by omega, fun j hj => by rw [inv j hj, if_pos (by omega)]⟩, ?_, I.2.2⟩
      rw [show rd d 6 + 8 * (n + M) = rd d 6 + 8 * n + 8 * M by omega]; exact I.2.1
end
end Threshold.JPf
