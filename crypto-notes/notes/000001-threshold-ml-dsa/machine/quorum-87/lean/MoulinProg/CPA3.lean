import MoulinProg.CPA2
import MoulinProg.CRow
/-! The rows and the claim of the packed check, on numbers. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
open Lean.Grind
attribute [local instance] Semiring.natCast
variable (O : Oracle)

theorem target_run {z sx hd gam sg d : Vec} {γ ς : EP} {nG nb nR K κ : Nat} {fu fn ft : Nat → FP} (hz : z.size = 12) (sd : d.size = 26)
    (sh : hd.size = 608) (bh : Bnd hd 256) (h5 : rd hd 5 = K) (h6 : rd hd 6 = κ) (d17 : rd d 17 = nG) (d18 : rd d 18 = nb) (d19 : rd d 19 = nR)
    (hs : K ≤ 32 ∧ κ ≤ 63 ∧ nG ≤ 80 ∧ nb ≤ 122880 ∧ nR ≤ 2 ^ 21) (hu : W8 sx (rd d 9) (648 * K) fu) (hnc : W8 sx (rd d 10) (κ * nb) fn)
    (ht : W8 sx (rd d 11) (κ * (248 * nG)) ft) (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40) (hγ : IsE XP gam γ) (hς : IsE XP sg ς) :
    j_target.Does O [] [z, sx, hd, gam, sg, d] fun _ out => IsE XP (out 0)
      (lsum (List.range (648 * K)) (fun t => γ ^ (2 * nR + 5 * nb + 1642 * nG + 248 * nG + t + 1) * XP.emb (fu t)) +
        lsum (List.range κ) fun g => (lsum (List.range nb) (fun p => γ ^ (2 * nR + 5 * nb + 1642 * nG - nb - 1127 * nG + p + 1) * XP.emb (fn (nb * g + p))) +
          lsum (List.range (248 * nG)) fun j => γ ^ (2 * nR + 5 * nb + 1642 * nG + j + 1) * XP.emb (ft (248 * nG * g + j))) * ς ^ (g + 1)) := by
  have s1 := T8.size hγ
  have s2 := T8.size hς
  have u1 := hu.1
  have n1 := hnc.1
  have t1 := ht.1
  vc_start
  vc_step 2
  vc_step 1
  have en : n = 2 * nR + 5 * nb + 1642 * nG := by omega
  rw [← en]
  vc_step 1
  rw [hz]
  vc_call T8.combw O T8.zero hγ hu bs
  have Z := h_j_combw
  vc_for IsE XP z (lsum (List.range (648 * K)) (fun t => γ ^ (n + 248 * nG + t + 1) * XP.emb (fu t)) +
    lsum (List.range g) fun g => (lsum (List.range nb) (fun p => γ ^ (n - nb - 1127 * nG + p + 1) * XP.emb (fn (nb * g + p))) +
      lsum (List.range (248 * nG)) fun j => γ ^ (n + j + 1) * XP.emb (ft (248 * nG * g + j))) * ς ^ (g + 1))
  · exact T8.cast Z (by rw [List.range_zero, lsum_nil]; grind)
  · have m1 : nb * g + nb ≤ κ * nb := by rw [← Nat.mul_succ, Nat.mul_comm κ]; exact Nat.mul_le_mul_left _ (by omega)
    have m2 : 248 * nG * g + 248 * nG ≤ κ * (248 * nG) := by rw [← Nat.mul_succ, Nat.mul_comm κ]; exact Nat.mul_le_mul_left _ (by omega)
    have m3 : 8 * nb * g = 8 * (nb * g) := Nat.mul_assoc ..
    have m4 : 1984 * nG * g = 8 * (248 * nG * g) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have w1 : W8 sx (rd d 10 + 8 * (nb * g)) nb fun p => fn (nb * g + p) := Wd.sub (p := Fields.P) hnc m1
    have w2 : W8 sx (rd d 11 + 8 * (248 * nG * g)) (248 * nG) fun p => ft (248 * nG * g + p) := Wd.sub (p := Fields.P) ht m2
    have st := sz_t
    vc_step 1
    rw [st]
    vc_call T8.combw O T8.zero hγ w1 bs
    vc_call T8.combw O h_j_combw hγ w2 bs
    have V := h_j_combw
    vc_call T8.pow O hς
    vc_call T8.by' O V h_j_epow
    vc_call T8.add O inv h_j_eby
    vc
    exact T8.cast h_j_vadd (by rw [lsum_range_succ]; grind)
  · vc
    exact inv
theorem tail_head {tl t1 t2 s : Vec} {x : EP} (ht : tl.size = 6240) (h1 : t1.size = 12) (h2 : IsE XP t2 x) (hs : s = wr (splice (splice (splice tl 0 (zeros 24)) 0 t1) 0 t2) 12 1) :
    IsE XP (slice s 0 12) x ∧ IsE XP (slice s 12 12) 1 := by
  obtain ⟨a, b⟩ := isE_iff.1 h2
  subst hs
  refine ⟨isE_iff.2 ⟨size_slice (by simp only [size_wr, size_splice]; omega), fun k hk => ?_⟩,
    isE_iff.2 ⟨size_slice (by simp only [size_wr, size_splice]; omega), fun k hk => ?_⟩⟩
  · rw [rd_slice_lt hk, rd_wr_ne (by omega), rd_splice_in (by omega) (by omega) (by simp only [size_splice]; omega), ← b k hk]; congr 1; omega
  · rw [rd_slice_lt hk, T8.coord_one hk, rd_wr]
    by_cases c : k = 0
    · rw [if_pos (by simp only [size_splice]; omega), if_pos c]; rfl
    · rw [if_neg (by omega), if_neg c, rd_splice_out (by omega), rd_splice_out (by omega),
        rd_splice_in (by omega) (by rw [size_zeros]; omega) (by omega), rd_zeros]; rfl
theorem c_swap (a s b : EP) : -a * s * b = -(a * b) * s := by grind
theorem rowp_run {tl sx hd gam sg d : Vec} {γ : EP} {nc nG nb nR k : Nat} {fl fm : Nat → FP} {Y : Nat → EP} (ht : tl.size = 6240) (sd : d.size = 26)
    (sh : hd.size = 608) (bh : Bnd hd 256) (h5 : rd hd 5 = 4 * k) (d16 : rd d 16 = nc) (d17 : rd d 17 = nG) (d18 : rd d 18 = nb) (d19 : rd d 19 = nR)
    (hs : k ≤ 8 ∧ nc ≤ 256 ∧ nG ≤ 80 ∧ nb ≤ 122880 ∧ nR ≤ 2 ^ 21 ∧ nc ≤ nb)
    (hd' : rd d 0 < 2 ^ 40 ∧ rd d 25 < 2 ^ 40 ∧ 12 ≤ rd d 20 ∧ rd d 20 < 2 ^ 40) (hl : W8 sx (rd d 5) (5 * nb + 1890 * nG) fl)
    (hm : W8 sx (rd d 6) (nc * (15 * (4 * k))) fm) (bs : Bnd sx 256) (ss : sx.size < 2 ^ 40) (hγ : IsE XP gam γ) (s2 : sg.size = 12)
    (hu : ∀ tl : Vec, tl.size = 6240 → j_ups.Does O [nc] [tl, hd, gam, sg] fun _ out => (out 0).size = 6240 ∧
      (∀ z, z < 24 ∨ z % 24 < 12 → rd (out 0) z = rd tl z) ∧ ∀ r, r < nc → IsE XP (slice (out 0) (24 * r + 36) 12) (Y r)) :
    j_rowp.Does O [] [zeros 128, tl, sx, hd, gam, sg, d] fun _ out =>
      SegOk (out 0) [(2 * nR, 1), (nb, 9), (nb, 4), (nb + 356 * nG, 1), (nb, 10), (nb + 346 * nG, 1), (64 * nG, 8), (766 * nG, 1), (28 * nG, 64), (82 * nG, 1),
    (2 * nG, 0), (246 * nG, 2)] ∧
      (rd (out 0) 0 = 2 ∧ rd (out 0) 1 = 2 * nR ∧ rd (out 0) 2 = rd d 0 + 8 * rd d 25 ∧ rd (out 0) 3 = rd d 0 + 8 * (rd d 20 - 12) ∧
        rd (out 0) 4 = rd d 0 + 8 * (rd d 20 - 12) + 8 * nR ∧ rd (out 0) 5 = rd d 3 ∧ rd (out 0) 6 = rd d 4 ∧
        rd (out 0) 7 = 2 * nR + 25 * nb + 4346 * nG ∧ rd (out 0) 8 = 0 ∧ rd (out 0) 9 = nc + 1 ∧ rd (out 0) 11 = rd d 15) ∧
      (out 1).size = 6240 ∧ IsE XP (slice (out 1) 0 12) (0 - lsum (List.range nR) (fun h => (γ * γ) ^ (h + 1)) +
        lsum (List.range (5 * nb + 1890 * nG)) fun t => γ ^ (2 * nR + t + 1) * XP.emb (fl t)) ∧ IsE XP (slice (out 1) 12 12) 1 ∧
      ∀ r, r < nc → IsE XP (slice (out 1) (24 * r + 24) 12) (-γ ^ (2 * nR + 3 * nb + 356 * nG + 1 - (r + 1)) *
        lsum (List.range (15 * (4 * k))) fun u => γ ^ (nc * u) * XP.emb (fm (nc * u + r))) ∧ IsE XP (slice (out 1) (24 * r + 36) 12) (Y r) := by
  have s1 := T8.size hγ
  have l1 := hl.1
  vc_start
  vc_step 4
  vc_step 9
  vc_cut SegOk q [(2 * nR, 1)] ∧ (rd q 0 = 2 ∧ rd q 1 = 2 * nR ∧ rd q 2 = rd d 0 + 8 * rd d 25 ∧ rd q 3 = rd d 0 + 8 * (rd d 20 - 12) ∧
    rd q 4 = rd d 0 + 8 * (rd d 20 - 12) + 8 * nR ∧ rd q 5 = rd d 3 ∧ rd q 6 = rd d 4 ∧ rd q 8 = 0 ∧ rd q 9 = nc + 1 ∧ rd q 11 = rd d 15) ∧
    rd q 13 = 2 * nR ∧ rd q 14 = 2 * nR
  · vc_call fun q0 n h1 h2 h3 => seg_spec O (q := q0) (l := []) n 1 (SegOk.nil h1 h2) (by decide) h3
    · vc
      obtain ⟨S, F, e13, e14⟩ := h_j_cseg
      refine ⟨S, ?_, ?_, ?_⟩
      · rw [F 0 (by decide), F 1 (by decide), F 2 (by decide), F 3 (by decide), F 4 (by decide), F 5 (by decide), F 6 (by decide), F 8 (by decide),
          F 9 (by decide), F 11 (by decide)]
        simp [rd_wr]
      · rw [e13]; simp [rd_wr]
      · rw [e14]; simp [rd_wr]
    all_goals first | (simp [rd_wr]; done) | (simp [rd_wr]; omega)
  obtain ⟨S0, F0, a13, a14⟩ := hcut
  vc_call seg_spec O nb 9 S0 (by simp) (by omega)
  obtain ⟨S1, F1, a101, b101⟩ := h_j_cseg
  vc_call seg_spec O nb 4 S1 (by simp) (by omega)
  obtain ⟨S2, F2, a102, b102⟩ := h_j_cseg
  vc_call seg_spec O (nb + 356 * nG) 1 S2 (by simp) (by omega)
  obtain ⟨S3, F3, a103, b103⟩ := h_j_cseg
  vc_call seg_spec O nb 10 S3 (by simp) (by omega)
  obtain ⟨S4, F4, a104, b104⟩ := h_j_cseg
  vc_call seg_spec O (nb + 346 * nG) 1 S4 (by simp) (by omega)
  obtain ⟨S5, F5, a105, b105⟩ := h_j_cseg
  vc_call seg_spec O (64 * nG) 8 S5 (by simp) (by omega)
  obtain ⟨S6, F6, a106, b106⟩ := h_j_cseg
  vc_call seg_spec O (766 * nG) 1 S6 (by simp) (by omega)
  obtain ⟨S7, F7, a107, b107⟩ := h_j_cseg
  vc_call seg_spec O (28 * nG) 64 S7 (by simp) (by omega)
  obtain ⟨S8, F8, a108, b108⟩ := h_j_cseg
  vc_call seg_spec O (82 * nG) 1 S8 (by simp) (by omega)
  obtain ⟨S9, F9, a109, b109⟩ := h_j_cseg
  vc_call seg_spec O (2 * nG) 0 S9 (by simp) (by omega)
  obtain ⟨S10, F10, a110, b110⟩ := h_j_cseg
  vc_call seg_spec O (246 * nG) 2 S10 (by simp) (by omega)
  obtain ⟨S11, F11, a111, b111⟩ := h_j_cseg
  have k11 := fun z (hz : z < 12) => (F11 z hz).trans ((F10 z hz).trans ((F9 z hz).trans ((F8 z hz).trans ((F7 z hz).trans ((F6 z hz).trans ((F5 z hz).trans ((F4 z hz).trans ((F3 z hz).trans ((F2 z hz).trans (F1 z hz))))))))))
  have sq := S11.size
  vc_step 1
  vc_call T8.mul O hγ hγ
  vc_call fun s h1 => geo_spec O (s := s) (n := nR) h1 h_j_emul (by omega)
  have Sg := h_j_cgeo
  vc_step 1
  have z16 : (slice tl 0 24).size = 24 := size_slice (by omega)
  try simp only [z16]
  vc_call T8.sub O T8.zero Sg
  have V := h_j_vsub
  vc_call T8.combw O V hγ hl bs
  have C := h_j_combw
  vc_step 1
  vc_call fun t h1 => mixed_spec O (tl := t) (n := 15 * rd hd 5) (e := 2 * nR + 3 * nb + 356 * nG - nc) h1 hγ (by omega) (h5 ▸ hm) bs ss (by omega)
  obtain ⟨n1, n2, n3⟩ := h_j_mixed
  vc_call slide_spec O n1 hγ (by omega) n3
  obtain ⟨m1, m0, m4⟩ := h_j_slide
  have m2 := fun z hz => (m0 z hz).trans (n2 z hz)
  have m3 := fun r (hr : r < nc) => T8.cast (m4 r hr) (show _ = -γ ^ (2 * nR + 3 * nb + 356 * nG + 1 - (r + 1)) * _ by
    rw [show 2 * nR + 3 * nb + 356 * nG + 1 - (r + 1) = 2 * nR + 3 * nb + 356 * nG - nc + 1 + (nc - 1 - r) by omega, Semiring.pow_add γ _ (nc - 1 - r)]
    exact c_swap ..)
  vc_call hu
  obtain ⟨u1, u2, u3⟩ := h_j_ups
  vc
  obtain ⟨x0, y0⟩ := tail_head ht (T8.size V) C rfl
  have k12 := fun z (hz : z < 12) (h7 : z ≠ 7) => (show rd (wr q 7 (rd q 13)) z = rd q z from rd_wr_ne h7).trans (k11 z hz)
  refine ⟨?_, ?_, u1, T8.same x0 (by simp only [size_wr, size_splice]; omega) fun j hj => (u2 _ (by omega)).trans (m2 _ (by omega)),
    T8.same y0 (by simp only [size_wr, size_splice]; omega) fun j hj => (u2 _ (by omega)).trans (m2 _ (by omega)),
    fun r hr => ⟨T8.same (h5 ▸ m3 r hr) (by omega) fun j hj => u2 _ (by omega), u3 r hr⟩⟩
  · refine SegOk.keep (q := q) ?_ (by rw [size_wr, sq]) fun z hz => rd_wr_ne (by omega)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using S11
  · rw [k12 0 (by decide) (by decide), k12 1 (by decide) (by decide), k12 2 (by decide) (by decide), k12 3 (by decide) (by decide),
      k12 4 (by decide) (by decide), k12 5 (by decide) (by decide), k12 6 (by decide) (by decide), k12 8 (by decide) (by decide),
      k12 9 (by decide) (by decide), k12 11 (by decide) (by decide), rd_wr_same (by omega)]
    omega
theorem rowq_run {hd d : Vec} {K : Nat} (sd : d.size = 26) (sh : hd.size = 608) (bh : Bnd hd 256) (h5 : rd hd 5 = K)
    (hs : rd d 17 ≤ 80 ∧ rd d 18 ≤ 122880 ∧ rd d 19 ≤ 2 ^ 21) : j_rowq.Does O [] [zeros 128, hd, d] fun _ out => SegOk (out 0) [(648 * K, 15)] ∧
      rd (out 0) 0 = 0 ∧ rd (out 0) 1 = 0 ∧ rd (out 0) 5 = rd d 7 ∧ rd (out 0) 6 = rd d 8 ∧ rd (out 0) 7 = 9720 * K ∧
      rd (out 0) 8 = 2 * rd d 19 + 5 * rd d 18 + 1890 * rd d 17 ∧ rd (out 0) 9 = 0 ∧ rd (out 0) 11 = 330 := by
  subst h5
  have b5 := bh 5
  vc_start
  vc_step 4
  vc_call fun q0 n h1 h2 h3 => seg_spec O (q := q0) (l := []) n 15 (SegOk.nil h1 h2) (by decide) h3
  · obtain ⟨S, F, e13, e14⟩ := h_j_cseg
    have sq := S.size
    vc
    refine ⟨S.keep (by rw [size_wr, sq]) fun z hz => rd_wr_ne (by omega), ?_⟩
    rw [rd_wr_ne (by decide), rd_wr_ne (by decide), rd_wr_ne (by decide), rd_wr_ne (by decide), rd_wr_same (by omega), rd_wr_ne (by decide),
      rd_wr_ne (by decide), rd_wr_ne (by decide), F 0 (by decide), F 1 (by decide), F 5 (by decide), F 6 (by decide), e13,
      F 8 (by decide), F 9 (by decide), F 11 (by decide)]
    simp [rd_wr]; omega
  all_goals first | (simp [rd_wr]; done) | (simp [rd_wr]; omega)
end Threshold.JPf
