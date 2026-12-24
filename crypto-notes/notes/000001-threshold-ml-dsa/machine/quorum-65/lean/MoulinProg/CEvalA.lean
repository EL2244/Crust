import MoulinProg.CFold1
/-! Points and weights at a coin. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)
variable (O : Oracle)
theorem dim8 : XP.dim = 12 := rfl
theorem IsE.get8 {a : Vec} {e : EP} (h : IsE XP a e) {k : Nat} (hk : k < 12) : rd a k = (XP.coord e k).val := h.2 k hk
theorem IsE.size8 {a : Vec} {e : EP} (h : IsE XP a e) : a.size = 12 := h.1
theorem emont8 {r a b : Vec} {x y : EP} (hr : r.size = 12) (ha : IsE XP a x) (hb : IsE XP b (scE * y)) :
    j_emont.Does O [Fields.P] [r, a, b] fun _ out => IsE XP (out 0) (x * y) := emont_spec O Md.P extOk_P hr ha hb
theorem eqv {r : Nat} {v : FP} (h : r < 16291530649) (e : (nat r : FP) = v) : r = v.val := by rw [← e]; exact (val_nat (p := Fields.P) h).symm
theorem unsc {r x : FP} (h : r * sc Fields.P = sc Fields.P * x) : r = x := by have := sc_ne Md.P; grind
theorem zeroE : IsE XP (zeros 12) 0 := IsV.zeros.congr fun k hk => (XP.coord_zero k hk).symm
theorem pts_spec {x : Vec} (hx : x.size = 10240) : j_pts.Does O [] [x] fun _ out =>
    (out 0).size = 10240 ∧ ∀ j, j < 1944 → rd (out 0) j = (ptF j).val := by
  have e1 : (nat 6212270541 : FP) = sc Fields.P * zetaL := by rw [sc_P]; decide +kernel
  have e2 : (nat 12876713396 : FP) = sc Fields.P * (zetaL * zetaL) := by rw [sc_P]; decide +kernel
  have pa : ∀ j, j < 972 → ptF j = zetaL ^ (2 * j) := fun j h => by rw [ptF, if_pos h]
  have pb : ∀ j, ptF (972 + j) = zetaL ^ (2 * j) * zetaL := fun j => by
    rw [ptF, if_neg (by omega), Nat.add_sub_cancel_left, Lean.Grind.Semiring.pow_succ]
  generalize zetaL = ζ at *
  vc_start
  vc_step 1
  vc_for r = (ζ ^ (2 * j)).val ∧ ∀ k, k < j → rd x k = (ptF k).val ∧ rd x (972 + k) = (ptF (972 + k)).val
  · exact ⟨by rw [Nat.mul_zero, Lean.Grind.Semiring.pow_zero, Zp.val_one], fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · have br : r < 16291530649 := by rw [inv.1]; exact val_lt _
    have er : (nat r : FP) = ζ ^ (2 * j) := by rw [inv.1, nat_val]
    vc_step 1
    vc_call j_montp.spec O r 6212270541 (by omega) (by decide)
    have m1 := h_j_montp
    vc_step 1
    vc_call j_montp.spec O r 12876713396 (by omega) (by decide)
    have m2 := h_j_montp
    vc
    refine ⟨eqv m2.1 (unsc (m2.2.trans ?_)), fun k hk => ?_⟩
    · rw [er, e2, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ]; grind
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact inv.2 k h
      · rw [rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]
        refine ⟨by rw [pa _ hi_j]; exact inv.1, eqv m1.1 (unsc (m1.2.trans ?_))⟩
        rw [er, e1, pb]; grind
  · vc
    refine ⟨sz_x, fun j hj => ?_⟩
    by_cases h : j < 972
    · exact (inv.2 j h).1
    · have := (inv.2 (j - 972) (by omega)).2
      rwa [show 972 + (j - 972) = j by omega] at this
theorem edot_spec {r sx l : Vec} {n o : Nat} {ℓ f : Nat → EP} (hr : r.size = 12) (hl : IsEs l n fun j => scE * ℓ j) (hf : WE sx o n f)
    (bs : Bnd sx 256) (hs : sx.size < 2 ^ 40) :
    j_edot.Does O [o] [r, sx, l] fun _ out => IsE XP (out 0) (lsum (List.range n) fun j => ℓ j * f j) := by
  have sl : l.size = 12 * n := hl.1
  have so : o + 8 * (12 * n) ≤ sx.size := hf.1
  vc_start
  vc
  vc_for e.size = 12 ∧ IsE XP r (lsum (List.range j) fun j => ℓ j * f j)
  · exact ⟨size_zeros, by rw [hr]; exact zeroE⟩
  · vc_call ld_spec O Md.P (n := 12) (f := XP.coord (f j)) inv.1 (hf.row (by omega)) bs.slice (by decide)
    vc_call eby_spec O Md.P extOk_P (x := f j) (y := ℓ j) h_j_ld (hl.row (by omega))
    vc_call vadd_spec O Md.P inv.2 h_j_eby
    vc
    refine ⟨sz_e, ?_⟩
    rw [lsum_range_succ, Lean.Grind.CommSemiring.mul_comm (ℓ j)]
    exact IsE.add Md.P extOk_P h_j_vadd
  · vc
    have := inv.2
    rwa [show 12 * n / 12 = n by omega] at this

theorem cdot_spec {D : RowD} {a b sx tl t q o : Vec} {ℓ : Nat → EP} {e : Nat} (H : RowOk D sx tl q) (sa : a.size = 12) (sb : b.size = 12) (st : t.size = 23328)
    (ht : ∀ j, j < 972 → IsTwo (slice t (24 * j) 24) (scE * ℓ j)) (ho : IsCol o (D.col e)) : j_cdot.Does O [] [a, b, sx, t, q, o] fun _ out =>
      IsE XP (out 0) (lsum (List.range 972) fun j => ℓ j * XP.emb (D.get D.u e j)) ∧ IsE XP (out 1) (lsum (List.range 972) fun j => ℓ j * XP.emb (D.get D.v e j)) := by
  obtain ⟨so, o0, o1, o2, -, b0, b1, b2, -⟩ := ho
  have sq := H.seg.1.size
  have top : ∀ f, (lsum (List.range 972) fun j => ℓ j * XP.emb (D.get f e j)) = lsum (List.range (rd o 2)) fun j => ℓ j * XP.emb (D.get f e j) := fun f => by
    rw [show 972 = rd o 2 + (972 - rd o 2) by omega, lsum_range_add, lsum_eq_zero (l := List.range (972 - rd o 2)) fun j _ => by
      rw [RowD.get, if_neg (by omega), XP.hom.zero, Lean.Grind.Semiring.mul_zero], Lean.Grind.Semiring.add_zero]
  rw [top, top]
  generalize hS : (fun f n => lsum (List.range n) fun j => ℓ j * XP.emb (D.get f e j)) = S
  have S0 : ∀ f n, (lsum (List.range n) fun j => ℓ j * XP.emb (D.get f e j)) = S f n := fun f n => by rw [← hS]
  have S1 : ∀ f j, j < rd o 2 → scE * S f j + XP.emb (nat (if rd o 0 + rd o 1 * j < D.n then f (rd o 0 + rd o 1 * j) else 0).val) * (scE * ℓ j) = scE * S f (j + 1) :=
    fun f j hj => by
      rw [← S0, ← S0, lsum_range_succ, nat_val, RowD.get.eq_def D f e j, ← o0, ← o1, ← o2]
      simp only [hj, true_and]; grind
  have S2 : ∀ f, 0 = scE * S f 0 := fun f => by rw [← S0, List.range_zero, lsum_nil, Lean.Grind.Semiring.mul_zero]
  rw [S0, S0]
  clear hS S0 top
  vc_start
  vc_step 2
  vc_for Lazy a (j * 2 ^ 52) (scE * S D.u j) ∧ Lazy b (j * 2 ^ 52) (scE * S D.v j)
  · rw [sa, sb]; exact ⟨Lazy.zero.congr (by omega) (S2 _), Lazy.zero.congr (by omega) (S2 _)⟩
  · have m : rd o 1 * j ≤ 128 * 972 := Nat.mul_le_mul (by omega) (by omega)
    vc_call pair_spec O H (rd o 0 + rd o 1 * j) sz_v (by omega)
    obtain ⟨-, v0, v1⟩ := h_j_pair
    vc_call grow_spec O inv.1 (by omega) (by rw [v0]; exact c_val_lt _) (ht j (by omega))
    have r1 := h_j_grow
    vc_call grow_spec O inv.2 (by omega) (by rw [v1]; exact c_val_lt _) (ht j (by omega))
    vc
    exact ⟨r1.congr (by omega) (by rw [v0]; exact S1 _ j hi_j), h_j_grow.congr (by omega) (by rw [v1]; exact S1 _ j hi_j)⟩
  · obtain ⟨⟨s1, A⟩, s2, B⟩ := inv
    have key : ∀ {r x k : Nat} {y : EP}, k < 12 → r < 16291530649 ∧ (nat r : FP) * sc Fields.P = nat x → (nat x : FP) = XP.coord (scE * y) k → r = (XP.coord y k).val :=
      fun hk h1 h2 => eqv h1.1 (unsc (by rw [h1.2, h2, scE, XP.coord_smul _ _ _ hk]))
    vc_for Fill a a₀ (fun k => (XP.coord (S D.u (rd o 2)) k).val) k ∧ Fill b b₀ (fun k => (XP.coord (S D.v (rd o 2)) k).val) k
    · exact ⟨Fill.start, Fill.start⟩
    · have a1 := A k hi_k
      have a2 := B k hi_k
      rw [← inv.1.here] at a1
      rw [← inv.2.here] at a2
      vc_call j_down.spec O (rd a k) (by omega)
      have r1 := h_j_down
      vc_step 1
      vc_call j_down.spec O (rd b k) (by omega)
      vc
      exact ⟨inv.1.wr (by omega) (key hi_k r1 a1.2), inv.2.wr (by omega) (key hi_k h_j_down a2.2)⟩
    · vc
      exact ⟨isE_iff.2 ⟨by omega, fun k hk => inv.1.on hk⟩, isE_iff.2 ⟨by omega, fun k hk => inv.2.on hk⟩⟩
theorem tdot_spec {a tl l : Vec} {n s : Nat} {x : EP} {ℓ f : Nat → EP} (ha : IsE XP a x) (st : tl.size = 6240) (hl : l.size = 11664)
    (hℓ : RowsE l 972 fun j => scE * ℓ j) (hn : n ≤ 260 ∧ s ≤ 12) (ht : ∀ r, r < n → IsE XP (slice tl (24 * r + s) 12) (f r)) :
    j_tdot.Does O [n, s] [a, tl, l] fun _ out => IsE XP (out 0) (x + lsum (List.range 972) fun j => ℓ j * if j < n then f j else 0) := by
  have sa := ha.size8
  rw [show 972 = n + (972 - n) by omega, lsum_range_add, lsum_eq_zero (l := List.range (972 - n)) fun j _ => by
    rw [if_neg (by omega), Lean.Grind.Semiring.mul_zero], Lean.Grind.Semiring.add_zero]
  vc_start
  vc_for IsE XP a (x + lsum (List.range r) fun j => ℓ j * if j < n then f j else 0)
  · exact ha.cast (Lean.Grind.Semiring.add_zero _).symm
  · vc_call emont8 O sz_e (ht r hi_r) (hℓ.row (k := r) (by omega))
    vc_call vadd_spec O Md.P inv h_j_emont
    vc
    exact (IsE.add Md.P extOk_P h_j_vadd).cast (by rw [lsum_range_succ, if_pos hi_r]; grind)
  · vc
    exact inv
end Threshold.JPf
