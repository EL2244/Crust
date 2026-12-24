import CoordinatorProg.SiftDef
import CoordinatorProg.SiftW
/-! The method of Welch and Berlekamp. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open Fields MM Threshold.Lang Threshold.Moulin Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p] (hp : Md p) {pt : Place → Zp p} {G : List Place} {e : Place → List (Zp p)} {a b x w : Vec}
  {d n t : Nat}
include hp
theorem wb_step {f g h : Nat → Zp p} {k : Nat} (ha : IsV a n f) (hb : IsV b n g) (hx : IsV x n fun i => sc p * h i) (hk : k < n) :
    r_step.Does O [k, p] [a, b, x] fun _ out => IsV (out 0) n (fun i => (h i - h k) * f i) ∧ IsV (out 1) n fun i => f k * g i - g k * f i := by
  have sa := ha.size; have sb := hb.size; have sx := hx.size
  have ba := ha.bnd k; have bb := hb.bnd k; have bx := hx.bnd
  have := hp.lp_rng
  vc_start
  vc_step 3
  have eu := h_j_up_0; have ev := h_j_up
  rw [ha.lp_at hk] at eu; rw [hb.lp_at hk] at ev
  have ey : (nat y : Zp p) = sc p * h k := by rw [hy, hx.lp_at hk]
  have ly : y < p := hy ▸ bx k
  vc_for Fill a a₀ (fun i => ((h i - h k) * f i).val) i ∧ Fill b b₀ (fun i => (f k * g i - g k * f i).val) i
  · exact ⟨Fill.start, Fill.start⟩
  · have c1 : rd a i < p := inv.1.bnd ha.bnd (fun _ _ => val_lt _) i
    have c2 : rd b i < p := inv.2.bnd hb.bnd (fun _ _ => val_lt _) i
    have c3 := bx i
    have e1 : (nat (rd a i) : Zp p) = f i := by rw [inv.1.here, ha.lp_at hi_i]
    have e2 : (nat (rd b i) : Zp p) = g i := by rw [inv.2.here, hb.lp_at hi_i]
    vc
    refine ⟨inv.1.wr (by omega) (eq_val h_j_mont.1 (lp_unsc hp ?_)), inv.2.wr (by omega) (eq_val h_j_sub_0.1 (lp_unsc hp ?_))⟩
    · rw [h_j_mont.2, h_j_sub.2, e1, ey, hx.lp_at hi_i]; grind
    · have k1 := h_j_mont_0.2; have k2 := h_j_mont_1.2
      rw [e2, eu.2] at k1; rw [e1, ev.2] at k2; rw [h_j_sub_0.2]; grind
  · vc; exact ⟨inv.1.is (by omega), inv.2.is (by omega)⟩
omit hp in
/-- N - Y W at the m points, then W. -/
def both (m : Nat) (X Y : Nat → Zp p) (N W : Zp p → Zp p) (i : Nat) : Zp p := if i < m then N (X i) - Y i * W (X i) else W (X (i - m))
theorem wb_turn {m k f f' : Nat} {X Y : Nat → Zp p} {N W N' W' : Zp p → Zp p} (ha : IsV a (2 * m) (both m X Y N W)) (hb : IsV b (2 * m) (both m X Y N' W'))
    (hx : IsV x (2 * m) fun i => sc p * X (if i < m then i else i - m)) (hk : k < m) (h : Two d k X Y N W N' W' f f') (h0 : rd a k ≠ 0)
    (hc : rd b k = 0 ∨ f ≤ f') : r_step.Does O [k, p] [a, b, x] fun _ out => ∃ N W N' W', Two d (k + 1) X Y N W N' W' (f + 1) f' ∧
      IsV (out 0) (2 * m) (both m X Y N W) ∧ IsV (out 1) (2 * m) (both m X Y N' W') := by
  have z : ∀ v : Zp p, v.val = 0 ↔ v = 0 := fun v => ⟨fun c => val_inj (c.trans Zp.val_zero.symm), fun c => c ▸ Zp.val_zero⟩
  rw [ha.get (by omega), Ne, z] at h0
  rw [hb.get (by omega), z] at hc
  refine (wb_step O hp ha hb hx (by omega)).mono fun _ out c => ⟨_, _, _, _,
    h.step (r := both m X Y N W k) (r' := both m X Y N' W' k) (if_pos hk) (if_pos hk) h0 hc, c.1.congr fun i _ => ?_, c.2.congr fun i _ => ?_⟩
  · rw [if_pos hk]; unfold both; split <;> grind
  · generalize both m X Y N W k = r, both m X Y N' W' k = r'; unfold both; split <;> grind
theorem wb_spec (hx : IsPts x pt G) (hG : Distinct pt G) (h0 : ∀ i ∈ G, pt i ≠ 0) (ha : Grid a G n e) (hw : w.size = G.length)
    (hl : G.length ≤ 128) (hn : n ≤ 1792) (ht : t < n) (hd : d < 128) : r_wb.Does O [t, n, d, p] [w, a, x] fun _ out => ∃ u : Place → Zp p, IsPts (out 0) u G ∧
      ∀ g, IsPoly (d + 1) g → G.length + d < 2 * (G.filter fun i => (e i).getD t 0 = g (pt i)).length →
        ∀ i ∈ G, (u i ≠ 0 ↔ (e i).getD t 0 = g (pt i)) := by
  have sx := hx.size; have bx := hx.bnd; have sa := ha.size; have ba := ha.bnd
  have := hp.lp_rng
  have sm : G.length * n ≤ 128 * 1792 := Nat.mul_le_mul hl hn
  obtain ⟨E, he⟩ : ∃ E, E = e := ⟨_, rfl⟩
  rw [← he] at ha ⊢
  clear he
  generalize hX : (fun k : Nat => pt G[k]!) = X at hx
  obtain ⟨Y, hY⟩ : ∃ Y, Y = fun k : Nat => (E G[k]!).getD t 0 := ⟨_, rfl⟩
  vc_start
  vc_step 3
  vc_for Fill u u₀ (fun _ => 1) i ∧ Fill v v₀ (fun k => (0 - Y k).val) i ∧ Fill y y₀ (fun k => (sc p * X k).val) i
  · exact ⟨Fill.start, Fill.start, Fill.start⟩
  · have l : n * i + t < G.length * n := lp_row_lt ht (by omega)
    have := ba (n * i + t); have := bx i
    vc
    refine ⟨inv.1.wr (by omega) rfl, inv.2.1.wr (by omega) (eq_val h_j_sub.1 ?_), inv.2.2.wr (by omega) (eq_val h_j_up.1 ?_)⟩
    · rw [h_j_sub.2, ha.lp_at l, (lp_row_div ht).1, (lp_row_div ht).2, hY]; rfl
    · rw [h_j_up.2, hx.lp_at (by omega), ← hX]
  obtain ⟨iu, iv, iy⟩ := inv
  have one : (1 : Zp p).val = 1 := by rw [← lp_nat_one', val_nat (by omega)]
  vc_for (∀ j, j < i → rd v j = (both m X Y (fun _ => 0) (fun _ => 1) j).val) ∧ ∀ j, j < i → rd y j = (sc p * X (if j < m then j else j - m)).val
  · exact ⟨fun j hj => by rw [iv.on hj, both, if_pos hj, zmul_one], fun j hj => by rw [iy.on hj, if_pos hj]⟩
  · vc
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;> rw [rd_wr] <;> split
    · next c => rw [both, if_neg (by omega), one]
    · exact inv.1 j (by omega)
    · next c => rw [inv.2 _ (by omega), if_pos (by omega), if_neg (by omega), c.1]
    · exact inv.2 j (by omega)
  have Vy : IsV (slice y 0 (2 * m)) (2 * m) fun j => sc p * X (if j < m then j else j - m) :=
    ⟨size_slice (by omega), fun j hj => by rw [rd_slice_lt hj, Nat.zero_add, inv.2 j (by omega)]⟩
  have ne : ∀ k, k < m → ∀ i, i < k → X k ≠ X i := fun k hk i hi z => by
    have := lp_pt_ne hG (j := i) (k := k) (by omega) (by omega) (by omega)
    rw [← hX] at z; grind
  vc_for ∃ N W N' W', Two d k X Y N W N' W' e f ∧ IsV (slice u 0 (2 * m)) (2 * m) (both m X Y N W) ∧ IsV (slice v 0 (2 * m)) (2 * m) (both m X Y N' W')
  · refine ⟨_, _, _, _, Two.init, ⟨size_slice (by omega), fun j hj => ?_⟩, size_slice (by omega), fun j hj => ?_⟩
    · rw [rd_slice_lt hj, Nat.zero_add]; dsimp only [both]; split
      · next c => rw [iu.on c, show (1 : Zp p) - Y j * 0 = 1 by grind, one]
      · rw [iu.off (by omega), rd_zeros, Zp.val_zero]
    · rw [rd_slice_lt hj, Nat.zero_add, inv.1 j (by omega)]
  · obtain ⟨N, W, N', W', h, hu, hv⟩ := inv
    have s := h.sum
    have ru : rd (slice u 0 (2 * m)) k = rd u k := by rw [rd_slice_lt (by omega), Nat.zero_add]
    have rv : rd (slice v 0 (2 * m)) k = rd v k := by rw [rd_slice_lt (by omega), Nat.zero_add]
    have z : rd u k = 0 → rd v k ≠ 0 := fun c c' => by
      rw [← ru, hu.get (by omega), both, if_pos hi_k] at c
      rw [← rv, hv.get (by omega), both, if_pos hi_k] at c'
      have c1 := val_inj (c.trans Zp.val_zero.symm); have c2 := val_inj (c'.trans Zp.val_zero.symm)
      exact h.det _ (ne k hi_k) (by clear hu hv Vy ne iu iv iy; grind)
    vc_split
    · vc_call wb_turn O hp hv hu Vy hi_k h.symm (by rw [rv]; omega) (by rw [ru]; omega)
      obtain ⟨_, _, _, _, c1, c2, c3⟩ := h_r_step
      vc
      exact ⟨_, _, _, _, hf ▸ c1.symm, by rwa [slice_splice_same c3.size (by omega)], by rwa [slice_splice_same c2.size (by omega)]⟩
    · vc_call wb_turn O hp hu hv Vy hi_k h (by rw [ru]; omega) (by rw [rv]; omega)
      obtain ⟨_, _, _, _, c1, c2, c3⟩ := h_r_step
      vc
      exact ⟨_, _, _, _, he ▸ c1, by rwa [slice_splice_same c2.size (by omega)], by rwa [slice_splice_same c3.size (by omega)]⟩
  obtain ⟨N, W, N', W', h, hu, hv⟩ := inv
  have fin : ∀ {N W : Zp p → Zp p} {u : Vec}, IsV (slice u 0 (2 * m)) (2 * m) (both m X Y N W) → IsPts (slice u m m) (fun i => W (pt i)) G := fun c => by
    have := c.slice (o := m) (m := m) (by omega)
    rw [slice_slice (by omega), Nat.zero_add] at this
    rw [IsPts, ← hm]
    exact this.congr fun i _ => by rw [both, if_neg (by omega), Nat.add_sub_cancel_left, ← hX]
  subst hX hY
  rw [hm] at h
  vc_split
  · vc
    exact ⟨_, fin hv, fun g hg c => two_end (y := fun i => (E i).getD t 0) hG h0 h.symm (by omega) hg (fun _ z => of_decide_eq_true z) c⟩
  · vc
    exact ⟨_, fin hu, fun g hg c => two_end (y := fun i => (E i).getD t 0) hG h0 h (by omega) hg (fun _ z => of_decide_eq_true z) c⟩
end Threshold.JPf
