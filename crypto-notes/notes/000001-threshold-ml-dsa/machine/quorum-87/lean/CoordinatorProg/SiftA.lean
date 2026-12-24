import CoordinatorProg.SiftDef
/-! Contracts for the test of columns, the move of rows, and values at points. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open Fields MM Threshold.Lang Threshold.Moulin Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p] (hp : Md p) {pt : Place → Zp p} {G : List Place} {e : Place → List (Zp p)} {a x w r y : Vec}
  {d n : Nat} {c : Zp p → List (Zp p)}

theorem _root_.Threshold.JCode.r_in.spec (x : Vec) (y : Nat) : r_in.Does O [y] [x] fun r _ => r = bit (∃ k, k < x.size ∧ rd x k = y) := by
  vc_start
  vc
  vc_for r = bit (∃ j, j < k ∧ rd x j = y)
  · rw [bit_neg fun ⟨_, h, _⟩ => by omega]
  · vc_split
    · vc
      rw [bit_pos ⟨k, by omega, by simpa using hc⟩]
    · vc
      rw [inv]
      exact bit_congr ⟨fun ⟨j, h, z⟩ => ⟨j, by omega, z⟩, fun ⟨j, h, z⟩ => ⟨j, by
        by_cases q : j = k
        · subst q; simp [z] at hc
        · omega, z⟩⟩
  · vc
    exact inv
theorem sift_sum {m t : Nat} (hm : G.length = m) (ht : t < n) (z : Zp p) :
    (lsum (List.range m) fun k => lag pt G G[k]! z * (e G[(n * k + t) / n]!).getD ((n * k + t) % n) 0) = interp pt G (fun i => (e i).getD t 0) z := by
  rw [← lsum_lag, hm]
  exact lsum_congr fun u _ => by rw [(lp_row_div ht).1, (lp_row_div ht).2]
theorem sift_tab (f : Nat → Zp p) {t : Nat} (h : t < n) : (tab n f).getD t 0 = f t := by simp [tab, List.getD_eq_getElem?_getD, h]
theorem sift_snoc {α : Type} [Inhabited α] {H : List α} (v : α) {j : Nat} (h : j < H.length) : (H ++ [v])[j]! = H[j]! := by
  rw [getElem!_pos H j h, getElem!_pos _ j (by simp; omega), List.getElem_append_left h]
theorem sift_take {α : Type} [Inhabited α] {H : List α} {k : Nat} (h : k < H.length) : H.take (k + 1) = H.take k ++ [H[k]!] := by
  rw [getElem!_pos H k h, List.take_succ_eq_append_getElem h]
include hp
theorem miss_spec (hx : IsPts x pt G) (hG : Distinct pt G) (ha : Grid a G n e) (hd : d < G.length) (hl : G.length ≤ 128) (hn : n ≤ 1792) :
    r_miss.Does O [d, n, p] [a, x] fun r _ => r ≤ n ∧ (r = n → ∀ t, t < n → Cons pt d G fun i => (e i).getD t 0) ∧
      (r < n → ¬ Cons pt d G fun i => (e i).getD r 0) := by
  obtain ⟨g, rfl⟩ : ∃ g, g = d := ⟨_, rfl⟩
  have sx := hx.size
  have bx := hx.bnd
  have sa := ha.size
  have ba := ha.bnd
  have := hp.lp_rng
  have ln : (G.take (g + 1)).length = g + 1 := by simp; omega
  have X := hx.lp_take (m := g + 1) hd
  have sm : G.length * n ≤ 128 * 1792 := Nat.mul_le_mul hl hn
  vc_start
  vc_step 1
  vc_cut g + 1 < G.length → IsV (slice d 0 (g + 1)) (G.take (g + 1)).length fun k => sc p * den pt (G.take (g + 1)) (G.take (g + 1))[k]!
  · vc_split
    · vc_call fun (d t : Vec) (a : d.size = (G.take (g + 1)).length) (b : t.size = (G.take (g + 1)).length) => dens_spec O hp X (hG.take _) a b (by omega)
      vc
      intro _
      rw [slice_splice_same (by omega) (by rw [size_zeros]; omega)]
      exact h_j_dens.1
    · vc
      intro z
      simp at hc; omega
  vc_for r ≤ n ∧ (r = n → ∀ u, g + 1 ≤ u → u < k → ∀ t, t < n → interp pt (G.take (g + 1)) (fun j => (e j).getD t 0) (pt G[u]!) = (e G[u]!).getD t 0) ∧
    (r < n → ¬ Cons pt g G fun i => (e i).getD r 0)
  · exact ⟨by omega, fun _ u a b => by omega, fun _ => by omega⟩
  · vc_split
    · have key := fun (w : Vec) (a : w.size = g + 1) => nums_spec O (y := pt G[k]!) hp X (hG.take _) (a.trans ln.symm) (hcut (by omega)) (by omega)
      rw [← hx.get (i := k) (by omega)] at key
      vc_call key
      have Wv := h_j_nums
      rw [ln] at Wv
      vc_for r ≤ n ∧ (r = n → ∀ s, s < t → interp pt (G.take (g + 1)) (fun j => (e j).getD s 0) (pt G[k]!) = (e G[k]!).getD s 0) ∧
        (r < n → ¬ Cons pt g G fun i => (e i).getD r 0)
      · exact ⟨inv.1, fun _ s h => by omega, inv.2.2⟩
      · have l1 := lp_row_lt hi_t hd
        have l2 : n * k + t < G.length * n := lp_row_lt hi_t (by omega)
        vc_call dot1_spec O (o := t) (s := n) hp Wv ha (by omega) (.inr (by rw [Nat.add_sub_cancel]; omega)) (by omega)
        have v1 : j_dot1_r = (interp pt (G.take (g + 1)) (fun j => (e j).getD t 0) (pt G[k]!)).val := by
          rw [h_j_dot1, ← lsum_lag, ln]
          exact congrArg _ (lsum_congr fun u hu => by
            rw [Nat.add_comm t, (lp_row_div hi_t).1, (lp_row_div hi_t).2, lp_pos_take (G := G) (List.mem_range.1 hu) hd])
        have v2 : rd a (n * k + t) = ((e G[k]!).getD t 0).val := by rw [ha.get l2, (lp_row_div hi_t).1, (lp_row_div hi_t).2]
        vc_split
        · vc
          refine ⟨by omega, fun _ => by omega, fun _ z => ?_⟩
          have := (lp_cons_iff hG hd _).1 z k lo_k (by omega)
          have q : j_dot1_r = rd a (n * k + t) := by rw [v1, v2, this]
          simp [q] at hc
        · vc
          refine ⟨inv.1, fun z => forall_lt_succ'.2 ⟨inv.2.1 z, val_inj ?_⟩, inv.2.2⟩
          rw [← v1, ← v2]
          simpa using hc
      · vc
        refine ⟨inv.1, fun z u a b => if q : u = k then q ▸ inv.2.1 z else inv_0.2.1 (by simpa using hc) u a (by omega), inv.2.2⟩
    · vc
      exact ⟨inv.1, fun z => by simp [z] at hc, inv.2.2⟩
  · vc
    exact ⟨inv.1, fun z t ht => (lp_cons_iff hG hd _).2 fun u a b => inv.2.1 z u a (by omega) t ht, inv.2.2⟩
theorem keep_spec (hx : IsPts x pt G) (ha : Grid a G n e) {u : Place → Zp p} (hw : IsPts w u G) (hl : G.length ≤ 128) (hn : n ≤ 1792) :
    r_keep.Does O [n] [a, x, w] fun r out => let H := G.filter (u · ≠ 0)
      r = H.length ∧ Bnd (out 0) p ∧ Bnd (out 1) p ∧ Grid (slice (out 0) 0 (r * n)) H n e ∧ IsPts (slice (out 1) 0 r) pt H := by
  have sx := hx.size
  have bx := hx.bnd
  have sa := ha.size
  have ba := ha.bnd
  have sw := hw.size
  have := hp.lp_rng
  have sm : G.length * n ≤ 128 * 1792 := Nat.mul_le_mul hl hn
  vc_start
  vc_step 1
  vc_for c ≤ k ∧ Bnd a p ∧ Bnd x p ∧ (∀ j, k ≤ j → rd x j = rd x₀ j) ∧ (∀ z, n * k ≤ z → rd a z = rd a₀ z) ∧
    ∀ H, H = (G.take k).filter (u · ≠ 0) → c = H.length ∧ ∀ j, j < c → rd x j = (pt H[j]!).val ∧ ∀ t, t < n → rd a (n * j + t) = ((e H[j]!).getD t 0).val
  · exact ⟨by omega, ba, bx, fun _ _ => rfl, fun _ _ => rfl, fun H h => ⟨by simp [h], fun j hj => by omega⟩⟩
  · obtain ⟨i1, i2, i3, i4, i5, i6⟩ := inv
    obtain ⟨i6, i7⟩ := i6 _ rfl
    have lk : k < G.length := by omega
    have wk := hw.get lk
    have m1 : n * c ≤ n * k := Nat.mul_le_mul_left _ i1
    have m2 : n * (k + 1) ≤ G.length * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ lk
    have m3 : n * (k + 1) = n * k + n := Nat.mul_succ ..
    vc_split
    · have uk : u G[k]! ≠ 0 := fun z => by rw [z, Zp.val_zero] at wk; simp [wk] at hc
      vc_step 1
      vc_for Bnd a p ∧ (∀ s, s < t → rd a (n * c + s) = rd a₀ (n * k + s)) ∧ ∀ z, z < n * c ∨ n * c + t ≤ z → rd a z = rd a₀ z
      · exact ⟨i2, fun _ h => by omega, fun _ _ => rfl⟩
      · have b1 := inv.1
        vc
        refine ⟨b1.wr (b1 _), forall_lt_succ'.2 ⟨fun s h => ?_, ?_⟩, fun z h => ?_⟩
        · rw [rd_wr_ne (by omega), inv.2.1 s h]
        · rw [rd_wr_same (by omega), inv.2.2 _ (by omega)]
        · rw [rd_wr_ne (by omega), inv.2.2 _ (by omega)]
      · vc
        refine ⟨by omega, inv.1, i3.wr (i3 _), fun j h => ?_, fun z h => ?_, fun H h => ?_⟩
        · rw [rd_wr_ne (by omega), i4 j (by omega)]
        · rw [inv.2.2 z (by omega), i5 z (by omega)]
        · rw [sift_take lk, List.filter_append, List.filter_cons_of_pos (by simpa using uk), List.filter_nil] at h
          subst h
          refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun j hj => ?_⟩
          by_cases q : j = c_0
          · have z : ((G.take k).filter (u · ≠ 0) ++ [G[k]!])[j]! = G[k]! := by rw [q, i6]; simp
            rw [z, q, rd_wr_same (by omega), i4 k (by omega), hx.get lk]
            refine ⟨rfl, fun t ht => ?_⟩
            rw [inv.2.1 t ht, i5 _ (by omega), ha.get (by omega), (lp_row_div ht).1, (lp_row_div ht).2]
          · have lt : j < c_0 := by omega
            rw [sift_snoc _ (by omega), rd_wr_ne q]
            refine ⟨(i7 j lt).1, fun t ht => ?_⟩
            have := lp_row_lt ht lt
            rw [inv.2.2 _ (.inl (by rw [Nat.mul_comm n c_0]; exact this)), (i7 j lt).2 t ht]
    · have uk : u G[k]! = 0 := val_inj (by rw [← wk, Zp.val_zero]; simpa using hc)
      vc
      refine ⟨by omega, i2, i3, fun j h => i4 j (by omega), fun z h => i5 z (by omega), fun H h => ?_⟩
      rw [sift_take lk, List.filter_append, List.filter_cons_of_neg (by simpa using uk), List.filter_nil, List.append_nil] at h
      subst h
      exact ⟨i6, i7⟩
  · vc
    obtain ⟨i1, i2, i3, -, -, i6⟩ := inv
    obtain ⟨i6, i7⟩ := i6 _ rfl
    rw [List.take_length] at i6 i7
    have m1 : c * n ≤ G.length * n := Nat.mul_le_mul_right _ (by omega)
    refine ⟨i6, i2, i3, ⟨by rw [size_slice (by omega), i6], fun z hz => ?_⟩, by rw [size_slice (by omega), i6], fun j hj => ?_⟩
    · rw [← i6] at hz
      have n0 : 0 < n := Nat.pos_of_ne_zero fun q => by rw [q] at hz; omega
      have := (i7 (z / n) ((Nat.div_lt_iff_lt_mul n0).2 hz)).2 _ (Nat.mod_lt z n0)
      rw [Nat.div_add_mod] at this
      rw [rd_slice_lt hz, Nat.zero_add, this]
    · rw [← i6] at hj
      rw [rd_slice_lt hj, Nat.zero_add, (i7 j hj).1]
theorem at_spec (h : Found pt d n c a x) (hr : r.size = n) (hd : d < 128) (hn : n ≤ 1792) (z : Zp p) :
    r_at.Does O [d, z.val, p] [r, a, x] fun _ out => IsV (out 0) n fun t => (c z).getD t 0 := by
  obtain ⟨s1, s2, G, e, hG, ln, X, A, hc⟩ := h
  subst hr
  have sm : (d + 1) * r.size ≤ 128 * 1792 := Nat.mul_le_mul hd hn
  vc_start
  vc_call fun (w : Vec) (a : w.size = G.length) => lag_spec O (y := z) hp X hG a (by omega)
  vc_call comb_spec O (r := r) hp h_j_lag A rfl (Nat.le_of_eq (Nat.mul_comm ..)) (by rw [ln]; omega) (by omega)
  vc
  exact h_j_comb.congr fun t ht => by rw [sift_sum rfl ht, hc, sift_tab _ ht]
theorem all_spec (h : Found pt d n c a x) {m : Nat} {z : Nat → Zp p} (hy : IsV y m z) (hr : r.size = m * n) (hm : m ≤ 256) (hd : d < 128)
    (hn : n ≤ 1792) : r_all.Does O [d, n, p] [r, a, x, y] fun _ out => IsV (out 0) (m * n) fun u => (c (z (u / n))).getD (u % n) 0 := by
  obtain ⟨s1, s2, G, ee, hG, ln, X, A, hc⟩ := h
  have sm : (d + 1) * n ≤ 128 * 1792 := Nat.mul_le_mul hd hn
  have sn : m * n ≤ 256 * 1792 := Nat.mul_le_mul hm hn
  have sy := hy.size
  vc_start
  vc_call fun (d t : Vec) (a : d.size = G.length) (b : t.size = G.length) => dens_spec O hp X hG a b (by omega)
  have Dv := h_j_dens.1
  vc_for Fill r r₀ (fun u => ((c (z (u / n))).getD (u % n) 0).val) (n * k)
  · exact Fill.start
  · have m2 : n * k + n ≤ m * n := by rw [← Nat.mul_succ, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have key := fun (w : Vec) (a : w.size = d + 1) => nums_spec O (y := z k) hp X hG (a.trans ln.symm) Dv (by omega)
    rw [← hy.get (i := k) (by omega)] at key
    vc_call key
    vc_call fun (r : Vec) (h : r.size = n) => comb_spec O hp h_j_nums A h (Nat.le_of_eq (Nat.mul_comm ..)) (by rw [ln]; omega) (by omega)
    vc
    refine inv.row h_j_comb.size (by omega) fun t ht => ?_
    rw [h_j_comb.get ht, sift_sum rfl ht, (lp_row_div ht).1, (lp_row_div ht).2, hc, sift_tab _ ht]
  · vc
    exact (inv.cast (Nat.mul_comm ..)).is (by omega)
end Threshold.JPf
