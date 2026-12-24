import CoordinatorProg.RSheetA
/-! The tests of the start. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {s : Sheet} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}
theorem shape_run {v : Vec} {n : Nat} (sv : v.size = 2 * n + 2) (bv : Bnd v 256) (hn : n ≤ 3) :
    r_shape.Does O [n] [v] fun r _ => r = bit ((1024 ≤ cod v n ∧ cod v n < 1048) ∧ Good (cod v) (fun _ => True) n n) := by
  vc_start
  vc_call code_run O (k := n) bv (by omega) (by omega)
  vc_step 1
  vc_for ok = bit ((1024 ≤ cod v n ∧ cod v n < 1048) ∧ Good (cod v) (fun _ => True) n k)
  · rw [h_j_code]; exact bit_congr ⟨fun x => ⟨x, nofun⟩, And.left⟩
  · vc_call code_run O (k := k) bv (by omega) (by omega)
    have e1 := h_j_code
    vc_call code_run O (k := k + 1) bv (by omega) (by omega)
    vc_step 1
    vc_for ok = bit ((((1024 ≤ cod v n ∧ cod v n < 1048) ∧ Good (cod v) (fun _ => True) n k) ∧ cod v k < 1024 ∧ cod v k < cod v (k + 1)) ∧
      ∀ x, x < u → cod v x % 32 ≠ cod v k % 32)
    · rw [hok, inv, bit_both, bit_both, h_j_code, e1]
      exact bit_congr ⟨fun x => ⟨⟨x.1.1, x.1.2, x.2⟩, nofun⟩, fun x => ⟨⟨x.1.1, x.1.2.1⟩, x.1.2.2⟩⟩
    · vc
      rw [hok, inv, bit_both]
      refine bit_congr ?_
      rw [Nat.forall_lt_succ_right, (cod_lt bv u).2.1, (cod_lt bv k).2.1]
      exact and_assoc
    · vc
      rw [inv, good_succ]
      exact bit_same ⟨fun x => ⟨x.1.1.1, x.1.1.2, trivial, fun _ => ⟨x.1.2, x.2⟩⟩, fun x => ⟨⟨⟨x.1, x.2.1⟩, (x.2.2.2 hi_k).1⟩, (x.2.2.2 hi_k).2⟩⟩
  · vc
    exact inv
theorem sh_lt {x : Nat} : x - 1024 < 24 ↔ x < 1048 := by omega
theorem shape_spec (ha : a.size = 2 * k + 2 ∧ Bnd a 256) (hk : 1 ≤ k ∧ k ≤ 3) :
    r_shape.Does O [k] [a] fun r _ => r = bit (Shape (codesOf a.toList) ∧ phNo (codesOf a.toList) < 24) := by
  refine (shape_run O ha.1 ha.2 hk.2).mono fun _ _ e => e.trans (bit_same ?_)
  have g := good_iff (g := cod a) (Q := (· < 1048)) hk fun _ c => Nat.lt_trans c (by decide)
  rw [codes_eq, show a.size / 2 = k + 1 by omega, codes_facts.2.2, sh_lt]
  refine ⟨fun x => ⟨(g.1 ⟨x.1.1, good_succ.2 ⟨fun j hj => ⟨Nat.lt_trans ((x.2 j hj).2 hj).1.1 (by decide), (x.2 j hj).2⟩, x.1.2, by omega⟩⟩).1, x.1.2⟩,
    fun x => ?_⟩
  have y := g.2 ⟨x.1, mem_tab.2 fun j hj => if e : j = k then e ▸ x.2 else Nat.lt_trans (pair_tab.1 x.1.1 k j (by omega) (by omega)) x.2⟩
  exact ⟨⟨y.1, x.2⟩, fun j hj => ⟨trivial, (y.2 j (by omega)).2⟩⟩
theorem rfit_spec (ha : a.size = 4 ∧ Bnd a 256) (hb : b.size ≤ 128 ∧ Bnd b 256) (hx : x.size = 4 * l ∧ l ≤ 6144 ∧ Bnd x 256) :
    r_fit.Does O [] [a, b, x] fun r _ => r = bit ((192 < rd a 1 ∧ 2 * rd a 1 < 384 + b.size ∧ rd a 2 ≤ 128) ∧ b.toList.Pairwise (· < ·) ∧
      (∀ y ∈ b.toList, y < rd a 2) ∧ ∀ t, t < l → Num.le x.toList (4 * t) 4 < 8380417) := by
  obtain ⟨sa, ba⟩ := ha
  obtain ⟨sb, bb⟩ := hb
  obtain ⟨sx, lx, bx⟩ := hx
  obtain ⟨C, hC⟩ : ∃ C, C ↔ (192 < rd a 1 ∧ 2 * rd a 1 < 384 + b.size ∧ rd a 2 ≤ 128) := ⟨_, Iff.rfl⟩
  vc_start
  vc
  vc_for ok = bit (C ∧ ∀ t, t < k → rd b t < rd a 2 ∧ (t ≠ 0 → rd b (t - 1) < rd b t))
  · exact bit_same ⟨fun c => ⟨hC.2 (and_assoc.1 c), nofun⟩, fun c => and_assoc.2 (hC.1 c.1)⟩
  · vc
    · rw [hok, hok_0, inv, bit_both, bit_both]
      refine bit_same ?_
      rw [forall_lt_succ']
      exact ⟨fun c => ⟨c.1.1.1, c.1.1.2, c.1.2, fun _ => c.2⟩, fun c => ⟨⟨⟨c.1, c.2.1⟩, c.2.2.1⟩, c.2.2.2 hc⟩⟩
    · rw [hok, inv, bit_both]
      refine bit_same ?_
      rw [forall_lt_succ']
      exact ⟨fun c => ⟨c.1.1, c.1.2, c.2, fun n => absurd n hc⟩, fun c => ⟨⟨c.1, c.2.1⟩, c.2.2.1⟩⟩
  vc_for ok = bit ((C ∧ ∀ t, t < b.size → rd b t < rd a 2 ∧ (t ≠ 0 → rd b (t - 1) < rd b t)) ∧ ∀ t, t < k → Num.le x.toList (4 * t) 4 < 8380417)
  · rw [inv]; exact bit_same ⟨fun c => ⟨c, nofun⟩, And.left⟩
  · vc
    rw [hok, inv, bit_both, h_load32.1, le_slice_zero (Nat.le_refl _)]
    exact bit_same (by rw [forall_lt_succ']; exact and_assoc)
  · vc
    rw [inv, show 4 * l / 2 ^ 2 = l by omega]
    refine bit_same ?_
    rw [← hC, toList_eq_map (a := b) rfl, ← tab, pair_tab, mem_tab]
    exact ⟨fun c => ⟨c.1.1, fun j i p q => rising (n := j) (fun t ht => (c.1.2 (t + 1) (by omega)).2 (by omega)) j i p (by omega),
      fun t ht => (c.1.2 t ht).1, c.2⟩, fun c => ⟨⟨c.1, fun t ht => ⟨c.2.2.1 t ht, fun z => c.2.1 t (t - 1) (by omega) ht⟩⟩, c.2.2.2⟩⟩
theorem sheet_spec (M : Bytes) (hM : M ≠ []) {v z : Vec} (bv : Bnd v 256) (bz : Bnd z 256) (bx : Bnd x 256) : r_sheet.Does O [] [v, z, x] fun r _ =>
    (∀ s, Reads s v.toList M z.toList x.toList → r = s.n) ∧ ((¬ ∃ s, Reads s v.toList M z.toList x.toList) → r = 0) := by
  have sx : ∀ s, Reads s v.toList M z.toList x.toList → x.size = 16128 := fun s R => by
    rw [size_of_toList R.yp, JPf.length_encQ, length_tab]
  vc_start
  vc_step 1
  vc_split
  · vc_step 2
    vc_split
    · have n3 : 1 ≤ n ∧ n ≤ 3 ∧ v.size = 34 + 2 * n := by omega
      vc_call shape_spec O (k := n) ⟨size_slice (by omega), bv.slice⟩ (by omega)
      vc_call rfit_spec O (l := 2048 * n) ⟨size_slice (by omega), bz.slice⟩ ⟨by rw [size_slice (by omega)]; omega, bz.slice⟩
        ⟨by rw [size_slice (by omega)]; omega, by omega, bz.slice⟩
      vc_call valid_spec O (p := Fields.q) Md.q (n := 5376) hc_0.2 bx (by decide)
      have w : ∀ t, t < 2048 * n → Num.le (slice z 2732 (8192 * n)).toList (4 * t) 4 = Num.le z.toList (2732 + 4 * t) 4 := fun t ht =>
        le_slice (by omega)
      subst hy
      have key : ∀ Q : Prop, a &&& b &&& j_valid_r = bit Q → (Q ↔ ∃ s, Reads s v.toList M z.toList x.toList) → ∀ r, r = n * (a &&& b &&& j_valid_r) →
          (∀ s, Reads s v.toList M z.toList x.toList → r = s.n) ∧ ((¬ ∃ s, Reads s v.toList M z.toList x.toList) → r = 0) := fun Q e q r hr =>
        ⟨fun s R => by rw [hr, e, bit_pos (q.2 ⟨s, R⟩)]; have := (parts_of R bz).n; omega, fun N => by rw [hr, e, bit_neg fun c => N (q.1 c)]; rfl⟩
      have b1 : a &&& b &&& j_valid_r ≤ 1 := Nat.le_trans Nat.and_le_right (h_j_valid ▸ bit_le)
      have b2 := Nat.mul_le_mul n3.2.1 b1
      vc
      refine key _ (by rw [h_r_shape, h_r_fit, h_j_valid, bit_both, bit_both]; exact bit_same Iff.rfl) ?_ _ hr
      rw [rd_slice_lt (by decide), rd_slice_lt (by decide), size_slice (by omega)]
      refine ⟨fun ⟨⟨c1, c2, c3, c4, c5⟩, t, c6, c7⟩ => ?_, fun ⟨s, R⟩ => ?_⟩
      · rw [← c7, encZ_Q]
        exact reads_of M bv bz n3.2.2 (by omega) c1 c2 c3 c4 (fun t ht => w t ht ▸ c5 t ht) c6 hM
      · have p := parts_of R bz
        have := p.n
        have := p.head
        obtain rfl : n = s.n := by omega
        rw [show z.size - (2732 + 8192 * s.n) = s.S.length by omega, p.S.1, p.I.2.1]
        refine ⟨⟨p.I.2.2, by simp only [Nat.reduceAdd]; omega, List.pairwise_map.2 p.S.2.1, List.forall_mem_map.2 p.S.2.2, fun t ht => ?_⟩, _, length_tab .., by rw [encZ_Q, R.yp]⟩
        rw [w t ht, show 2732 + 4 * t = 2732 + 8192 * (t / 2048) + 4 * (t % 2048) by omega, (p.w _ (by omega)).2 _ (by omega)]
        exact valQ_lt _
    · vc
      exact ⟨fun s R => by have := (parts_of R bz).n; have := (parts_of R bz).head; omega, fun _ => rfl⟩
  · vc
    exact ⟨fun s R => by have := (parts_of R bz).n; have := sx s R; omega, fun _ => rfl⟩
end Threshold.RPf
