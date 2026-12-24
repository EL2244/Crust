import MoulinProg.LFieldA
/-! Contracts of the arithmetic on arrays modulo p. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem _root_.Threshold.JCode.j_zero.spec (a : Vec) : j_zero.Does O [] [a] fun _ out => out 0 = Lang.zeros a.size := by
  vc_start
  vc_for Fill a a₀ (fun _ => 0) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq Is.zeros
theorem _root_.Threshold.JCode.j_copy.spec (a b : Vec) (h : a.size = b.size) : j_copy.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem _root_.Threshold.JCode.j_widen.spec (a b : Vec) (h : a.size = b.size) : j_widen.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem _root_.Threshold.JCode.j_narrow.spec (a b : Vec) (h : a.size = b.size) (hb : Bnd b (2 ^ 32)) : j_narrow.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem _root_.Threshold.JCode.j_same.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a (2 ^ 64)) (hb : Bnd b (2 ^ 64)) :
    j_same.Does O [] [a, b] fun r _ => r = bit (a = b) := by
  vc_start; vc
  vc_for d = 0 ↔ ∀ k, k < i → rd a k = rd b k
  · exact ⟨fun _ k hk => by omega, fun _ => by omega⟩
  · vc!
    rw [or_eq_zero, xor_eq_zero, inv]
    exact ⟨fun e k hk => if c : k < i then e.1 k c else by rw [show k = i by omega]; exact e.2,
      fun e => ⟨fun k hk => e k (by omega), e i (by omega)⟩⟩
  · vc
    exact bit_congr (inv.trans ⟨fun e => vec_ext h fun k hk => e k (by omega), fun e k _ => by rw [e]⟩)
theorem lsum_range_add {R : Type} [Lean.Grind.CommRing R] (a b : Nat) (g : Nat → R) :
    lsum (List.range (a + b)) g = lsum (List.range a) g + lsum (List.range b) fun k => g (a + k) := by
  rw [List.range_add, lsum_append, lsum_map]
section
variable (hp : Md p) {a b w t : Vec} {n m : Nat} {f g u : Nat → Zp p}
include hp
omit hp in
theorem IsV.nat_rd (h : IsV a n f) {i : Nat} (hi : i < n) : nat (rd a i) = f i := by rw [h.get hi, nat_val]
theorem vadd_spec (ha : IsV a n f) (hb : IsV b n g) : j_vadd.Does O [p] [a, b] fun _ out => IsV (out 0) n fun i => f i + g i := by
  have sa := ha.size; have sb := hb.size; have bb := hb.bnd
  vc_start
  vc_for Fill a a₀ (fun i => (f i + g i).val) i
  · exact Fill.start
  · have := inv.bnd ha.bnd fun _ _ => val_lt _
    have := this i; have := bb i
    vc
    exact inv.wr (by omega) (eq_val h_j_add.1 (by rw [h_j_add.2, inv.here, ha.nat_rd (by omega), hb.nat_rd (by omega)]))
  · vc; exact inv.is (by omega)
theorem vsub_spec (ha : IsV a n f) (hb : IsV b n g) : j_vsub.Does O [p] [a, b] fun _ out => IsV (out 0) n fun i => f i - g i := by
  have sa := ha.size; have sb := hb.size; have bb := hb.bnd
  vc_start
  vc_for Fill a a₀ (fun i => (f i - g i).val) i
  · exact Fill.start
  · have := inv.bnd ha.bnd fun _ _ => val_lt _
    have := this i; have := bb i
    vc
    exact inv.wr (by omega) (eq_val h_j_sub.1 (by rw [h_j_sub.2, inv.here, ha.nat_rd (by omega), hb.nat_rd (by omega)]))
  · vc; exact inv.is (by omega)
theorem vup_spec (ha : IsV a n f) : j_vup.Does O [p] [a] fun _ out => IsV (out 0) n fun i => sc p * f i := by
  have sa := ha.size
  vc_start
  vc_for Fill a a₀ (fun i => (sc p * f i).val) i
  · exact Fill.start
  · have := inv.bnd ha.bnd fun _ _ => val_lt _
    have := this i
    vc
    exact inv.wr (by omega) (eq_val h_j_up.1 (by rw [h_j_up.2, inv.here, ha.nat_rd (by omega)]))
  · vc; exact inv.is (by omega)
theorem vscale_spec {c : Nat} {x : Zp p} (ha : IsV a n f) (hc : c = (sc p * x).val) :
    j_vscale.Does O [c, p] [a] fun _ out => IsV (out 0) n fun i => x * f i := by
  have sa := ha.size
  have lc : c < p := hc ▸ val_lt _
  have ec : nat c = sc p * x := by rw [hc, nat_val]
  vc_start
  vc_for Fill a a₀ (fun i => (x * f i).val) i
  · exact Fill.start
  · have := inv.bnd ha.bnd fun _ _ => val_lt _
    have := this i
    vc
    refine inv.wr (by omega) (eq_val h_j_mont.1 (cancel_sc hp ?_))
    rw [h_j_mont.2, inv.here, ha.nat_rd (by omega), ec]; grind
  · vc; exact inv.is (by omega)
theorem axpy_spec {c : Nat} {x : Zp p} (ha : IsV a n f) (hb : IsV b n g) (hc : c = (sc p * x).val) :
    j_axpy.Does O [c, p] [a, b] fun _ out => IsV (out 0) n fun i => f i + x * g i := by
  have sa := ha.size; have sb := hb.size; have bb := hb.bnd
  have lc : c < p := hc ▸ val_lt _
  have ec : nat c = sc p * x := by rw [hc, nat_val]
  vc_start
  vc_for Fill a a₀ (fun i => (f i + x * g i).val) i
  · exact Fill.start
  · have := inv.bnd ha.bnd fun _ _ => val_lt _
    have := this i; have := bb i
    vc
    refine inv.wr (by omega) (eq_val h_j_add.1 ?_)
    have e : nat j_mont_r = x * g i := cancel_sc hp (by rw [h_j_mont.2, hb.nat_rd (by omega), ec]; grind)
    rw [h_j_add.2, inv.here, ha.nat_rd (by omega), e]
  · vc; exact inv.is (by omega)
theorem vmont_spec (ha : IsV a n f) (hb : IsV b n fun i => sc p * g i) : j_vmont.Does O [p] [a, b] fun _ out => IsV (out 0) n fun i => f i * g i := by
  have sa := ha.size; have sb := hb.size; have bb := hb.bnd
  vc_start
  vc_for Fill a a₀ (fun i => (f i * g i).val) i
  · exact Fill.start
  · have := inv.bnd ha.bnd fun _ _ => val_lt _
    have := this i; have := bb i
    vc
    refine inv.wr (by omega) (eq_val h_j_mont.1 (cancel_sc hp ?_))
    rw [h_j_mont.2, inv.here, ha.nat_rd (by omega), hb.nat_rd (by omega)]; grind
  · vc; exact inv.is (by omega)
/-- Bounds on the products of limbs. -/
theorem limb_le {x y : Nat} (hx : x < p) (hy : y < p) : x % 2 ^ 22 * (y % 2 ^ 22) ≤ 2 ^ 44 ∧ x % 2 ^ 22 * (y / 2 ^ 22) ≤ 2 ^ 44 ∧
    x / 2 ^ 22 * (y % 2 ^ 22) ≤ 2 ^ 44 ∧ x / 2 ^ 22 * (y / 2 ^ 22) ≤ 15085456 ∧ (p = 8380417 → x * y ≤ 2 ^ 46) := by
  have := hp.lt
  have p0 : x % 2 ^ 22 * (y % 2 ^ 22) ≤ 2 ^ 22 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
  have p1 : x % 2 ^ 22 * (y / 2 ^ 22) ≤ 2 ^ 22 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
  have p2 : x / 2 ^ 22 * (y % 2 ^ 22) ≤ 2 ^ 22 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
  have p3 : x / 2 ^ 22 * (y / 2 ^ 22) ≤ 3884 * 3884 := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, fun e => ?_⟩
  have : x * y ≤ 2 ^ 23 * 2 ^ 23 := Nat.mul_le_mul (by omega) (by omega)
  omega
theorem dot1_spec {o s : Nat} (hw : IsV w m fun k => sc p * u k) (ha : IsV a n f) (hm : m ≤ 128) (hs : m = 0 ∨ o + s * (m - 1) < n) (hn : n < 2 ^ 40) :
    j_dot1.Does O [o, s, p] [w, a] fun r _ => r = (lsum (List.range m) fun k => u k * f (o + s * k)).val := by
  have sa := ha.size; have sw := hw.size
  vc_start; vc
  vc_for t0 ≤ k * 2 ^ 44 ∧ t1 ≤ k * 2 ^ 45 ∧ t2 ≤ k * 15085456 ∧ (p = 8380417 → t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44 ≤ k * 2 ^ 46) ∧
    (nat (t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44) : Zp p) = sc p * lsum (List.range k) fun k => u k * f (o + s * k)
  · refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    simp only [List.range_zero, lsum_nil, Semiring.mul_zero]; rfl
  · have i0 : s * k ≤ s * (m - 1) := Nat.mul_le_mul_left _ (by omega)
    have i1 : o + s * k < n := by omega
    have b1 := ha.bnd (o + s * k); have b2 := hw.bnd k
    have := hp.lt
    have l := limbs (rd a (o + s * k)) (rd w k)
    obtain ⟨p0, p1, p2, p3, p4⟩ := limb_le hp b1 b2
    obtain ⟨j0, j1, j2, j3, j4⟩ := inv
    vc!
    · refine ⟨by omega, by omega, by omega, fun e => by have := j3 e; have := p4 e; omega, ?_⟩
      rw [lsum_range_succ, Semiring.left_distrib, ← j4, show sc p * (u k * f (o + s * k)) = nat (rd a (o + s * k) * rd w k) by
        rw [nat_mul, ha.nat_rd i1, hw.nat_rd (by omega)]; grind, ← nat_add, ← l]
      congr 1; omega
    all_goals omega
  · obtain ⟨j0, j1, j2, j3, j4⟩ := inv
    have k2 : t2 ≤ 11000000000 := by clear j3 j4; omega
    vc_call red_spec O hp _ _ _ (by omega) (by omega) k2 (fun e => by have := j3 e; omega)
    vc
    refine eq_val h_j_red.1 (cancel_sc hp ?_)
    rw [h_j_red.2, j4]; grind
theorem dot_spec {o s : Nat} (hw : IsV w m fun k => sc p * u k) (ha : IsV a n f) (hs : m = 0 ∨ o + s * (m - 1) < n) (hn : n < 2 ^ 40)
    (ho : o < 2 ^ 40) (hs' : s < 2 ^ 20) (hm : m < 2 ^ 30) :
    j_dot.Does O [o, s, p] [w, a] fun r _ => r = (lsum (List.range m) fun k => u k * f (o + s * k)).val := by
  have sa := ha.size; have sw := hw.size
  have key : ∀ e c, e + c ≤ m → c = 0 ∨ o + s * e + s * (c - 1) < n := fun e c h => by
    by_cases c0 : c = 0
    · exact .inl c0
    · have : s * (e + (c - 1)) ≤ s * (m - 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add] at this; omega
  have sum : ∀ e c, (lsum (List.range e) fun k => u k * f (o + s * k)) + (lsum (List.range c) fun k => u (e + k) * f (o + s * e + s * k)) =
      lsum (List.range (e + c)) fun k => u k * f (o + s * k) := fun e c => by
    rw [lsum_range_add]; simp only [Nat.mul_add, Nat.add_assoc]
  vc_start; vc
  vc_for r = (lsum (List.range (128 * b)) fun k => u k * f (o + s * k)).val
  · rfl
  · have e : 128 * s * b = s * (128 * b) := by grind
    have : s * (128 * b) ≤ 2 ^ 20 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
    have : r < p := inv ▸ val_lt _
    vc_call dot1_spec O hp (u := fun k => u (128 * b + k)) (hw.slice (o := 128 * b) (m := 128) (by omega)) ha (by omega) (by rw [e]; exact key _ _ (by omega)) hn
    have : j_dot1_r < p := h_j_dot1 ▸ val_lt _
    vc
    refine eq_val h_j_add.1 ?_
    rw [h_j_add.2, inv, h_j_dot1, nat_val, nat_val, e, sum, Nat.mul_succ]
  · vc_step 1
    have e' : e = 128 * (m / 2 ^ 7) := by omega
    have : s * e ≤ 2 ^ 20 * 2 ^ 30 := Nat.mul_le_mul (by omega) (by omega)
    have : r < p := inv ▸ val_lt _
    vc_call dot1_spec O hp (u := fun k => u (e + k)) (hw.slice (o := e) (m := m - e) (by omega)) ha (by omega) (key _ _ (by omega)) hn
    have : j_dot1_r_2 < p := h_j_dot1 ▸ val_lt _
    vc
    refine eq_val h_j_add.1 ?_
    rw [h_j_add.2, inv, h_j_dot1, nat_val, nat_val, ← e', sum, show e + (m - e) = m by omega]
theorem comb_spec {r : Vec} {c : Nat} (hw : IsV w m fun k => sc p * u k) (ha : IsV a n f) (hr : r.size = c) (hs : c * m ≤ n) (hn : n < 2 ^ 30)
    (hc : c < 2 ^ 20) : j_comb.Does O [p] [r, w, a] fun _ out => IsV (out 0) c fun t => lsum (List.range m) fun k => u k * f (c * k + t) := by
  vc_start
  vc_for Fill r r₀ (fun t => (lsum (List.range m) fun k => u k * f (c * k + t)).val) t
  · exact Fill.start
  · have hm : m ≤ c * m := Nat.le_mul_of_pos_left _ (by omega)
    have h1 : m = 0 ∨ t + c * (m - 1) < n := by
      cases m with
      | zero => exact .inl rfl
      | succ m => rw [Nat.mul_succ] at hs; right; simp only [Nat.add_sub_cancel]; omega
    vc_call dot_spec O hp hw ha (s := c) (o := t) h1 (by omega) (by omega) hc (by omega)
    vc
    exact inv.wr (by omega) (by rw [h_j_dot]; simp only [Nat.add_comm])
  · vc; exact inv.is (by omega)
theorem powers_spec {x : Zp p} : j_powers.Does O [x.val, p] [w] fun _ out => IsV (out 0) w.size fun k => sc p * x ^ k := by
  have := hp.lt
  have := val_lt x
  generalize hy : x = y at *
  vc_start; vc
  have hb := h_j_up_0
  rw [nat_val] at hb
  vc_for Fill w w₀ (fun k => (sc p * y ^ k).val) k ∧ r < p ∧ (nat r : Zp p) = sc p * y ^ k
  · exact ⟨Fill.start, h_j_up.1, by rw [h_j_up.2, nat_one, Semiring.pow_zero]⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc
    refine ⟨i1.wr (by omega) (eq_val i2 i3), h_j_mont.1, cancel_sc hp ?_⟩
    rw [h_j_mont.2, i3, hb.2, Semiring.pow_succ]; grind
  · vc; exact inv.1.is sz_w
theorem binv_spec (ha : IsV a n f) (ht : t.size = n) (h0 : ∀ i, i < n → f i ≠ 0) (hn : n < 2 ^ 40) :
    j_binv.Does O [p] [a, t] fun _ out => IsV (out 0) n (fun i => sc p * (f i)⁻¹) ∧ (out 1).size = n ∧ Bnd (out 1) p := by
  have := hp.lt
  have z := sc_ne hp
  have sa := ha.size
  let c : Nat → Zp p := fun k => Nat.rec (sc p) (fun k y => y * f k * (sc p)⁻¹) k
  have c0 : c 0 = sc p := rfl
  have cs : ∀ k, c (k + 1) = c k * f k * (sc p)⁻¹ := fun _ => rfl
  have cz : ∀ k, k ≤ n → c k ≠ 0 := fun k hk => by
    induction k with
    | zero => exact z
    | succ k ih => have := ih (by omega); have := h0 k (by omega); rw [cs]; grind
  clear_value c
  vc_start; vc
  vc_for Fill t t₀ (fun k => (c k).val) k ∧ r < p ∧ nat r = c k
  · exact ⟨Fill.start, h_j_up.1, by rw [h_j_up.2, nat_one, c0, zmul_one]⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have := ha.bnd k
    vc
    refine ⟨i1.wr (by omega) (eq_val i2 i3), h_j_mont.1, cancel_sc hp ?_⟩
    rw [h_j_mont.2, i3, ha.nat_rd (by omega), cs]; grind
  · obtain ⟨i1, i2, i3⟩ := inv
    have T : IsV t n c := i1.is (by omega)
    vc
    vc_for (∀ k, k < n → rd a k = if n - j ≤ k then (sc p * (f k)⁻¹).val else (f k).val) ∧ r < p ∧ nat r * c (n - j) = sc p
    · refine ⟨fun k hk => by rw [if_neg (by omega), ha.get hk], h_j_up.1, ?_⟩
      have := cz n (Nat.le_refl _)
      rw [h_j_up.2, h_j_inv.2, i3, Nat.sub_zero]; grind
    · obtain ⟨j1, j2, j3⟩ := inv
      have e : rd a (n - 1 - j) = (f (n - 1 - j)).val := by rw [j1 _ (by omega), if_neg (by omega)]
      have := val_lt (f (n - 1 - j)); have := T.bnd (n - 1 - j)
      have u : n - j = n - 1 - j + 1 := by omega
      have v : n - (j + 1) = n - 1 - j := by omega
      rw [u, cs] at j3
      have := h0 (n - 1 - j) (by omega)
      vc!
      refine ⟨fun k hk => ?_, h_j_mont.1, ?_⟩
      · rw [rd_wr]; split
        · next c =>
          rw [c.1, if_pos (by omega)]
          refine eq_val h_j_mont_0.1 (cancel_sc hp ?_)
          rw [h_j_mont_0.2, T.nat_rd (by omega)]; grind
        · rw [j1 k hk]; congr 1; apply propext; omega
      · have := h_j_mont.2
        rw [e, nat_val] at this
        rw [v]; grind
    · vc
      exact ⟨⟨by omega, fun k hk => by rw [inv.1 k hk, if_pos (by omega)]⟩, T.size, T.bnd⟩
end
end Threshold.JPf
