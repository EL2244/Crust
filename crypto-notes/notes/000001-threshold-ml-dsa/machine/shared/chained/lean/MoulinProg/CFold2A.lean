import MoulinProg.CFold1A
/-! Sums for the far points of the second fold. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Packed.Example (trueFold)

theorem c_lprod_succ (n : Nat) (f : Nat → FP) : lprod (List.range (n + 1)) f = lprod (List.range n) f * f n := by
  rw [List.range_succ, lprod_append, lprod_cons, lprod_nil]; grind
theorem c_lprod_rev (n : Nat) (f : Nat → FP) : lprod (List.range n) f = lprod (List.range n) fun k => f (n - 1 - k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [c_lprod_succ, ih, List.range_succ_eq_map, lprod_cons, lprod_map,
      lprod_congr (g := fun k => f (n - 1 - k)) (f := fun k => f (n + 1 - 1 - (k + 1))) fun k _ => by congr 1; omega]
    show _ = f (n + 1 - 1 - 0) * _
    rw [show n + 1 - 1 - 0 = n by omega]; grind
theorem lag_far {n j y : Nat} (hj : j < n) (hy : n ≤ y) (hP : y < 16291530649) : lag (nat : Nat → FP) (List.range n) j (nat y) =
    lprod (List.range n) (fun k => nat (y - k)) * ((nat (y - j))⁻¹ * den nat (List.range n) j) := by
  have m := List.mem_range.2 hj
  have e : (List.range n).filter (· ≠ j) = (List.range n).erase j := by
    rw [List.nodup_range.erase_eq_filter]; congr 1; funext k; simp [bne]; by_cases h : k = j <;> simp [h]
  have s : ∀ k, k < n → (nat y : FP) - nat k = nat (y - k) := fun k hk => by
    have := nat_add (p := Fields.P) (y - k) k
    rw [show y - k + k = y by omega] at this; grind
  have n0 : (nat (y - j) : FP) ≠ 0 := nat_ne_zero (by omega) (by show y - j < 16291530649; omega)
  rw [lag, lprod_mul, lprod_perm (List.perm_cons_erase m), lprod_cons, ← e, den,
    lprod_congr (g := fun k => nat (y - k)) fun k hk => s k (List.mem_range.1 (List.mem_filter.1 hk).1)]
  grind
theorem c_limbs (x w : Nat) : x % 2 ^ 22 * (w % 2 ^ 22) + (x % 2 ^ 22 * (w / 2 ^ 22) + x / 2 ^ 22 * (w % 2 ^ 22)) * 2 ^ 22 +
    x / 2 ^ 22 * (w / 2 ^ 22) * 2 ^ 44 = x * w := by
  have a := Nat.mod_add_div x (2 ^ 22)
  have b := Nat.mod_add_div w (2 ^ 22)
  generalize x % 2 ^ 22 = x0 at *
  generalize x / 2 ^ 22 = x1 at *
  generalize w % 2 ^ 22 = w0 at *
  generalize w / 2 ^ 22 = w1 at *
  subst a b; grind

variable (O : Oracle)
theorem far_spec {r a0 a1 iv : Vec} {m y : Nat} {V u : Nat → FP} (sr : r.size = 16) (s0 : a0.size = 40960) (s1 : a1.size = 40960) (si : iv.size = 5120)
    (b0 : Bnd a0 4194304) (b1 : Bnd a1 3885) (ha : ∀ z, z < 16 * (m + 1) → rd a0 z = (V z).val % 2 ^ 22 ∧ rd a1 z = (V z).val / 2 ^ 22)
    (hi : ∀ d, 1 ≤ d → d ≤ 2 * m → rd iv d = (sc Fields.P * u d).val) (hm : m ≤ 2559) (hy : m + 1 ≤ y ∧ y ≤ 2 * m) :
    j_far.Does O [m, y] [r, a0, a1, iv] fun _ out => IsV (out 0) 16 fun k => lsum (List.range (m + 1)) fun j => u (y - j) * V (16 * j + k) := by
  generalize hS : (fun n k => lsum (List.range n) fun j => u (y - j) * V (16 * j + k)) = S
  have S0 : ∀ k, S 0 k = 0 := fun k => by subst hS; rfl
  have S1 : ∀ n k, S (n + 1) k = S n k + u (y - n) * V (16 * n + k) := fun n k => by subst hS; exact lsum_range_succ _ _
  have S2 : (fun k => lsum (List.range (m + 1)) fun j => u (y - j) * V (16 * j + k)) = S (m + 1) := by subst hS; rfl
  rw [S2]
  clear hS S2
  vc_start
  vc_step 1
  vc_for ∀ k, k < 16 → rd r k = (S (min (64 * b) (m + 1)) k).val
  · intro k _; rw [rd_zeros, show min (64 * 0) (m + 1) = 0 by omega, S0]; rfl
  · rw [show min (64 * b) (m + 1) = 64 * b by omega] at inv
    have IB := inv
    have le : 64 * b ≤ if m + 1 < 64 * b + 64 then m + 1 else 64 * b + 64 := by split <;> omega
    vc_step 3
    vc_for ∀ k, k < 16 → rd t0 k ≤ (j - 64 * b) * 17592186044416 ∧ rd t1 k ≤ (j - 64 * b) * 35184372088832 ∧ rd t2 k ≤ (j - 64 * b) * 16000000 ∧
      (nat (rd t0 k + rd t1 k * 2 ^ 22 + rd t2 k * 2 ^ 44) : FP) + sc Fields.P * S (64 * b) k = sc Fields.P * S j k
    · intro k _; simp only [rd_zeros]; exact ⟨by omega, by omega, by omega, by rw [show 0 + 0 * 2 ^ 22 + 0 * 2 ^ 44 = 0 from rfl, nat_zero]; grind⟩
    · have IJ := inv
      have j1 : j ≤ m ∧ j < 64 * b + 64 := by split at hi_j <;> omega
      have iw := hi (y - j) (by omega) (by omega)
      have iw' : rd iv (y - j) < 16291530649 := by rw [iw]; exact val_lt _
      vc_step 2
      have v0 : w0 ≤ 4194303 := by omega
      have v1 : w1 ≤ 3884 := by omega
      vc_step 1
      subst ho
      vc_for ∀ c, c < 16 → (c < k → rd t0 c ≤ (j + 1 - 64 * b) * 17592186044416 ∧ rd t1 c ≤ (j + 1 - 64 * b) * 35184372088832 ∧
          rd t2 c ≤ (j + 1 - 64 * b) * 16000000 ∧
          (nat (rd t0 c + rd t1 c * 2 ^ 22 + rd t2 c * 2 ^ 44) : FP) + sc Fields.P * S (64 * b) c = sc Fields.P * S (j + 1) c) ∧
        (k ≤ c → rd t0 c = rd t0₀ c ∧ rd t1 c = rd t1₀ c ∧ rd t2 c = rd t2₀ c)
      · exact fun c _ => ⟨fun _ => by omega, fun _ => ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨f0, f1, f2⟩ := (inv k (by omega)).2 (Nat.le_refl _)
        obtain ⟨g0, g1, g2, g3⟩ := IJ k (by omega)
        rw [← f0, ← f1, ← f2] at g3
        rw [← f0] at g0
        rw [← f1] at g1
        rw [← f2] at g2
        obtain ⟨e0, e1⟩ := ha (16 * j + k) (by omega)
        have c0 := b0 (16 * j + k)
        have c1 := b1 (16 * j + k)
        have p0 : rd a0 (16 * j + k) * w0 ≤ 4194303 * 4194303 := Nat.mul_le_mul (by omega) v0
        have p1 : rd a0 (16 * j + k) * w1 ≤ 4194303 * 3884 := Nat.mul_le_mul (by omega) v1
        have p2 : rd a1 (16 * j + k) * w0 ≤ 3884 * 4194303 := Nat.mul_le_mul (by omega) v0
        have p3 : rd a1 (16 * j + k) * w1 ≤ 3884 * 3884 := Nat.mul_le_mul (by omega) v1
        have l := c_limbs (V (16 * j + k)).val (rd iv (y - j))
        rw [← e0, ← e1, ← hw0, ← hw1] at l
        vc_step 2
        subst hx0 hx1
        vc
        intro c hc
        by_cases e : c = k
        · subst e
          rw [rd_wr_same (by omega), rd_wr_same (by omega), rd_wr_same (by omega)]
          refine ⟨fun _ => ⟨by omega, by omega, by omega, ?_⟩, fun _ => by omega⟩
          rw [show rd t0 c + rd a0 (16 * j + c) * w0 + (rd t1 c + rd a0 (16 * j + c) * w1 + rd a1 (16 * j + c) * w0) * 2 ^ 22 +
            (rd t2 c + rd a1 (16 * j + c) * w1) * 2 ^ 44 = rd t0 c + rd t1 c * 2 ^ 22 + rd t2 c * 2 ^ 44 + (V (16 * j + c)).val * rd iv (y - j) by omega,
            nat_add, nat_mul, iw, nat_val, nat_val, S1]
          grind
        · rw [rd_wr_ne e, rd_wr_ne e, rd_wr_ne e]
          exact ⟨fun _ => (inv c hc).1 (by omega), fun _ => (inv c hc).2 (by omega)⟩
      · vc
        exact fun c hc => (inv c hc).1 hc
    · have e : (if m + 1 < 64 * b + 64 then m + 1 else 64 * b + 64) = min (64 * (b + 1)) (m + 1) := by split <;> omega
      rw [e] at inv
      generalize hn : min (64 * (b + 1)) (m + 1) = n at inv
      have IJ := inv
      have nb : n - 64 * b ≤ 64 := by omega
      vc_for ∀ c, c < 16 → (c < k → rd r c = (S n c).val) ∧ (k ≤ c → rd r c = (S (64 * b) c).val)
      · exact fun c hc => ⟨fun _ => by omega, fun _ => IB c hc⟩
      · obtain ⟨g0, g1, g2, g3⟩ := IJ k (by omega)
        have f0 := (inv k (by omega)).2 (Nat.le_refl _)
        have f1 : rd r k < Fields.P := by rw [f0]; exact val_lt _
        vc_call j_redc.spec O _ _ _ (by omega) (by omega) (Nat.le_trans g2 (Nat.le_trans (Nat.mul_le_mul_right _ nb) (by decide +kernel)))
        vc_call j_add.spec O (p := Fields.P) _ _ Md.P f1 h_j_redc.1
        vc
        intro c hc
        by_cases e : c = k
        · subst e
          rw [rd_wr_same (by omega)]
          refine ⟨fun _ => ?_, fun _ => by omega⟩
          rw [← val_nat (p := Fields.P) h_j_add.1, h_j_add.2, f0, nat_val]
          have n0 := sc_ne Md.P
          have := h_j_redc.2
          congr 1; grind
        · rw [rd_wr_ne e]
          exact ⟨fun _ => (inv c hc).1 (by omega), fun _ => (inv c hc).2 (by omega)⟩
      · vc
        exact fun c hc => (inv c hc).1 hc
  · vc
    rw [show min (64 * ((m + 64) / 2 ^ 6)) (m + 1) = m + 1 by omega] at inv
    exact ⟨by omega, inv⟩
end Threshold.JPf
