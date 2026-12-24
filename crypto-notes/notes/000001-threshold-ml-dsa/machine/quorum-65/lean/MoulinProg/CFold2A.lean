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

variable (O : Oracle)
theorem grow2_run (t a b : Vec) (v w : Nat) (st : t.size = 24) (sa : a.size = 24) (sb : b.size = 24) (bt : ∀ k, k < 24 → rd t k ≤ 2 ^ 63)
    (ba : Bnd a 131072) (bb : Bnd b 131072) (hv : v < 16291530649) (hw : w < 16291530649) :
    j_grow2.Does O [v, w] [t, a, b] fun _ out => (out 0).size = 24 ∧ ∀ k, k < 24 → rd (out 0) k = rd t k + rd a k * v + rd b k * w := by
  have p : ∀ k, k < 24 → rd a k < 131072 ∧ rd b k < 131072 ∧ rd a k * v ≤ 131072 * 16291530649 ∧ rd b k * w ≤ 131072 * 16291530649 ∧ rd t k ≤ 2 ^ 63 :=
    fun k hk => ⟨ba k, bb k, Nat.mul_le_mul (Nat.le_of_lt (ba k)) (by omega), Nat.mul_le_mul (Nat.le_of_lt (bb k)) (by omega), bt k hk⟩
  vc_start
  have a := p 0 (by decide); vc_step 1; clear a; have a := p 1 (by decide); vc_step 1; clear a; have a := p 2 (by decide); vc_step 1; clear a; have a := p 3 (by decide); vc_step 1; clear a
  have a := p 4 (by decide); vc_step 1; clear a; have a := p 5 (by decide); vc_step 1; clear a; have a := p 6 (by decide); vc_step 1; clear a; have a := p 7 (by decide); vc_step 1; clear a
  have a := p 8 (by decide); vc_step 1; clear a; have a := p 9 (by decide); vc_step 1; clear a; have a := p 10 (by decide); vc_step 1; clear a; have a := p 11 (by decide); vc_step 1; clear a
  have a := p 12 (by decide); vc_step 1; clear a; have a := p 13 (by decide); vc_step 1; clear a; have a := p 14 (by decide); vc_step 1; clear a; have a := p 15 (by decide); vc_step 1; clear a
  have a := p 16 (by decide); vc_step 1; clear a; have a := p 17 (by decide); vc_step 1; clear a; have a := p 18 (by decide); vc_step 1; clear a; have a := p 19 (by decide); vc_step 1; clear a
  have a := p 20 (by decide); vc_step 1; clear a; have a := p 21 (by decide); vc_step 1; clear a; have a := p 22 (by decide); vc_step 1; clear a; have a := p 23 (by decide); vc_step 1; clear a
  vc
  refine ⟨by simp only [size_wr]; exact st, fun k hk => ?_⟩
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨
    k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rd_wr, size_wr, st, Nat.reduceEqDiff, Nat.reduceLT, true_and, false_and, and_self, if_true, if_false]
theorem far_spec {r a0 a1 iv iw : Vec} {m M y : Nat} {V u : Nat → FP} (sr : r.size = 24) (s0 : a0.size = 122880) (s1 : a1.size = 122880) (si : iv.size = 10240 ∧ iw.size = 10240)
    (b0 : Bnd a0 131072) (b1 : Bnd a1 131072) (ha : ∀ z, z < 24 * (m + 1) → rd a0 z = (V z).val % 2 ^ 17 ∧ rd a1 z = (V z).val / 2 ^ 17)
    (hi : ∀ d, 1 ≤ d → d ≤ 2 * M → rd iv d = (sc Fields.P * u d).val ∧ rd iw d = (sc Fields.P * u d * nat (2 ^ 17)).val) (hm : m ≤ 5119) (hM : M ≤ 5119) (hy : m + 1 ≤ y ∧ y ≤ 2 * M) :
    j_far.Does O [m, y] [r, a0, a1, iv, iw] fun _ out => IsV (out 0) 24 fun k => lsum (List.range (m + 1)) fun j => u (y - j) * V (24 * j + k) := by
  generalize hS : (fun n k => lsum (List.range n) fun j => u (y - j) * V (24 * j + k)) = S
  have S0 : ∀ k, S 0 k = 0 := fun k => by subst hS; rfl
  have S1 : ∀ n k, S (n + 1) k = S n k + u (y - n) * V (24 * n + k) := fun n k => by subst hS; exact lsum_range_succ _ _
  have S2 : (fun k => lsum (List.range (m + 1)) fun j => u (y - j) * V (24 * j + k)) = S (m + 1) := by subst hS; rfl
  rw [S2]
  clear hS S2
  obtain ⟨si, sw⟩ := si
  vc_start
  vc_step 1
  vc_for ∀ k, k < 24 → rd r k = (S (min (2048 * b) (m + 1)) k).val
  · intro k _; rw [rd_zeros, show min (2048 * 0) (m + 1) = 0 by omega, S0]; rfl
  · rw [show min (2048 * b) (m + 1) = 2048 * b by omega] at inv
    have IB := inv
    have le : 2048 * b ≤ if m + 1 < 2048 * b + 2048 then m + 1 else 2048 * b + 2048 := by split <;> omega
    vc_step 1
    vc_for ∀ k, k < 24 → rd t k ≤ (j - 2048 * b) * 2 ^ 52 ∧ (nat (rd t k) : FP) + sc Fields.P * S (2048 * b) k = sc Fields.P * S j k
    · intro k _; simp only [rd_zeros]; exact ⟨by omega, by rw [nat_zero]; grind⟩
    · have IJ := inv
      have j1 : j ≤ m ∧ j < 2048 * b + 2048 := by split at hi_j <;> omega
      obtain ⟨i0, i1⟩ := hi (y - j) (by omega) (by omega)
      have v0 : rd iv (y - j) < 16291530649 := i0 ▸ c_val_lt _
      have v1 : rd iw (y - j) < 16291530649 := i1 ▸ c_val_lt _
      generalize hw0 : rd iv (y - j) = w0 at i0 v0
      generalize hw1 : rd iw (y - j) = w1 at i1 v1
      vc_call grow2_run O t (slice a0 (24 * j) 24) (slice a1 (24 * j) 24) w0 w1 (by omega) (size_slice (by omega)) (size_slice (by omega))
        (fun k hk => by have := (IJ k hk).1; omega) b0.slice b1.slice v0 v1
      vc
      intro k hk
      obtain ⟨g0, g3⟩ := IJ k hk
      obtain ⟨d0, d1⟩ := ha (24 * j + k) (by omega)
      have p0 : rd a0 (24 * j + k) * w0 ≤ 131072 * 16291530649 := Nat.mul_le_mul (Nat.le_of_lt (b0 _)) (by omega)
      have p1 : rd a1 (24 * j + k) * w1 ≤ 131072 * 16291530649 := Nat.mul_le_mul (Nat.le_of_lt (b1 _)) (by omega)
      have l := limbs17 (V (24 * j + k)).val
      rw [← d0, ← d1, nat_val] at l
      rw [h_j_grow2.2 k hk, rd_slice_lt hk, rd_slice_lt hk]
      refine ⟨by omega, ?_⟩
      rw [nat_add, nat_add, nat_mul, nat_mul, i0, i1, nat_val, nat_val, S1, l]
      grind
    · have e : (if m + 1 < 2048 * b + 2048 then m + 1 else 2048 * b + 2048) = min (2048 * (b + 1)) (m + 1) := by split <;> omega
      rw [e] at inv
      generalize hn : min (2048 * (b + 1)) (m + 1) = n at inv
      have IJ := inv
      have nb : n - 2048 * b ≤ 2048 := by omega
      vc_for ∀ c, c < 24 → (c < k → rd r c = (S n c).val) ∧ (k ≤ c → rd r c = (S (2048 * b) c).val)
      · exact fun c hc => ⟨fun _ => by omega, fun _ => IB c hc⟩
      · obtain ⟨g0, g3⟩ := IJ k (by omega)
        have f0 := (inv k (by omega)).2 (Nat.le_refl _)
        have f1 : rd r k < Fields.P := by rw [f0]; exact val_lt _
        vc_call j_down.spec O _ (by omega)
        vc_call j_add.spec O (p := Fields.P) _ _ Md.P f1 h_j_down.1
        vc
        intro c hc
        by_cases e : c = k
        · subst e
          rw [rd_wr_same (by omega)]
          refine ⟨fun _ => ?_, fun _ => by omega⟩
          rw [← val_nat (p := Fields.P) h_j_add.1, h_j_add.2, f0, nat_val]
          have n0 := sc_ne Md.P
          have := h_j_down.2
          congr 1; grind
        · rw [rd_wr_ne e]
          exact ⟨fun _ => (inv c hc).1 (by omega), fun _ => (inv c hc).2 (by omega)⟩
      · vc
        exact fun c hc => (inv c hc).1 hc
  · vc
    rw [show min (2048 * ((m + 2048) / 2 ^ 11)) (m + 1) = m + 1 by omega] at inv
    exact ⟨by omega, inv⟩
/-- The same when the rows after number c are zero. -/
theorem far_top {r a0 a1 iv iw : Vec} {c m y : Nat} {V u : Nat → FP} (sr : r.size = 24) (s0 : a0.size = 122880) (s1 : a1.size = 122880) (si : iv.size = 10240 ∧ iw.size = 10240)
    (b0 : Bnd a0 131072) (b1 : Bnd a1 131072) (ha : ∀ z, z < 24 * (m + 1) → rd a0 z = (V z).val % 2 ^ 17 ∧ rd a1 z = (V z).val / 2 ^ 17)
    (hi : ∀ d, 1 ≤ d → d ≤ 2 * m → rd iv d = (sc Fields.P * u d).val ∧ rd iw d = (sc Fields.P * u d * nat (2 ^ 17)).val) (hm : m ≤ 5119) (hy : m + 1 ≤ y ∧ y ≤ 2 * m) (hc : c ≤ m)
    (hz : ∀ j k, c < j → j ≤ m → k < 24 → V (24 * j + k) = 0) :
    j_far.Does O [c, y] [r, a0, a1, iv, iw] fun _ out => IsV (out 0) 24 fun k => lsum (List.range (m + 1)) fun j => u (y - j) * V (24 * j + k) :=
  (far_spec O (m := c) sr s0 s1 si b0 b1 (fun z h => ha z (by omega)) hi (by omega) hm (by omega)).mono fun _ _ h => h.congr fun k hk => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [show c + d + 1 = c + 1 + d by omega, lsum_range_add (c + 1) d, lsum_eq_zero (l := List.range d) fun j hj => by
      rw [hz _ k (by omega) (by have := List.mem_range.1 hj; omega) hk]; grind]
    grind
end Threshold.JPf
