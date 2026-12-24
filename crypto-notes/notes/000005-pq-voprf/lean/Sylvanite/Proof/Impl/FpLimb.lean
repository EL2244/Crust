import Mathlib.Tactic
import Sylvanite.Proof.Impl.FpVal
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

theorem carry_zero {v c n t : ℕ} (e : v + c * 2 ^ n = t) (h : t < 2 ^ n) : v = t := by
  rcases c with _ | c
  · omega
  · nlinarith [Nat.zero_le (c * 2 ^ n)]

@[step] theorem mul_add_spec (v : Array U32 L) (m a : U64) (hv : Norm v) (hm : m.val ≤ 2 ^ 32)
    (ha : a.val ≤ 2 ^ 32) (h : lv v * m.val + a.val < 2 ^ (29 * L.val)) :
    fp.mul_add v m a ⦃ r => Norm r ∧ lv r = lv v * m.val + a.val ⦄ := by
  unfold fp.mul_add fp.mul_add_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × U64 × Usize) => L.val - s.2.2.val)
    (fun s => s.2.2.val ≤ L.val ∧ s.2.1.val ≤ 2 ^ 33 ∧ (∀ j < s.2.2.val, g32 s.1 j < 2 ^ 29) ∧
      val29 (g32 s.1) s.2.2.val + s.2.1.val * 2 ^ (29 * s.2.2.val) = val29 (g32 v) s.2.2.val * m.val + a.val)
  · rintro ⟨r, c, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.mul_add_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with idx29 as ⟨x, hx, bx⟩
      step with up64 as ⟨y, hy⟩
      step with mul_spec' y m (2 ^ 29) (2 ^ 32) as ⟨u, hu, bu⟩
      step with add64 as ⟨t, ht⟩
      step with m29_spec as ⟨w, hw⟩
      step with down32 as ⟨w', hw'⟩
      step with upd32 as ⟨r', hr⟩
      step with shr_spec 29 as ⟨c', hc⟩
      step as ⟨i', hi'⟩
      rw [hi']
      refine ⟨by omega, by omega, lt_write hr h3 (by omega), ?_, by omega⟩
      have e : w'.val + c'.val * 2 ^ 29 = g32 v i.val * m.val + c.val := by rw [← hx, ← hy]; omega
      rw [val29_write hr, val29_succ, pow29_succ]
      zify at e h4 ⊢
      linear_combination h4 + 2 ^ (29 * i.val) * e
    · obtain e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [e] at h3 h4
      exact ⟨h3, carry_zero h4 h⟩
  · simp; omega

@[step] theorem add_limbs_spec (a b : Array U32 L) (ha : Norm a) (hb : Norm b)
    (h : lv a + lv b < 2 ^ (29 * L.val)) :
    fp.add_limbs a b ⦃ r => Norm r ∧ lv r = lv a + lv b ⦄ := by
  unfold fp.add_limbs fp.add_limbs_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × U32 × Usize) => L.val - s.2.2.val)
    (fun s => s.2.2.val ≤ L.val ∧ s.2.1.val ≤ 1 ∧ (∀ j < s.2.2.val, g32 s.1 j < 2 ^ 29) ∧
      val29 (g32 s.1) s.2.2.val + s.2.1.val * 2 ^ (29 * s.2.2.val)
        = val29 (g32 a) s.2.2.val + val29 (g32 b) s.2.2.val)
  · rintro ⟨r, c, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.add_limbs_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with idx29 as ⟨x, hx, bx⟩
      step with idx29 as ⟨y, hy, by'⟩
      step as ⟨u, hu⟩
      step as ⟨t, ht⟩
      step with and32_spec 29 as ⟨w, hw⟩
      step with upd32 as ⟨r', hr⟩
      step with shr32_spec 29 as ⟨c', hc⟩
      step as ⟨i', hi'⟩
      rw [hi']
      refine ⟨by omega, by omega, lt_write hr h3 (by omega), ?_, by omega⟩
      have e : w.val + c'.val * 2 ^ 29 = g32 a i.val + g32 b i.val + c.val := by omega
      rw [val29_write hr, val29_succ, val29_succ, pow29_succ]
      zify at e h4 ⊢
      linear_combination h4 + 2 ^ (29 * i.val) * e
    · obtain e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [e] at h3 h4
      exact ⟨h3, carry_zero h4 h⟩
  · simp

@[step] theorem sub_borrow_spec (a b : Array U32 L) (ha : Norm a) (hb : Norm b) :
    fp.sub_borrow a b ⦃ r c => Norm r ∧ c.val = (if lv a < lv b then 1 else 0) ∧
      lv r + lv b = lv a + c.val * 2 ^ (29 * L.val) ⦄ := by
  unfold fp.sub_borrow fp.sub_borrow_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × U32 × Usize) => L.val - s.2.2.val)
    (fun s => s.2.2.val ≤ L.val ∧ s.2.1.val ≤ 1 ∧ (∀ j < s.2.2.val, g32 s.1 j < 2 ^ 29) ∧
      val29 (g32 s.1) s.2.2.val + val29 (g32 b) s.2.2.val
        = val29 (g32 a) s.2.2.val + s.2.1.val * 2 ^ (29 * s.2.2.val))
  · rintro ⟨r, c, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.sub_borrow_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with idx29 as ⟨x, hx, bx⟩
      step as ⟨x', hx'⟩
      step with idx29 as ⟨y, hy, by'⟩
      step as ⟨u, hu⟩
      step as ⟨t, ht⟩
      step with and32_spec 29 as ⟨w, hw⟩
      step with upd32 as ⟨r', hr⟩
      step with shr32_spec 29 as ⟨k, hk⟩
      step as ⟨c', hc⟩
      step as ⟨i', hi'⟩
      rw [hi']
      refine ⟨by omega, by omega, lt_write hr h3 (by omega), ?_, by omega⟩
      have e : w.val + g32 b i.val + c.val = g32 a i.val + c'.val * 2 ^ 29 := by omega
      rw [val29_write hr, val29_succ, val29_succ, pow29_succ]
      zify at e h4 ⊢
      linear_combination h4 + 2 ^ (29 * i.val) * e
    · obtain e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [e] at h3 h4
      have := val29_lt h3
      refine ⟨h3, ?_, h4⟩
      unfold lv
      obtain h0 | h0 : c.val = 0 ∨ c.val = 1 := by omega
      all_goals rw [h0] at h4 ⊢; split_ifs <;> omega
  · simp

@[step] theorem shr8_spec (v : Array U32 L) (hv : Norm v) :
    fp.shr8 v ⦃ r => Norm r ∧ lv r = lv v / 256 ⦄ := by
  unfold fp.shr8 fp.shr8_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × U32 × Usize) => s.2.2.val)
    (fun s => s.2.2.val ≤ L.val ∧ s.2.1.val < 256 ∧ Norm s.1 ∧ (∀ j < s.2.2.val, g32 s.1 j = 0) ∧
      256 * lv s.1 + s.2.1.val * 2 ^ (29 * s.2.2.val) + val29 (g32 v) s.2.2.val = lv v)
  · rintro ⟨r, c, i⟩ ⟨h1, h2, h3, h0, h4⟩
    dsimp only at h1 h2 h3 h0 h4 ⊢
    unfold fp.shr8_loop.body
    split
    · have hi : 0 < i.val := by scalar_tac
      step as ⟨i', hi'⟩
      step with idx29 as ⟨x, hx, bx⟩
      step with shr32_spec 8 as ⟨y, hy⟩
      step as ⟨u, hu⟩
      have hu' : u.val = c.val * 2 ^ 21 := by
        rw [hu, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; simp [U32.size, U32.numBits]; omega
      step as ⟨w, hw⟩
      step with upd32 as ⟨r', hr⟩
      step with and32_spec 8 as ⟨c', hc⟩
      have ei : i.val = i'.val + 1 := by omega
      refine ⟨by omega, by omega, fun j hj => ?_, fun j hj => ?_, ?_, by omega⟩
      · rw [hr]; split_ifs; exacts [by omega, h3 j hj]
      · rw [hr, if_neg (by omega)]; exact h0 j (by omega)
      · have e : 256 * w.val + c'.val = c.val * 2 ^ 29 + g32 v i'.val := by omega
        have e2 : lv r' = lv r + w.val * 2 ^ (29 * i'.val) := by
          have : w.val * 2 ^ (29 * i'.val)
              = val29 (fun j => if j = i'.val then w.val else 0) L.val := by
            simp [val29, ite_mul, show i'.val < L.val by omega]
          rw [this, lv, lv, ← val29_add]
          refine val29_congr fun j _ => ?_
          rw [hr]; split_ifs with c
          · rw [h0 j (by omega), zero_add]
          · rfl
        rw [ei, val29_succ, pow29_succ] at h4
        rw [e2]
        zify at e h4 ⊢
        linear_combination h4 + 2 ^ (29 * i'.val) * e
    · obtain e : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [e] at h4
      simp at h4
      exact ⟨h3, by omega⟩
  · exact ⟨le_rfl, by simp, norm_zero, fun j _ => g32_repeat j, by simp [lv_zero]; rfl⟩

@[step] theorem fp_pick_spec (bit : U32) (a b : Array U32 L) (h : bit.val ≤ 1) :
    fp.pick bit a b ⦃ r => r = if bit.val = 1 then a else b ⦄ := by
  unfold fp.pick sylvanite_ct.barrier32
  simp only [bind_tc_ok]
  step as ⟨m, hm⟩
  have em : m.val = if bit.val = 1 then 2 ^ 32 - 1 else 0 := by
    rw [hm]; simp [U32.size, U32.numBits]; split_ifs <;> omega
  unfold fp.pick_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val ≤ L.val ∧ ∀ j < s.2.val, g32 s.1 j = g32 (if bit.val = 1 then a else b) j)
  · rintro ⟨r, i⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold fp.pick_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      step with idx32 as ⟨x, hx⟩
      step as ⟨x', hx', hx''⟩
      step with idx32 as ⟨y, hy⟩
      step as ⟨n, hn⟩
      step as ⟨y', hy', hy''⟩
      step as ⟨w, hw, hw'⟩
      step with upd32 as ⟨r', hr⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rw [hr]
      by_cases c : j = i.val
      · rw [if_pos c, c]
        split_ifs at em ⊢
        · have : m.bv = BitVec.allOnes 32 := BitVec.eq_of_toNat_eq em
          have : w.bv = x.bv := hw'.trans (by rw [hx'', hy'', hn]; show _ &&& m.bv ||| _ &&& ~~~m.bv = _; rw [this]; simp)
          rw [← hx]; exact congrArg BitVec.toNat this
        · have : m.bv = 0 := BitVec.eq_of_toNat_eq em
          have : w.bv = y.bv := hw'.trans (by rw [hx'', hy'', hn]; show _ &&& m.bv ||| _ &&& ~~~m.bv = _; rw [this]; simp)
          rw [← hy]; exact congrArg BitVec.toNat this
      · rw [if_neg c]; exact h2 j (by omega)
    · obtain e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ext32 (e ▸ h2)
  · simp

@[step] theorem fp_csub_spec (P a : Array U32 L) (hP : Norm P) (ha : Norm a) (h : lv a < 2 * lv P) :
    fp.csub P a ⦃ r => Norm r ∧ lv r < lv P ∧ lv r = lv a % lv P ⦄ := by
  unfold fp.csub
  step as ⟨d, c, hd, hc, e⟩
  step as ⟨r, hr⟩
  · split_ifs at hc <;> omega
  by_cases k : lv a < lv P
  · rw [if_pos k] at hc
    rw [hr, if_pos hc, Nat.mod_eq_of_lt k]; exact ⟨ha, k, rfl⟩
  · rw [if_neg k] at hc
    rw [hc] at e
    rw [hr, if_neg (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨hd, by omega, by omega⟩

theorem carry_spec (t : Array U64 L) (ht : ∀ i < L.val, g64 t i + 2 ^ 35 < 2 ^ 64)
    (h : cv t < 2 ^ (29 * L.val)) : fp.carry t ⦃ r => Norm r ∧ lv r = cv t ⦄ := by
  unfold fp.carry fp.carry_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × U64 × Usize) => L.val - s.2.2.val)
    (fun s => s.2.2.val ≤ L.val ∧ s.2.1.val ≤ 2 ^ 35 ∧ (∀ j < s.2.2.val, g32 s.1 j < 2 ^ 29) ∧
      val29 (g32 s.1) s.2.2.val + s.2.1.val * 2 ^ (29 * s.2.2.val) = val29 (g64 t) s.2.2.val)
  · rintro ⟨r, c, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.carry_loop.body
    split
    · have hi : i.val < L.val := by scalar_tac
      have := ht _ hi
      step with idx64 as ⟨x, hx⟩
      step with add64 as ⟨s, hs⟩
      step with m29_spec as ⟨w, hw⟩
      step with down32 as ⟨w', hw'⟩
      step with upd32 as ⟨r', hr⟩
      step with shr_spec 29 as ⟨c', hc⟩
      step as ⟨i', hi'⟩
      rw [hi']
      refine ⟨by omega, by omega, lt_write hr h3 (by omega), ?_, by omega⟩
      have e : w'.val + c'.val * 2 ^ 29 = g64 t i.val + c.val := by omega
      rw [val29_write hr, val29_succ, pow29_succ]
      zify at e h4 ⊢
      linear_combination h4 + 2 ^ (29 * i.val) * e
    · obtain e : i.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [e] at h3 h4
      exact ⟨h3, carry_zero h4 h⟩
  · simp

end Sylvanite.Impl
