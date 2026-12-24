import Refine.Gauss.Proof.Base
import Refine.Gauss.Proof.Size
/-! # Ladder and its sums -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

theorem levels_spec (n d : U128) (hd : d.val < 2 ^ 64) (h : n.val ≤ 496 * 4 ^ 12 * d.val) :
    width.count_levels n d ⦃ j => j.val = ladderJ n.val d.val ⦄ := by
  unfold width.count_levels
  step as ⟨top, ht⟩
  unfold width.count_levels_loop
  refine loop.spec_decr_nat (fun x => 12 - x.1.val) (fun x => x.1.val ≤ 12 ∧ x.2.val = 496 * 4 ^ x.1.val * d.val ∧
    ∀ i < x.1.val, 496 * 4 ^ i * d.val < n.val) _ _ _ ?_ ⟨by simp, by simp [ht], by simp⟩
  rintro ⟨j, t⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold width.count_levels_loop.body
  split
  · rename_i hc
    have hc : t.val < n.val := hc
    have hj : j.val < 12 := by
      by_contra k
      obtain e : j.val = 12 := by omega
      rw [e] at h2; omega
    have p : 4 ^ j.val ≤ 4 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    have q : t.val ≤ 496 * 4 ^ 11 * 2 ^ 64 := h2 ▸ Nat.mul_le_mul (Nat.mul_le_mul_left _ p) hd.le
    step as ⟨t1, e1⟩
    step as ⟨j1, e2⟩
    refine ⟨by omega, by rw [e1, e2, h2, pow_succ]; ring, fun i hi => ?_, by omega⟩
    by_cases k : i < j.val
    · exact h3 i k
    · obtain rfl : i = j.val := by omega
      omega
  · rename_i hc
    have hc : ¬ t.val < n.val := hc
    rw [spec_ok]
    exact (ladderJ_eq (by omega) (by omega) h3).symm

theorem theta_val : ∀ k < 11, (width.THETA.val[k]!).val = theta (4 + k) := by
  unfold width.THETA; decide
theorem theta_le (m : ℕ) : theta m ≤ 26000000 := by unfold theta; split <;> decide
theorem level_bits_spec (n d s : U128) (l : ℕ) (hl : l < 12) (hd : d.val < 2 ^ 64) (hs : s.val = 4 ^ l + 2) :
    width.level_bits n d s ⦃ r => r.val = levelBits n.val d.val l ⦄ := by
  have p : 4 ^ l ≤ 4 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
  have run : width.level_bits_loop n d s 0#usize ⦃ k => k.val < 11 ∧ levelBits n.val d.val l = 4 + k.val ⦄ := by
    unfold width.level_bits_loop
    refine loop.spec_decr_nat (fun k => 10 - k.val) (fun k => k.val ≤ 10 ∧
      ∀ i < k.val, n.val < theta (4 + i) * (4 ^ l + 2) * d.val) _ _ _ ?_ ⟨by simp, by simp⟩
    rintro k ⟨h1, h2⟩
    unfold width.level_bits_loop.body
    step with at_spec as ⟨a, ha⟩
    have ea : a.val = theta (4 + k.val) := ha ▸ theta_val _ (by omega)
    have a1 : a.val * s.val ≤ 26000000 * (4 ^ 11 + 2) := Nat.mul_le_mul (ea ▸ theta_le _) (by omega)
    step as ⟨b, hb⟩
    have b1 : b.val * d.val ≤ 26000000 * (4 ^ 11 + 2) * 2 ^ 64 := Nat.mul_le_mul (by omega) hd.le
    step as ⟨c, hc⟩
    rw [hb, ea, hs] at hc
    split
    · rename_i lt
      have lt : n.val < c.val := lt
      have hk : k.val < 10 := by
        by_contra e
        obtain e : k.val = 10 := by omega
        rw [e, show theta (4 + 10) = 0 from rfl] at hc; omega
      step as ⟨k1, e1⟩
      refine ⟨by omega, fun i hi => ?_, by omega⟩
      by_cases e : i < k.val
      · exact h2 i e
      · obtain rfl : i = k.val := by omega
        exact hc ▸ lt
    · rename_i lt
      have lt : ¬ n.val < c.val := lt
      rw [spec_ok]
      exact ⟨by omega, levelBits_eq (by omega) (hc ▸ not_lt.1 lt) h2⟩
  unfold width.level_bits
  refine spec_bind run fun k ⟨hk, e⟩ => ?_
  step as ⟨i, hi⟩
  have : i.val = k.val := by rw [hi, UScalar.cast_val_eq]; simp; omega
  step as ⟨r, hr⟩
  rw [e]; omega

theorem ladder_core (n d : U128) (j : Usize) (few : j.val ≤ 12) (f : ℕ → ℕ) (small : f 0 ≤ 14)
    (hf : ∀ (s : U128) l, l < 12 → s.val = 4 ^ l + 2 → width.level_bits n d s ⦃ r => r.val = f l ⦄) :
    width.make_ladder n d j ⦃ m => ∀ l < 12, (m.val[l]!).val = if l < j.val then f l + (if l = 0 then f l % 2 else 0) else 0 ⦄ := by
  have run : width.make_ladder_loop ⟨0#usize, j⟩ n d (Array.repeat 12#usize 0#u8) 1#u128
      ⦃ m => ∀ l < 12, (m.val[l]!).val = if l < j.val then f l else 0 ⦄ := by
    unfold width.make_ladder_loop
    refine range_loop _ j.val (fun i (r : Array U8 12#usize × U128) => r.2.val = 4 ^ i ∧
      ∀ l < 12, (r.1.val[l]!).val = if l < i then f l else 0) _ _ (_, 1#u128) rfl (by simp)
      ⟨rfl, fun l hl => by rw [repeat_at _ _ _ hl]; rfl⟩ ?_ ?_
    · rintro i it it' ⟨m, p⟩ hi e ⟨h1, h2⟩
      dsimp only at h1 h2
      have q : 4 ^ i.val ≤ 4 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [width.make_ladder_loop.body, e, bind_tc_ok]
      step as ⟨s, hs⟩
      refine spec_bind (hf s i.val (by omega) (by omega)) fun b hb => ?_
      step with put_spec as ⟨a, ha⟩
      step as ⟨p1, e1⟩
      refine ⟨_, rfl, by dsimp only; rw [e1, h1, pow_succ], fun l hl => ?_⟩
      dsimp only
      rw [ha]
      by_cases k : l = i.val
      · rw [if_pos k, if_pos (by omega), hb, k]
      · rw [if_neg k, h2 l hl]; exact if_congr (by omega) rfl rfl
    · rintro it ⟨m, p⟩ e h
      simp only [width.make_ladder_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h.2⟩
  unfold width.make_ladder
  refine spec_bind run fun m1 h => ?_
  have h0 := h 0 (by decide)
  step with at_spec as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with at_spec as ⟨c, hc⟩
  have ea : a.val = if 0 < j.val then f 0 else 0 := ha ▸ h0
  have ec : c.val = a.val := by rw [ha, hc]
  have : c.val + b.val ≤ 15 := by split_ifs at ea <;> omega
  step as ⟨x, hx⟩
  refine spec_mono (put_spec _ _ _ (by simp)) fun r hr l hl => ?_
  rw [hr]
  by_cases k : l = 0
  · subst k
    rw [if_pos (show 0 = (0#usize).val from rfl), hx, ec, hb, ea]
    split_ifs <;> simp_all
  · rw [if_neg (show ¬ l = (0#usize).val from k), h l hl, if_neg k]; rfl

theorem ladder_spec (n d : U128) (j : Usize) (hd : d.val < 2 ^ 64) (hj : j.val = ladderJ n.val d.val) (few : j.val ≤ 12) :
    width.make_ladder n d j ⦃ m => ∀ l < 12, (m.val[l]!).val = (ladder n.val d.val).getD l 0 ⦄ :=
  spec_mono (ladder_core n d j few _ (WAll.levelBits_le n.val d.val 0) fun s l hl hs => level_bits_spec n d s l hl hd hs)
    fun m h l hl => by rw [h l hl, ladder_getD, hj]

theorem sums_spec (m : Array U8 12#usize) (f : ℕ → ℕ) (hf : ∀ l < 12, (m.val[l]!).val = f l) (small : ∀ l, f l ≤ 14) :
    width.sums m ⦃ r => r.1.val = ∑ l ∈ range 12, f l ∧ r.2.val = ∑ l ∈ range 12, f l * 2 ^ l ⦄ := by
  unfold width.sums width.sums_loop
  refine range_loop _ 12 (fun i (r : Usize × U32) => r.1.val = ∑ l ∈ range i, f l ∧ r.2.val = ∑ l ∈ range i, f l * 2 ^ l ∧
    r.1.val ≤ 14 * i ∧ r.2.val ≤ 14 * 2 ^ i) _ _ (0#usize, 0#u32) (by unfold width.LEVELS; rfl) (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨b, t⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have q : 2 ^ i.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    have s := small i.val
    have u : f i.val * 2 ^ i.val ≤ 14 * 2 ^ i.val := Nat.mul_le_mul_right _ s
    simp only [width.sums_loop.body, e, bind_tc_ok, Std.lift]
    step with at_spec as ⟨a, ha⟩
    have ea : (core.convert.num.FromUsizeU8.from a).val = f i.val := by
      rw [core.convert.num.FromUsizeU8.from_val_eq, ha, hf _ hi]
    step as ⟨b1, e1⟩
    step with at_spec as ⟨c, hc⟩
    have ec : (core.convert.num.FromU32U8.from c).val = f i.val := by
      rw [core.convert.num.FromU32U8.from_val_eq, hc, hf _ hi]
    step as ⟨x, hx⟩
    have ex : x.val = f i.val * 2 ^ i.val := by
      rw [hx, ec, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega
    step as ⟨t1, e2⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [sum_range_succ, sum_range_succ, pow_succ]; omega
  · rintro it ⟨b, t⟩ e h
    simp only [width.sums_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h.1, h.2.1⟩
end Refine.Gauss
