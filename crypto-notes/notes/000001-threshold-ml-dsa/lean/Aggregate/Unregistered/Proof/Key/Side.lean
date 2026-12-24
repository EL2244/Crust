import Aggregate.Unregistered.Proof.Key.SideMaps

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered.Side

theorem root_pow {G : Type} [CommMonoid G] (g : G) (n : ℕ) (ea : ℕ → ℕ) (z : ℕ → ℕ → W) (pa u : ℕ) :
    planeRoot n (fun x => g ^ ea x) z pa u =
      g ^ ∑ j ∈ range (2 ^ n), ∑ k ∈ range 8, ea (8 * j + k) * (laneBit z j k pa u).toNat := by
  unfold planeRoot
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun k _ => ?_
  cases laneBit z j k pa u <;> simp

theorem planes_coef (z : ℕ → ℕ → W) (j k p h u : ℕ) (hp : p < 6) (hh : h < 4) (hu : u < 64) :
    ∑ e ∈ range (lanePlanes p), (laneBit z j k (lanePlane p h e) u).toNat * 2 ^ e =
      if p < 5 then aCoef (z j) k p (64 * h + u) else t1Coef (z j) k (64 * h + u) := by
  have e1 : (64 * h + u) / 64 = h := by omega
  have e2 : (64 * h + u) % 64 = u := by omega
  unfold aCoef t1Coef planes lanePlanes laneBit lanePlane t1At
  rw [e1, e2]
  by_cases h5 : p < 5
  · rw [if_pos h5, if_pos h5]
    refine sum_congr rfl fun e he => ?_
    have he' : e < 23 := mem_range.1 he
    by_cases h4 : p < 4
    · simp only [if_pos h4]
      rw [show (h + 4 * e + 128 * p) / 128 = p by omega, show (h + 4 * e + 128 * p) % 128 = h + 4 * e by omega]
    · simp only [if_neg h4, if_pos (show p = 4 by omega)]
      rw [show (96 + e + 128 * h) / 128 = h by omega, show (96 + e + 128 * h) % 128 = 96 + e by omega]
  · rw [if_neg h5, if_neg h5]
    refine sum_congr rfl fun e he => ?_
    have he' : e < 10 := mem_range.1 he
    simp only [if_neg (show ¬ p < 4 by omega), if_neg (show ¬ p = 4 by omega)]
    by_cases h4 : e < 4
    · simp only [if_pos h4]
      rw [show (92 + e + 128 * h) / 128 = h by omega, show (92 + e + 128 * h) % 128 = 92 + e by omega]
    · simp only [if_neg h4]
      rw [show (115 + e + 128 * h) / 128 = h by omega, show (115 + e + 128 * h) % 128 = 115 + e by omega]

theorem bits_lt (b : ℕ → Bool) : ∀ n, ∑ e ∈ range n, (b e).toNat * 2 ^ e < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bits_lt b n
    have hb : (b n).toNat * 2 ^ n ≤ 2 ^ n := by cases b n <;> simp
    rw [sum_range_succ, pow_succ]
    omega

theorem planes_lt (z : ℕ → W) (n : ℕ) (f : ℕ → ℕ) (u : ℕ) : planes z n f u < 2 ^ n :=
  bits_lt (fun e => (z (wordAt (f e))).getLsbD u) n

theorem coef_lt (z : ℕ → W) (k p u : ℕ) : (if p < 5 then aCoef z k p u else t1Coef z k u) < 2 ^ 23 := by
  by_cases h : p < 5
  · rw [if_pos h, aCoef]; exact planes_lt z 23 _ _
  · rw [if_neg h, t1Coef]; exact (planes_lt z 10 _ _).trans (by norm_num)

theorem la_lt (n : ℕ) (ea : ℕ → ℕ) (z : ℕ → ℕ → W) (p u : ℕ) (hea : ∀ x, ea x < 2 ^ 23) (hn : n ≤ 10) :
    laRow n ea z p u < 2 ^ 59 := by
  have h1 : laRow n ea z p u ≤ ∑ _j ∈ Ico 16 (2 ^ n), ∑ _k ∈ range 6, 2 ^ 46 :=
    sum_le_sum fun j _ => sum_le_sum fun k _ => by
      rw [show (2 : ℕ) ^ 46 = 2 ^ 23 * 2 ^ 23 by norm_num]
      exact Nat.mul_le_mul (hea _).le (coef_lt _ _ _ _).le
  have h2 : 2 ^ n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hn
  simp only [sum_const, card_range, Nat.card_Ico, smul_eq_mul] at h1
  omega

theorem exponent (n : ℕ) (ea : ℕ → ℕ) (z : ℕ → ℕ → W) (hz : ∀ j k, k < 8 → j < 16 ∨ 6 ≤ k → ea (8 * j + k) = 0)
    (p h u : ℕ) (hp : p < 6) (hh : h < 4) (hu : u < 64) :
    ∑ e ∈ range (lanePlanes p), (∑ j ∈ range (2 ^ n), ∑ k ∈ range 8,
      ea (8 * j + k) * (laneBit z j k (lanePlane p h e) u).toNat) * 2 ^ e = laRow n ea z p (64 * h + u) := by
  simp only [sum_mul]
  rw [sum_comm]
  have hj : ∀ j, ∑ e ∈ range (lanePlanes p), ∑ k ∈ range 8,
      ea (8 * j + k) * (laneBit z j k (lanePlane p h e) u).toNat * 2 ^ e =
      ∑ k ∈ range 8, ea (8 * j + k) * if p < 5 then aCoef (z j) k p (64 * h + u) else t1Coef (z j) k (64 * h + u) := by
    intro j
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← planes_coef z j k p h u hp hh hu, mul_sum]
    exact sum_congr rfl fun e _ => by ring
  simp only [hj]
  unfold laRow
  symm
  refine (sum_congr rfl fun j _ => ?_).trans (sum_subset (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun j hj hn => ?_)
  · refine sum_subset (fun k hk => mem_range.2 (by have := mem_range.1 hk; omega)) fun k hk hn => ?_
    rw [hz j k (mem_range.1 hk) (Or.inr (by simpa using hn)), zero_mul]
  · refine sum_eq_zero fun k hk => ?_
    have h16 : j < 16 := by
      by_contra hc
      exact hn (mem_Ico.2 ⟨not_lt.1 hc, mem_range.1 hj⟩)
    rw [hz j k (mem_range.1 hk) (Or.inl h16), zero_mul]

theorem side_rows : SideRows := by
  intro G _ g n ea z hz p hp h hh u hu
  refine ⟨?_, la_lt n ea z p _⟩
  simp only [root_pow, ← pow_mul]
  rw [prod_pow_eq_pow_sum, exponent n ea z hz p h u hp hh hu]

end Aggregate.Circuit.Unregistered.Side

namespace Aggregate.Circuit.Unregistered

theorem side_all : SideStmt := ⟨Side.side_rows, Side.side_point, Side.block_maps⟩

end Aggregate.Circuit.Unregistered
