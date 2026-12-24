import Ogive.Proof.Integers.KitTable
import Common.Tools.Mean
/-! # The law of the number of a kit -/
noncomputable section
namespace Ogive.Ints
open Common Finset Real
open scoped ENNReal
namespace Kit

/-! ## Leading ones -/
theorem mean_succ (n : ℕ) (φ : ℕ → ℝ≥0∞) : mean (unif (Fin (n + 1) → Bool)) (fun b => φ (ones b)) =
    (mean (unif (Fin n → Bool)) (fun b => φ (ones b + 1)) + φ 0) * 2⁻¹ := by
  rw [← mean_unif_congr (Fin.consEquiv fun _ => Bool), mean_unif_prod, mean_unif, Fintype.sum_bool]
  simp [Fin.consEquiv, ones, List.ofFn_succ, div_eq_mul_inv]
theorem mean_ones : ∀ (n : ℕ) (φ : ℕ → ℝ≥0∞), mean (unif (Fin n → Bool)) (fun b => φ (ones b)) =
    ∑ t ∈ range n, φ t * 2⁻¹ ^ (t + 1) + φ n * 2⁻¹ ^ n
  | 0, φ => by simp [ones]
  | n + 1, φ => by
    rw [mean_succ, mean_ones n fun t => φ (t + 1), sum_range_succ']
    simp only [add_mul, sum_mul, mul_assoc, ← pow_succ]; ring
/-- The number of strings of n bits whose count of leading ones, plus j, passes the test p. -/
def tally (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, j => if p j then 1 else 0
  | n + 1, j => tally p n (j + 1) + if p j then 2 ^ n else 0
theorem mean_tally (p : ℕ → Bool) : ∀ n j, mean (unif (Fin n → Bool)) (fun b => ind (p (ones b + j))) = tally p n j * 2⁻¹ ^ n
  | 0, j => by simp [ones, tally, ind]
  | n + 1, j => by
    have e : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
    rw [mean_succ n fun t => ind (p (t + j))]
    simp only [add_assoc, add_comm 1 j]
    rw [mean_tally p n (j + 1), tally, pow_succ, ← mul_assoc, Nat.cast_add, add_mul _ _ (_ ^ n), zero_add]
    congr 2
    cases p j <;> simp [e]

/-! ## The low part -/
/-- The index or its alias, where j is the place of the first zero of the coin. -/
def pick (thr al : List ℕ) (idx j : ℕ) : ℕ := if j < 80 ∧ (thr.getD idx 0).testBit (79 - j) then idx else al.getD idx 0
/-- The table gives each value i on n_i of the pairs of an index and a coin, and n_i lies near its real value. -/
def Table (g a : ℕ) (n thr al : List ℕ) : Prop := ∀ i < 2 ^ g, al.getD i 0 < 2 ^ g ∧
  ∑ idx ∈ range (2 ^ g), tally (fun j => pick thr al idx j == i) 80 0 = n.getD i 0 ∧
  100 * 2 ^ 78 * n.getD i 0 * P ^ (i + 1) ≤ (100 * 2 ^ 78 + 105) * below g a i
instance (g a : ℕ) (n thr al : List ℕ) : Decidable (Table g a n thr al) := by unfold Table; infer_instance
theorem three : Table 3 root3 low3 thr3 alias3 := by decide +kernel
theorem four : Table 4 root4 low4 thr4 alias4 := by decide +kernel

variable {g a : ℕ} {n thr al : List ℕ}
theorem Table.lt (h : Table g a n thr al) (idx : Fin (2 ^ g)) (j : ℕ) : pick thr al idx j < 2 ^ g := by
  unfold pick; split
  exacts [idx.2, (h idx idx.2).1]
theorem half : (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem Table.mass (h : Table g a n thr al) {i : ℕ} (hi : i < 2 ^ g) :
    mean (unif (Fin (2 ^ g))) (fun idx => mean (unif (Fin 80 → Bool)) fun b => ind (pick thr al idx (ones b) = i)) =
      .ofReal (n.getD i 0 / 2 ^ (80 + g)) := by
  have e (idx : ℕ) := mean_tally (fun j => pick thr al idx j == i) 80 0
  simp only [beq_iff_eq, add_zero] at e
  simp only [e]
  rw [mean_unif, ← sum_mul, ← Nat.cast_sum, ← sum_range fun idx => tally (fun j => pick thr al idx j == i) 80 0, (h i hi).2.1,
    Fintype.card_fin, half, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1; push_cast; field_simp; ring

/-! ## The chain -/
theorem chain {G L low : ℕ} (h : low < G) (hL : 0 < L) (k : ℕ) :
    mean (unif (Fin L → Bool)) (fun b => ind ((if ones b = L then G - 1 else low) + G * min (ones b) (L - 1) = k)) =
      ind (low = k % G) * (if k / G < L then 2⁻¹ ^ (k / G + 1) else 0) + ind (k + 1 = G * L) * 2⁻¹ ^ L := by
  rw [mean_ones L fun t => ind ((if t = L then G - 1 else low) + G * min t (L - 1) = k)]
  congr 1
  · have e : ∀ t ∈ range L, ind ((if t = L then G - 1 else low) + G * min t (L - 1) = k) * 2⁻¹ ^ (t + 1) =
        if t = k / G then ind (low = k % G) * 2⁻¹ ^ (k / G + 1) else 0 := fun t ht => by
      have ht := mem_range.1 ht
      have u := Nat.div_mod_unique (a := k) (d := t) (c := low) (Nat.zero_lt_of_lt h)
      rw [if_neg ht.ne, min_eq_left (by omega)]
      split_ifs with c
      · subst c; congr 1; exact ind_congr ⟨fun e => (u.2 ⟨e, h⟩).2.symm, fun e => (u.1 ⟨rfl, e.symm⟩).1⟩
      · rw [ind_neg fun e => c (u.2 ⟨e, h⟩).1.symm, zero_mul]
    rw [sum_congr rfl e, sum_ite_eq']
    simp
  · obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    rw [if_pos rfl, min_eq_right (by omega), Nat.succ_sub_one, Nat.mul_succ]
    congr 1; exact ind_congr (by omega)

theorem kit_le (ρ : Row) (root : Root ρ.g a) (tab : (Alias.of (lowMasses ρ.g)).thr = thr ∧ (Alias.of (lowMasses ρ.g)).alias = al)
    (h : Table ρ.g a n thr al) (hh : ρ.hi + 1 = 2 ^ ρ.g * ρ.links) (k : ℕ) :
    ρ.kitLaw k ≤ .ofReal ((1 + 2 ^ (-77.9 : ℝ)) * ρ.idealKit k) := by
  have hL : 0 < ρ.links := Nat.pos_of_mul_pos_left (ρ.hi.succ_pos.trans_eq hh)
  have hG : 0 < 2 ^ ρ.g := by positivity
  have num (idx coin b) : ρ.number idx coin b =
      (if ones b = ρ.links then 2 ^ ρ.g - 1 else pick thr al idx (ones coin)) + 2 ^ ρ.g * min (ones b) (ρ.links - 1) := by
    rw [Row.number, tab.1, tab.2]; rfl
  have ϱ : ρ.ϱ = ratio ρ.g := by rw [Row.ϱ, Row.u₁, ratio, Real.rpow_def_of_pos two_pos]; congr 1; ring
  have r0 := ratio_pos ρ.g
  have r1 := sub_nonneg.2 (ratio_le_one ρ.g)
  have ε : (0 : ℝ) < 2 ^ (-77.9 : ℝ) := by positivity
  have ex := root.excess (h _ (Nat.mod_lt k hG)).2.2
  rw [← mean_ind_eq, Row.kitLaw, mean_map', mean_unif_prod]
  simp only [mean_unif_prod, num, chain (h.lt _ _) hL, mean_add, mean_mul_const, mean_const]
  rw [h.mass (Nat.mod_lt k hG), Row.idealKit, ϱ, half, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← hh]
  have one : ENNReal.ofReal (n.getD (k % 2 ^ ρ.g) 0 / 2 ^ (80 + ρ.g)) * .ofReal ((1 / 2) ^ (k / 2 ^ ρ.g + 1)) ≤
      .ofReal ((1 + 2 ^ (-77.9 : ℝ)) * ((1 - ratio ρ.g) * ratio ρ.g ^ k)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right ex (by positivity)).trans (le_of_eq ?_))
    conv_rhs => rw [← Nat.mod_add_div k (2 ^ ρ.g), pow_add, pow_mul, ratio_half]
    ring
  have lt : k / 2 ^ ρ.g < ρ.links ↔ k < ρ.hi + 1 := by rw [Nat.div_lt_iff_lt_mul hG, hh, mul_comm]
  rcases lt_trichotomy k ρ.hi with c | c | c
  · rwa [if_pos (lt.2 (by omega)), if_pos c, ind_neg (by omega), zero_mul, add_zero]
  · rw [if_pos (lt.2 (by omega)), if_neg c.not_lt, if_pos c, ind_pos (by omega), one_mul]
    refine (add_le_add_left one _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ratio_half ρ.g, ← pow_mul, ← hh, ← c, pow_succ]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_pos ε (mul_pos (pow_pos r0 k) r0)]
  · rw [if_neg (fun e => by have := lt.1 e; omega), ind_neg (by omega)]; simp
end Kit
open Kit

theorem excess : Excess := by
  have rows : ∀ r ∈ Three.rows ++ Three.wider, (r.ρ.g = 3 ∨ r.ρ.g = 4) ∧ r.ρ.hi + 1 = 2 ^ r.ρ.g * r.ρ.links := by decide +kernel
  intro r hr k
  obtain ⟨e | e, hh⟩ := rows r hr
  · exact kit_le r.ρ (e ▸ root_three) (e ▸ table_three) (e ▸ three) hh k
  · exact kit_le r.ρ (e ▸ root_four) (e ▸ table_four) (e ▸ four) hh k

theorem vectors_kit : (Alias.of (lowMasses 3)).thr = [0, 0xdf3c40570fe7e19bd5cf, 0xdd5cb7ac74add56dc0d5, 0xbf7f8c145b44d3fe091a,
    0xf061c8a488d2b9a3cc00, 0xdc6e65823988f7ad6105, 0xca22e6da32cd2884ac8c, 0xb95c1e3ea8bd6e6fbe46] ∧
    (Alias.of (lowMasses 3)).alias = [0, 0, 1, 2, 0, 0, 1, 3] := table_three
end Ogive.Ints
