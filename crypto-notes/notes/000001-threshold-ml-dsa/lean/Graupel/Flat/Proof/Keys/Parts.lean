import Graupel.Flat.Proof.Keys.Spread
/-! # Flat Graupel: two keys give one vector of high bits for few matrices -/
noncomputable section
namespace Graupel.Flat.Signer
open Classical Finset Function Common
open scoped ENNReal

namespace Mask
/-- One coefficient of the rounded mask. -/
def rounded (a : ℕ) : ℕ := (2 ^ (14 + 1) * (q * a / P) + q) / (2 * q)
theorem rounded_near : ∀ a < 769, q * a / P < q ∧ rounded a < 16384 ∧ 16384 * a ≤ 769 * rounded a + 769 ∧
    769 * rounded a ≤ 16384 * a + 769 := by decide +kernel
theorem mask_val (W : WMatrix) (gk : GateKey) (i) : (round14 (wMask W gk) i).val = rounded (wProduct W gk i).val := by
  obtain ⟨a, b, -⟩ := rounded_near _ (wProduct W gk i).val_lt
  rw [round14, roundTo, wMask, ZMod.val_cast_of_lt a]
  exact ZMod.val_cast_of_lt b
/-- The 101 residues nearest to 0. -/
def Small (t : ZP) : Prop := (t + 50).val ≤ 100
theorem cell_near {r s : ℕ} (a : r < 16384) (b : s < 16384) (h : r / 1024 % 16 = s / 1024 % 16) :
    r < s + 1024 ∧ s < r + 1024 := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega
theorem mod_cases {m x y : ℕ} (a : x < 2 * m) (b : y < 2 * m) (h : x % m = y % m) : x = y ∨ x = y + m ∨ x + m = y := by
  have one {z : ℕ} (l : z < 2 * m) : z % m = z ∨ z % m + m = z := by
    rcases Nat.lt_or_ge z m with c | c
    · exact .inl (Nat.mod_eq_of_lt c)
    · rw [Nat.mod_eq_sub_mod c, Nat.mod_eq_of_lt (by omega)]; omega
  have := one a; have := one b
  omega
theorem small_of {a b : ZP} {c u v : ZMod (2 ^ 14)} (hu : u.val = rounded a.val) (hv : v.val = rounded b.val)
    (h : (((c - u).val / 1024 : ℕ) : ZMod 16) = ((c - v).val / 1024 : ℕ)) : Small (a - b) := by
  have la : a.val < 769 := a.val_lt
  have lb : b.val < 769 := b.val_lt
  obtain ⟨-, a1, a2, a3⟩ := rounded_near _ la
  obtain ⟨-, b1, b2, b3⟩ := rounded_near _ lb
  have l1 : (c - u).val < 16384 := (c - u).val_lt
  have l2 : (c - v).val < 16384 := (c - v).val_lt
  have e1 : ((c - u).val + u.val) % 16384 = ((c - v).val + v.val) % 16384 :=
    (ZMod.val_add (c - u) u).symm.trans ((by rw [sub_add_cancel, sub_add_cancel] : _ = _).trans (ZMod.val_add (c - v) v))
  have n := cell_near l1 l2 ((ZMod.natCast_eq_natCast_iff' ..).1 h)
  have l3 : (a - b + 50).val < 769 := (a - b + 50).val_lt
  have e3 : ((a - b + 50).val + b.val) % 769 = (a.val + 50) % 769 :=
    (ZMod.val_add (a - b + 50) b).symm.trans ((by rw [show a - b + 50 + b = a + 50 by ring] : _ = _).trans (ZMod.val_add a 50))
  rw [hu, hv] at e1
  have m := mod_cases (by omega) (by omega) e1
  have k := mod_cases (by omega) (by omega) e3
  unfold Small
  clear e1 e3
  rcases m with m | m | m <;> rcases k with k | k | k <;> omega
theorem small_card : #{t : ZP | (t + 50).val ≤ 100} ≤ 101 := by decide +kernel
/-- A row of a uniform matrix times a nonzero vector is uniform. -/
theorem mean_row {d : GateKey} (hd : d ≠ 0) (g : ZP → ℝ≥0∞) :
    mean (unif (Fin 42 → ZP)) (fun r => g (∑ n, r n * d n)) = mean (unif ZP) g := by
  have : Fact (Nat.Prime P) := ⟨by norm_num⟩
  obtain ⟨m, hm⟩ := ne_iff.1 hd
  have shift (t : ZP) : mean (unif (Fin 42 → ZP)) (fun r => g (∑ n, r n * d n)) =
      mean (unif (Fin 42 → ZP)) fun r => g (∑ n, r n * d n + t) := by
    rw [← mean_unif_equiv (Equiv.addRight (Pi.single m (t * (d m)⁻¹)))]
    refine congrArg _ (funext fun r => congrArg g ?_)
    simp only [Equiv.coe_addRight, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq',
      mem_univ, if_true]
    rw [mul_assoc, inv_mul_cancel₀ hm, mul_one]
  rw [← mean_const (unif ZP) (mean _ _), mean_congr _ fun t _ => shift t, mean_comm]
  exact (mean_congr _ fun r _ => mean_unif_equiv (Equiv.addLeft _) g).trans (mean_const ..)
theorem row_le {d : GateKey} (hd : d ≠ 0) :
    mean (unif (Fin 42 → ZP)) (fun r => ind (Small (∑ n, r n * d n))) ≤ .ofReal (101 / 769) := by
  rw [mean_row hd fun t => ind (Small t)]
  refine (mean_unif_set {t : ZP | (t + 50).val ≤ 100} 101 ?_).trans (le_of_eq ?_)
  · rw [← coe_filter_univ, Set.encard_coe_eq_coe_finsetCard]
    exact Nat.cast_le.2 small_card
  · rw [ZMod.card, ENNReal.ofReal_div_of_pos (by positivity)]
    norm_num
theorem clash {W : WMatrix} (h : ¬ Parting W) : ∃ d : GateKey, d ≠ 0 ∧ ∀ i, Small (∑ n, W i n * d n) := by
  simp only [Parting, not_forall] at h
  obtain ⟨A, x, n, gk, gk', e, ne⟩ := h
  refine ⟨gk - gk', sub_ne_zero.2 ne, fun i => ?_⟩
  have d : ∑ n, W i n * (gk - gk') n = wProduct W gk i - wProduct W gk' i := by
    simp only [wProduct, Pi.sub_apply, mul_sub, sum_sub_distrib]
  have s (g : GateKey) : offsetPoint A (unmasked W x g) n i + 512 = (offsetPoint A x n i + 512) - round14 (wMask W g) i := by
    simp only [offsetPoint, unmasked, Pi.add_apply, Pi.sub_apply]; ring
  have := congrFun e i
  rw [roundedHigh, roundedHigh, s, s] at this
  exact d ▸ small_of (mask_val W gk i) (mask_val W gk' i) this
theorem figure : (769 ^ 42 * (101 / 769) ^ 1536 : ℝ) ≤ 1 / 2 ^ 4000 := by
  rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have : (769 ^ 42 * 101 ^ 1536 * 2 ^ 4000 : ℕ) ≤ 769 ^ 1536 := by decide +kernel
  have := (Nat.cast_le (α := ℝ)).2 this
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
theorem union {α β : Type} [Fintype β] (p : PMF α) (D : β → Prop) (E : β → α → Prop) {ε : ℝ≥0∞}
    (h : ∀ d, D d → mean p (fun a => ind (E d a)) ≤ ε) : mean p (fun a => ind (∃ d, D d ∧ E d a)) ≤ Fintype.card β * ε := by
  refine (mean_ind_mono p (E' := fun a => ∃ d ∈ univ.filter D, E d a) fun a _ ⟨d, x, y⟩ =>
    ⟨d, mem_filter.2 ⟨mem_univ _, x⟩, y⟩).trans ((mean_ind_exists_le ..).trans ?_)
  refine (sum_le_sum fun d hd => h d (mem_filter.1 hd).2).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.2 (card_le_univ _)) _
theorem rows_le {d : GateKey} (hd : d ≠ 0) : mean (unif WMatrix) (fun W => ind (∀ i, Small (∑ n, W i n * d n))) ≤
    .ofReal ((101 / 769) ^ 1536) := by
  simp only [ind_all]
  rw [mean_table fun _ (r : Fin 42 → ZP) => ind (Small (∑ n, r n * d n))]
  refine (prod_le_prod' fun _ _ => row_le hd).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity)]
theorem card_keys : Fintype.card GateKey = 769 ^ 42 := by simp [ZMod.card, P]
end Mask

theorem parts : Parts := by
  rw [Parts, chance, ← mean_ind]
  refine (mean_ind_mono _ fun W _ h => Mask.clash h).trans ((Mask.union _ _ _ fun d => Mask.rows_le).trans ?_)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal Mask.figure)
  rw [Mask.card_keys, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
end Graupel.Flat.Signer
