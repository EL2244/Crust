import RoomLocal.Statement.Lift
import Common.Ladder.Proof.Gaussians
import Common.Tools.StatDistBind
/-! # A quantile from a level of 400 bits is near the exact one -/
noncomputable section
namespace RoomLocal.Proof
open Classical Common Common.Gauss Common.Ladder Finset Real
open scoped ENNReal

/-- The middles of `N` equal intervals meet `(x, y]` nearly in proportion to its length. -/
theorem levels {α : Type} [Fintype α] [Nonempty α] {N : ℕ} (e : α ≃ Fin N) {x y : ℝ} (x0 : 0 ≤ x) (y1 : y ≤ 1) :
    ENNReal.ofReal (y - x) ≤ (unif α).toOuterMeasure {u | x < (2 * (e u : ℕ) + 1) / (2 * N) ∧ (2 * (e u : ℕ) + 1) / (2 * N) ≤ y} + (N : ℝ≥0∞)⁻¹ := by
  have N0 : 0 < N := (e (Classical.arbitrary α)).pos
  have Nr : (0 : ℝ) < N := by exact_mod_cast N0
  set lo := ⌊N * x - 1 / 2⌋; set hi := ⌊N * y - 1 / 2⌋
  have l1 : -1 ≤ lo := Int.le_floor.2 (by push_cast; nlinarith)
  have h1 : hi < N := Int.floor_lt.2 (by push_cast; nlinarith)
  have c : (hi - lo).toNat ≤ #{u | x < (2 * (e u : ℕ) + 1) / (2 * N) ∧ (2 * (e u : ℕ) + 1 : ℝ) / (2 * N) ≤ y} := by
    rw [← Int.card_Ioc]
    refine card_le_card_of_injOn (fun z => e.symm ⟨z.toNat % N, Nat.mod_lt _ N0⟩) (fun z hz => ?_) fun z hz w hw h => ?_
    · obtain ⟨a, b⟩ := mem_Ioc.1 (mem_coe.1 hz)
      have m : ((z.toNat % N : ℕ) : ℝ) = z := by
        rw [Nat.mod_eq_of_lt (by omega), ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      have a' := Int.floor_lt.1 a; have b' := Int.le_floor.1 b
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Equiv.apply_symm_apply, m]
      exact ⟨(lt_div_iff₀ (by positivity)).2 (by linarith), (div_le_iff₀ (by positivity)).2 (by linarith)⟩
    · obtain ⟨a, b⟩ := mem_Ioc.1 (mem_coe.1 hz); obtain ⟨a', b'⟩ := mem_Ioc.1 (mem_coe.1 hw)
      have := congrArg Fin.val (e.symm.injective h)
      simp only [Nat.mod_eq_of_lt (show z.toNat < N by omega), Nat.mod_eq_of_lt (show w.toNat < N by omega)] at this
      omega
  rw [unif, PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_of_subtype
    {u | x < (2 * (e u : ℕ) + 1) / (2 * N) ∧ (2 * (e u : ℕ) + 1 : ℝ) / (2 * N) ≤ y} fun u => by simp, Fintype.card_congr e, Fintype.card_fin,
    ← one_div, ← ENNReal.add_div, ← Nat.cast_succ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_div_of_pos Nr]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ Nr).2 ?_)
  have c' := (Nat.cast_le (α := ℝ)).2 c
  have d : ((hi - lo : ℤ) : ℝ) ≤ (hi - lo).toNat := by exact_mod_cast Int.self_le_toNat _
  have := Int.lt_floor_add_one (N * y - 1 / 2); have := Int.floor_le (N * x - 1 / 2)
  push_cast at d ⊢; convert_to _ ≤ (_ : ℝ) + 1; linarith
variable {a : ℝ} (c : ℝ)
theorem below_rises (ha : 0 < a) : Monotone (below 9 (gauss a c)) := monotone_int_of_le_succ fun x => by
  simpa using (logConcave_gauss ha.ne' c).below_mono (classMass_gauss_ne_zero ha.ne' c 9) (x + 1)
theorem below_mem (ha : 0 < a) (x : ℤ) : 0 ≤ below 9 (gauss a c) x ∧ below 9 (gauss a c) x ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]; exact ENNReal.div_le_of_le_mul (by rw [one_mul, ← up_add_down]; exact le_add_self))⟩
theorem rest_apply (ha : 0 < a) (y : ℤ) : rest a c y = .ofReal (below 9 (gauss a c) (y - 4) - below 9 (gauss a c) (y - 4 - 1)) :=
  quotient_apply (η := 4) (classMass_gauss_ne_zero ha.ne' c 9) (fun _ => below_rises c ha (by omega)) y
theorem rest_le (ha : 0 < a) (y : ℤ) : rest a c y ≤ quantile a c y + (((256 ^ 50 : ℕ) : ℝ≥0∞))⁻¹ := by
  rw [rest_apply c ha, quantile, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine (levels (α := Rime.B 50) finFunctionFinEquiv (below_mem c ha _).1 (below_mem c ha _).2).trans
    (add_le_add_left ((unif _).toOuterMeasure.mono fun u hu => ?_) _)
  obtain ⟨h1, h2⟩ := hu
  have e : (2 * ((256 ^ 50 : ℕ) : ℝ)) = 2 ^ 401 := by rw [Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_succ']
  rw [e, finFunctionFinEquiv_apply_val] at h1 h2
  refine IsLeast.csInf_eq ⟨h2, fun x hx => ?_⟩
  by_contra n
  exact absurd (le_trans hx (below_rises c ha (by omega))) (not_le.2 h1)
/-- The masses of a class that lie 2,405 or more from the centre. -/
theorem far_le (ha : 0 < a) (h : a ≤ 100) (x : ℤ) (z : ℕ → ℤ) (hz : ∀ k : ℕ, 2405 + 9 * k ≤ |(z k : ℝ) - c|) :
    ∑' k, gauss a c (z k) ≤ .ofReal (2 * exp (-288)) * classMass 9 (gauss a c) x := by
  set j := round ((c - x) / 9)
  have near : |((x + (9 : ℕ) * j : ℤ) : ℝ) - c| ≤ 9 / 2 := by
    have := abs_le.1 (abs_sub_round ((c - x) / 9)); rw [abs_le]; push_cast; constructor <;> linarith
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum (f := fun k : ℤ => gauss a c (x + (9 : ℕ) * k)) j) _)
  rw [mul_comm 2, ← tsum_geometric_two, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_two.mul_left _), ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun k => (gauss_ratio ha.ne' c _ (x + (9 : ℕ) * j)).trans_le (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have half : exp (-1) ≤ 1 / 2 := by rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; linarith [exp_one_gt_d9]
  have k0 : (0 : ℝ) ≤ k := by positivity
  have s1 := pow_le_pow_left₀ (abs_nonneg _) near 2
  have s2 := pow_le_pow_left₀ (by positivity) (hz k) 2
  rw [sq_abs] at s1 s2
  refine le_trans (exp_le_exp.2 ?_) ((by rw [← exp_nat_mul, ← exp_add] : exp (-288 + k * -1) = exp (-288) * exp (-1) ^ k).trans_le (by gcongr))
  rw [div_le_iff₀ (by positivity)]
  have a2 : a ^ 2 ≤ 100 ^ 2 := by gcongr
  generalize (((x + (9 : ℕ) * j : ℤ) : ℝ) - c) ^ 2 = s, ((z k : ℝ) - c) ^ 2 = s' at s1 s2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left a2 (show 0 ≤ 288 + (k : ℝ) by positivity), mul_nonneg k0 k0]
theorem window (ha : 0 < a) (lo : ℤ) (n : ℕ) : excess (rest a c) (quantile a c) ≤ n * (((256 ^ 50 : ℕ) : ℝ≥0∞))⁻¹ +
    .ofReal (1 - (below 9 (gauss a c) (lo + n) - below 9 (gauss a c) lo)) := by
  set F := below 9 (gauss a c)
  obtain ⟨I, card, mass⟩ : ∃ I : Finset ℤ, #I = n ∧ ∑ y ∈ I, rest a c y = .ofReal (F (lo + n) - F lo) := by
    refine ⟨(range n).image fun i : ℕ => lo + 5 + i, ?_, ?_⟩
    · rw [card_image_of_injective _ fun i j e => by simpa using e, card_range]
    rw [sum_image fun i _ j _ e => by simpa using e]
    simp only [rest_apply c ha]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => sub_nonneg.2 (below_rises c ha (by omega))]
    have := sum_range_sub (fun i : ℕ => F (lo + i)) n
    rw [Nat.cast_zero, add_zero] at this
    rw [← this]; congr 1
    exact sum_congr rfl fun i _ => by congr 2 <;> push_cast <;> ring
  have part (f : ℤ → ℝ≥0∞) : ∑' y, f y = ∑ y ∈ I, f y + ∑' y, if y ∈ I then 0 else f y := by
    rw [← sum_congr rfl fun y (hy : y ∈ I) => if_pos (t := f y) (e := 0) hy, ← tsum_eq_sum (L := .unconditional _) fun y hy => if_neg hy,
      ← ENNReal.tsum_add]
    exact tsum_congr fun y => by split_ifs <;> simp
  have out : (∑' y, if y ∈ I then 0 else rest a c y) = .ofReal (1 - (F (lo + n) - F lo)) := by
    have := (rest a c).tsum_coe
    rw [part, mass] at this
    rw [(ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm ..).trans this)), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _
      (sub_nonneg.2 (below_rises c ha (by omega)))]
  rw [excess, part, ← out, ← card, ← nsmul_eq_mul]
  exact add_le_add (sum_le_card_nsmul _ _ _ fun y _ => tsub_le_iff_left.2 (rest_le c ha y))
    (ENNReal.tsum_le_tsum fun y => by split_ifs; exacts [le_rfl, tsub_le_self])
theorem rest_near (ha : 0 < a) (h : a ≤ 100) : excess (rest a c) (quantile a c) ≤ 4806 / 2 ^ 400 := by
  set p := gauss a c; set z := ⌊c⌋; set F := below 9 p
  have z1 := Int.floor_le c; have z2 := Int.lt_floor_add_one c
  have c0 := classMass_gauss_ne_zero ha.ne' c 9
  have small : 2 * exp (-288) ≤ 2 / 2 ^ 400 := by
    have : 2 ≤ exp 0.72 := by have := quadratic_le_exp_of_nonneg (x := 0.36) (by norm_num); rw [show (0.72 : ℝ) = 0.36 + 0.36 by norm_num, exp_add]; nlinarith
    rw [show (-288 : ℝ) = -((400 : ℕ) * 0.72) by norm_num, exp_neg, exp_nat_mul, div_eq_mul_inv]; gcongr
  have lo : F (z - 2405) ≤ 2 * exp (-288) := ENNReal.toReal_le_of_le_ofReal (by positivity) (ENNReal.div_le_of_le_mul
    (far_le c ha h _ _ fun k => le_abs.2 (.inr (by push_cast; linarith))))
  have hi : 1 - 2 * exp (-288) ≤ F (z + 2397) := by
    have u : up 9 p (z + 2397 + (9 : ℕ)) ≤ _ := far_le c ha h (z + 2397) _ fun k => le_abs.2 (.inl (by push_cast; linarith))
    have e := up_add_down 9 p (z + 2397)
    have t := classMass_ne_top 9 p (z + 2397)
    have : 1 ≤ ENNReal.ofReal (2 * exp (-288)) + down 9 p (z + 2397) / classMass 9 p (z + 2397) := by
      rw [← ENNReal.div_self (c0 (z + 2397)) t]
      conv_lhs => rw [← e, ENNReal.add_div, e]
      exact add_le_add_left (ENNReal.div_le_of_le_mul u) _
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, div_ne_top' c0 _⟩) this
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (div_ne_top' c0 _), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at this
    exact sub_le_iff_le_add'.2 this
  have N : (((256 ^ 50 : ℕ) : ℝ≥0∞))⁻¹ = 1 / 2 ^ 400 := by
    rw [Nat.cast_pow, show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul, one_div]
  refine (window c ha (z - 2405) 4802).trans ?_
  rw [show z - 2405 + (4802 : ℕ) = z + 2397 by push_cast; ring, N]
  refine (add_le_add_right (ENNReal.ofReal_le_ofReal (show 1 - (F _ - F _) ≤ 4 / 2 ^ 400 by
    rw [show (4 : ℝ) / 2 ^ 400 = 2 / 2 ^ 400 + 2 / 2 ^ 400 by rw [← add_div]; norm_num]; generalize (2 : ℝ) / 2 ^ 400 = e at *; linarith)) _).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat, mul_one_div, ← ENNReal.add_div]
  congr 1; norm_num
end RoomLocal.Proof
