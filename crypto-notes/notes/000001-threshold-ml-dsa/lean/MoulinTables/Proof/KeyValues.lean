import MoulinTables.Statement.KeyValues
import MoulinTables.Proof.Shifts
import MoulinTables.Witness.Wire.Prime
import MoulinCores.Proof.KeyValues
import MoulinCores.Proof.Trits

/-! # The arithmetic of key generation -/
noncomputable section
namespace MoulinTables
open Common Common.Negacyclic Finset Function Classical
open MoulinCores (sideSquares)
open scoped ENNReal
namespace KeyValues
open Wire.Witness Moulin.Gadgets MoulinCores.KeyValues MoulinCores.Trits

theorem val_int' {m : ℤ} (h0 : 0 ≤ m) (h1 : m < prime) : ((m : Fp).val : ℤ) = m := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
theorem unwrapped_int {m : ℤ} (h0 : -4 ≤ m) (h1 : m + 4 < prime) : unwrapped (m : Fp) = m := by
  have : (m : Fp) + 4 = ((m + 4 : ℤ) : Fp) := by push_cast; rfl
  rw [unwrapped, this, val_int' (by omega) h1]; omega
theorem test_eq (Y y R : Fp) : testBit Y y R = if Y.val ≤ y.val then 1 else 0 := by
  have a := val_add_cases Y R
  have b := val_add_cases (Y + R - y) y
  rw [sub_add_cancel] at b
  have h1 := ZMod.val_lt Y; have h2 := ZMod.val_lt y; have h3 := ZMod.val_lt R
  have h4 := ZMod.val_lt (Y + R); have h5 := ZMod.val_lt (Y + R - y)
  unfold testBit
  generalize (Y + R - y).val = E at *
  generalize (Y + R).val = D at *
  generalize Y.val = Y at *
  generalize y.val = y at *
  generalize R.val = R at *
  generalize prime = P at *
  split_ifs <;> omega
theorem cross_le {n : ℕ} {s : Vec n ℤ} (hs : size s ≤ 4) (k) : |cross s s k| ≤ n * 4096 := by
  have h4 (j) : |s j| ≤ 4 := by exact_mod_cast size_le_iff_abs.1 hs j
  rw [cross_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 4096 fun l _ => abs_mul_le (fun _ => h4 _) (fun m => ?_) k).trans (by simp))
  unfold conj
  split_ifs
  · exact h4 _
  · rw [abs_neg]; exact h4 _
theorem cross_pos {n : ℕ} (s : Vec n ℤ) : 0 ≤ cross s s 0 := by
  rw [cross_apply]
  exact sum_nonneg fun l _ => by rw [← dot_eq]; exact sum_nonneg fun k _ => mul_self_nonneg _
theorem gram_le {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) (k) : |gram s k| ≤ 315392 := by
  have a := abs_le.1 (cross_le h1 k); have b := abs_le.1 (cross_le h2 k)
  have e : gram s k = cross s.1 s.1 k + 12 * cross s.2 s.2 k := rfl
  rw [e, abs_le]; push_cast at a b; omega
theorem gram_sides {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4) : sideSquares (gram s) ≤ 256 * 315392 ^ 2 := by
  refine (sum_le_card_nsmul _ _ (315392 ^ 2) fun i _ => ?_).trans ?_
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (gram_le h1 h2 i) 2
  · rw [nsmul_eq_mul]
    have : #{i : Fin 256 | 1 ≤ i.val ∧ i.val ≤ 127} ≤ 256 := (card_filter_le _ _).trans (by simp)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by norm_num)

theorem moved {n : ℕ} {s : Vec n ℤ} (hs : size s ≤ 4) : RatioLe (.ofReal ((1 + 1 / 2 ^ 23) ^ (n * 256)))
    ((boxInt n 0 (2 ^ 26 - 1)).map (s + ·)) (boxInt n (-4) (2 ^ 26 + 7)) := by
  intro v
  have h4 (j) : |s j| ≤ 4 := by exact_mod_cast size_le_iff_abs.1 hs j
  rw [map_apply_of_unique _ (s + ·) (a := v - s) (add_sub_cancel s v) fun x e => by rw [← e, add_sub_cancel_left], boxInt_apply,
    boxInt_apply]
  split_ifs with h h'
  · rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow]
    refine pow_le_pow_left' (le_of_eq ?_) _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  · refine (h' fun i => ?_).elim
    have a := h i; have b := abs_le.1 (h4 i)
    simp only [Pi.sub_apply] at a
    norm_num at a ⊢
    omega
  · exact zero_le
  · exact zero_le
def covered (Y : Fp) : PMF Fp := (unif (Fin shortRange)).map fun R => Y + R.val
theorem covered_ratio (Y : Fp) : RatioLe (.ofReal (prime / shortRange)) (covered Y) (unif Fp) := by
  intro D
  by_cases h : D ∈ (covered Y).support
  · obtain ⟨R, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    have hm : shortRange ≤ prime := by norm_num
    rw [covered, map_apply_of_unique _ _ (a := R) rfl fun x e => ?_, unif_apply, Fintype.card_fin, unif_apply, ZMod.card, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    · exact le_of_eq (congrArg _ (by field_simp))
    · have := congrArg ZMod.val (add_left_cancel e)
      rw [ZMod.val_natCast_of_lt (x.2.trans_le hm), ZMod.val_natCast_of_lt (R.2.trans_le hm)] at this
      exact Fin.ext this
  · rw [(PMF.apply_eq_zero_iff _ _).2 h]; exact zero_le
theorem ratio_le : (1 + 1 / 2 ^ 23 : ℝ) ^ (5 * 256) * ((1 + 1 / 2 ^ 23) ^ (6 * 256) * ((prime / shortRange) * ((prime / shortRange) * 1))) ≤ 1.0018 := by
  have a : (1 + 1 / 2 ^ 23 : ℝ) ^ (5 * 256 + 6 * 256) ≤ 1.00034 := by
    calc (1 + 1 / 2 ^ 23 : ℝ) ^ (5 * 256 + 6 * 256) ≤ Real.exp (1 / 2 ^ 23) ^ (5 * 256 + 6 * 256) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 2 ^ 23)]) _
      _ = Real.exp (2816 / 2 ^ 23) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 1 / (1 - 2816 / 2 ^ 23) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  rw [← mul_assoc, ← pow_add]
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
  norm_num

/-- A primitive cube root of unity. -/
def root : Fp := 71338887913777
theorem root_sum : root ^ 2 + root + 1 = 0 := by decide +kernel
theorem root_cubed : root ^ 3 = 1 := by linear_combination (root - 1) * root_sum
def rootAt (d : Fin 3) : Fp := root ^ (d + 2).val
theorem rootAt_cube (d : Fin 3) : rootAt d ^ 3 = 1 := by rw [rootAt, ← pow_mul, mul_comm, pow_mul, root_cubed, one_pow]
theorem rootAt_injective : Injective rootAt := by decide +kernel
theorem rootAt_trit : ∀ d : Fin 3, rootAt d - rootAt d ^ 2 = (MoulinCores.trit d : Fp) * 142677775827555 := by decide +kernel
theorem divisor_ne' : (142677775827555 : Fp) ≠ 0 := by decide +kernel
theorem rootAt_onto {w : Fp} (h : w ^ 3 = 1) : ∃ d, rootAt d = w := by
  have : (w - 1) * ((w - root) * (w - root ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * root_sum + (w - 1) * root_cubed
  simp only [mul_eq_zero, sub_eq_zero] at this
  rcases this with rfl | rfl | rfl
  exacts [⟨1, by decide +kernel⟩, ⟨2, by decide +kernel⟩, ⟨0, by decide +kernel⟩]
theorem cube_back {a : Fp} (h : a ≠ 0) : cubeRoot (a ^ 3) ^ 3 = a ^ 3 := by
  have e : a ^ (prime - 1) = 1 := ZMod.pow_card_sub_one_eq_one h
  rw [cubeRoot, ← pow_mul, ← pow_mul, show 3 * (112470112651307 * 3) = 3 + (prime - 1) * 2 by norm_num, pow_add, pow_mul, e, one_pow, mul_one]
theorem trit_uniform (y : Fp) (hy : y ≠ 0) (a : Fp) (ha : a ^ 3 = y) :
    (given (unif Fp) (· ^ 3 = y)).map (tritOf y) = (unif (Fin 3)).map fun e => (MoulinCores.trit e : Fp) := by
  have h : cubeRoot y ^ 3 = y := by
    rw [← ha]; exact cube_back fun e => hy (by rw [← ha, e, zero_pow three_ne_zero])
  generalize hc : cubeRoot y = c at h
  have h0 : c ≠ 0 := fun e => hy (by rw [← h, e, zero_pow three_ne_zero])
  rw [given_range (fun d => rootAt d * c) (fun d d' e => rootAt_injective (mul_right_cancel₀ h0 e)) fun x => ⟨fun hx => ?_, ?_⟩, PMF.map_comp]
  · refine congrArg (PMF.map · _) (funext fun d => ?_)
    have e (w : Fp) : w * c * c⁻¹ - (w * c) ^ 2 * c⁻¹ ^ 2 = w - w ^ 2 := by field_simp
    rw [comp_apply, tritOf, hc, e, rootAt_trit, mul_inv_cancel_right₀ divisor_ne']
  · obtain ⟨d, hd⟩ := rootAt_onto (w := x * c⁻¹) (by rw [mul_pow, inv_pow, h, hx, mul_inv_cancel₀ hy])
    exact ⟨d, by rw [hd, inv_mul_cancel_right₀ h0]⟩
  · rintro ⟨d, rfl⟩
    show (rootAt d * c) ^ 3 = y
    rw [mul_pow, rootAt_cube, one_mul, h]
theorem join_bits (φ : ℕ → ℝ≥0∞) : mean (unif (Fin 460)) (fun a => mean (unif (Fin (2 ^ 40))) fun b => φ (2 ^ 40 * a.val + b.val)) =
    mean (unif (Fin shortRange)) fun R => φ R.val := by
  rw [← unif_map_equiv (finProdFinEquiv (m := 460) (n := 2 ^ 40)), mean_map, mean_unif_prod]
  simp only [finProdFinEquiv_apply_val, add_comm]
end KeyValues
open KeyValues

theorem keyMove : KeyMove := by
  intro n r s hn hr hs
  have c : Nat.choose 25 12 = 5200300 := by decide +kernel
  have b : ∑ U, r U ≤ 5200300 * (2 ^ 26 - 1) := by
    refine (sum_le_card_nsmul _ _ (2 ^ 26 - 1) fun U _ => Nat.le_sub_one_of_lt (hr U)).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (c ▸ hn)
  have a := abs_le.1 hs
  have e := unwrapped_int (m := s + (∑ U, r U : ℕ)) (by omega) (by
    have p : (prime : ℤ) = 506115506930881 := by norm_num
    rw [p]; omega)
  push_cast at e ⊢
  rw [e]; ring

theorem maskedTest : MaskedTest := by
  intro s R₁ R₂ h1 h2
  have a := abs_le.1 (gram_le h1 h2 0)
  have b := gram_sides h1 h2
  have z : 0 ≤ gram s 0 := add_nonneg (cross_pos s.1) (mul_nonneg (by norm_num) (cross_pos s.2))
  have v1 := val_int' z (a.2.trans_lt (by norm_num))
  have v2 := val_int' (m := sideSquares (gram s)) (sum_nonneg fun _ _ => sq_nonneg _) (b.trans_lt (by norm_num))
  have c1 : (138100 : Fp).val = 138100 := by decide +kernel
  have c2 : (1912958658 : Fp).val = 1912958658 := by decide +kernel
  rw [test_eq, test_eq, c1, c2, KeyTest]
  split_ifs <;> simp <;> omega

theorem keyRatio : KeyRatio := by
  intro s h1 h2
  have e : maskedKey s = ((boxInt 5 0 (2 ^ 26 - 1)).map (s.1 + ·)).bind fun v => ((boxInt 6 0 (2 ^ 26 - 1)).map (s.2 + ·)).bind fun v' =>
      (covered (gram s 0)).bind fun D₁ => (covered (sideSquares (gram s))).bind fun D₂ => pure ((v, v'), D₁, D₂) := by
    simp only [covered, PMF.bind_map]; rfl
  rw [e]
  refine ((moved h1).bind fun v _ => (moved h2).bind fun v' _ => (covered_ratio _).bind fun D₁ _ => (covered_ratio _).bind fun D₂ _ =>
    RatioLe.refl _).mono ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal ratio_le

theorem trits : Trits :=
  ⟨⟨Wire.Witness.prime_prime, by norm_num, by norm_num⟩, fun y hy ⟨a, ha⟩ => trit_uniform y hy a ha, MoulinCores.trits.2.2⟩

theorem keyMasks : Masks := by
  intro shown i j hij hi hj
  let S (l : Fin 6) := {x : Fin 512 // shown l ↔ x.val < 460}
  have ne (l) : Nonempty (S l) := if h : shown l then ⟨⟨0, by simp [h]⟩⟩ else ⟨⟨500, by simp [h]⟩⟩
  have small {l} (h : shown l) (ψ : ℕ → ℝ≥0∞) : mean (unif (S l)) (fun a => ψ a.1.val) = mean (unif (Fin 460)) fun a => ψ a.val := by
    let e : S l ≃ Fin 460 := ⟨fun a => ⟨a.1.val, a.2.1 h⟩, fun a => ⟨⟨a.val, by omega⟩, iff_of_true h a.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [← unif_map_equiv e, mean_map]; rfl
  rw [Moulin.Gadgets.given_range (fun (n : ∀ l, S l) l => (n l).1) (fun n n' e => funext fun l => Subtype.ext (congrFun e l))
    fun n => ⟨fun h => ⟨fun l => ⟨n l, h l⟩, rfl⟩, fun ⟨m, e⟩ l => e ▸ (m l).2⟩]
  refine ext_mean fun φ => ?_
  simp only [mean_bind', mean_pure', mean_map]
  refine (MoulinCores.Trits.mean_two (S := S) hij fun a b => mean (unif (Fin (2 ^ 40))) fun c => mean (unif (Fin (2 ^ 40))) fun c' =>
    φ (2 ^ 40 * a.1.val + c.val, 2 ^ 40 * b.1.val + c'.val)).trans ?_
  rw [small hi fun a => mean (unif (S j)) fun b => mean (unif (Fin (2 ^ 40))) fun c => mean (unif (Fin (2 ^ 40))) fun c' =>
    φ (2 ^ 40 * a + c.val, 2 ^ 40 * b.1.val + c'.val), ← join_bits fun R => mean (unif (Fin shortRange)) fun R' => φ (R, R'.val)]
  refine mean_congr _ fun a _ => ?_
  rw [mean_comm]
  refine mean_congr _ fun c _ => ?_
  rw [small hj fun b => mean (unif (Fin (2 ^ 40))) fun c' => φ (2 ^ 40 * a.val + c.val, 2 ^ 40 * b + c'.val),
    join_bits fun R' => φ (2 ^ 40 * a.val + c.val, R')]

end MoulinTables
