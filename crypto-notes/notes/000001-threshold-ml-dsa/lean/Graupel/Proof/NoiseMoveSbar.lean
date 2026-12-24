import Graupel.Proof.NoiseMoveBase
import Graupel.Proof.NoiseRuleSpec
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows
open Common (Pair)

theorem nearest_near (u : ℤ) : -349707832321 ≤ 2 * (u - 349707832321 * nearestP4 u) ∧
    2 * (u - 349707832321 * nearestP4 u) ≤ 349707832321 := by
  rw [nearestP4, show ((P4 : ℕ) : ℤ) = 349707832321 by decide +kernel]
  omega
theorem rest_le (y : Zeta5) (a : Fin 4) :
    |(y - zeta5Mul (fourthPower tp) fun a => nearestP4 (zeta5Mul (fourthPower tpBar) y a)) a| ≤ 681118 := by
  have key (m : Zeta5) (n : ∀ b, -349707832321 ≤ 2 * (zeta5Mul (fourthPower tpBar) y b - 349707832321 * m b) ∧
      2 * (zeta5Mul (fourthPower tpBar) y b - 349707832321 * m b) ≤ 349707832321) : |y a - zeta5Mul (fourthPower tp) m a| ≤ 681118 := by
    rw [show fourthPower tpBar = ![-806786, -529061, -806786, -529061] by decide +kernel] at n
    rw [show fourthPower tp = ![-529061, -806786, -529061, -806786] by decide +kernel, abs_le]
    obtain ⟨⟨l0, u0⟩, ⟨l1, u1⟩, ⟨l2, u2⟩, l3, u3⟩ := (⟨n 0, n 1, n 2, n 3⟩ : _ ∧ _ ∧ _ ∧ _)
    simp only [times5_eq, Matrix.cons_val] at l0 u0 l1 u1 l2 u2 l3 u3
    revert a
    simp only [Fin.forall_fin_succ, times5_eq, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Fin.reduceSucc, IsEmpty.forall_iff, and_true]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  exact key _ fun b => nearest_near _
theorem factor_le (i : Fin 5) (j : Fin 11) (t : ℕ) (a : Fin 4) : |keyRowFactorAt i j t a| ≤ 681118 := by
  have both (c : Prop) [Decidable c] (y : Zeta5) :
      |(if c then 0 else y - zeta5Mul (fourthPower tp) fun a => nearestP4 (zeta5Mul (fourthPower tpBar) y a)) a| ≤ 681118 := by
    split_ifs
    · simp
    · exact rest_le y a
  exact both _ _
theorem sbar_entry {s : Pair} (short : (∀ i, |s.1 i| ≤ 32) ∧ ∀ i, |s.2 i| ≤ 32) (i : Fin 5) (a : Fin 4) (k : Fin 15360) :
    |keyRowSum i s a k| ≤ 11 * (681118 * 32) := by
  have both (n : Fin (5 * 256 + 6 * 256)) : |Fin.append s.1 s.2 n| ≤ 32 := by
    refine Fin.addCases (fun n => ?_) (fun n => ?_) n
    · rw [Fin.append_left]; exact short.1 n
    · rw [Fin.append_right]; exact short.2 n
  have conj (j : Fin 11) (m : Fin 256) : |polyConj (keyPolynomial s j) m| ≤ 32 := by
    rw [polyConj]
    split_ifs
    · exact both _
    · rw [abs_neg]; exact both _
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (681118 * 32) fun j _ => ?_).trans (by simp))
  rw [abs_mul]
  exact mul_le_mul (factor_le ..) (conj ..) (abs_nonneg _) (by norm_num)
theorem size_le {v : Parts} {B : ℝ} (pos : 0 ≤ B) (b : ∀ a k, |(v a k : ℝ)| ≤ B) : size v ≤ √61440 * B := by
  rw [← Real.sqrt_sq pos, ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ((sum_le_card_nsmul _ _ (15360 * B ^ 2) fun a _ => ?_).trans (le_of_eq (by simp; ring)))
  refine (sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (le_of_eq (by simp))
  exact sq_le_sq' (abs_le.1 (b a k)).1 (abs_le.1 (b a k)).2
theorem sbar_norm (spread : Spread) {s : Pair} (short : (∀ i, |s.1 i| ≤ 32) ∧ ∀ i, |s.2 i| ≤ 32) (i : Fin 5) (σ : Emb) :
    ‖σ (RingSk.element (keyRowSum i s))‖ ≤ 11 * 61440 * 1362236 * 32 := by
  have z := size_le (v := keyRowSum i s) (B := 11 * (681118 * 32)) (by norm_num) fun a k => by exact_mod_cast sbar_entry short i a k
  have r : √30720 * √61440 ≤ 61440 := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_iff.2 (by norm_num)
  calc _ ≤ √30720 * (√61440 * (11 * (681118 * 32))) := (spread.2 σ _).trans (by gcongr)
    _ ≤ _ := by rw [← mul_assoc]; linarith
theorem error_norm (spread : Spread) {E : Parts} {B : ℝ} (e : size E ≤ B) (σ : Emb) : ‖σ (RingSk.element E)‖ ≤ one * B :=
  (spread.2 σ E).trans (mul_le_mul spread.1 e (Real.sqrt_nonneg _) (by norm_num [one]))
theorem sbar_sound (spread : Spread) (known : Known) (i : Fin 5) : Sound (.sbar i) := fun G h ws vs o B _ r => by
  obtain rfl : o = _ := r
  obtain ⟨E, e, c⟩ := B.sbar i
  refine ⟨RingSk.element (keyRowSum i h.s) + Rows.tp ^ 4 * RingSk.element E, good ⟨rfl, rfl⟩ (by norm_num) (primes_zero 8 ▸ c) (known _ _ _ _ _ fun σ => ?_),
    RingSk.element E, by ring⟩
  rw [Pi.zero_apply, sub_zero, map_add, map_mul, map_pow]
  refine (norm_add_le ..).trans (add_le_add (sbar_norm spread B.short i σ) ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (error_norm spread e σ) (norm_nonneg _)
end Graupel.Proof.Noise.Moves
