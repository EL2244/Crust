import Pingo.Folding.Statement.Field
import Pingo.Folding.Proof.Many

/-! # The mass of `fe`, and the numbers of the design -/
noncomputable section
namespace Pingo.Folding
open Finset Function Classical Common
open scoped ENNReal

theorem prime_eq : prime + 19 = 2 ^ 255 := by decide +kernel
theorem two_ne : (2 : Fp) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 prime).1 (by exact_mod_cast e))) (by decide +kernel)

/-- The numbers below `2^256` that `fe` reads as `a`. -/
def fibre (a : Fp) : Finset ℕ := (range (256 ^ 32)).filter fun N => ((N % 2 ^ 255 : ℕ) : Fp) = a

theorem feLaw_apply (a : Fp) : feLaw a = #(fibre a) / 2 ^ 256 := by
  have num : ∑ b, ind (fe b = a) = #(fibre a) := by
    rw [← (finFunctionFinEquiv (m := 256) (n := 32)).symm.sum_comp, fibre, card_filter, Nat.cast_sum, sum_range]
    refine sum_congr rfl fun N _ => ?_
    rw [fe, ← finFunctionFinEquiv_apply, Equiv.apply_symm_apply, ind, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    congr
  have den : (Fintype.card (Fin 32 → Fin 256) : ℝ≥0∞) = 2 ^ 256 := by
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ]
    norm_num
  rw [← mean_ind_eq, feLaw, mean_map, mean_unif, num, den]

theorem mem_fibre {a : Fp} {N : ℕ} : N ∈ fibre a ↔ N < 2 ^ 256 ∧ N % 2 ^ 255 % prime = a.val := by
  rw [fibre, mem_filter, mem_range, show 256 ^ 32 = 2 ^ 256 by norm_num, ← ZMod.val_natCast (n := prime),
    (ZMod.val_injective prime).eq_iff]

theorem mod_cases {N M : ℕ} (h : N < 2 * M) : N = N % M ∨ N = N % M + M := by
  by_cases l : N < M
  · exact .inl (Nat.mod_eq_of_lt l).symm
  · rw [Nat.mod_eq_sub_mod (not_lt.1 l), Nat.mod_eq_of_lt (by omega)]; omega

theorem card_fibre_le (a : Fp) : #(fibre a) ≤ 4 := by
  refine (card_le_card (t := {a.val, a.val + prime, a.val + 2 ^ 255, a.val + prime + 2 ^ 255}) fun N hN => ?_).trans card_le_four
  obtain ⟨x, y⟩ := mem_fibre.1 hN
  have b := mod_cases (N := N) (M := 2 ^ 255) (by omega)
  have c := mod_cases (N := N % 2 ^ 255) (M := prime) ((Nat.mod_lt _ (by positivity)).trans (by decide +kernel))
  simp only [mem_insert, mem_singleton]
  generalize 2 ^ 255 = M at *
  omega

theorem le_card_fibre (a : Fp) : 2 ≤ #(fibre a) := by
  have := a.val_lt
  refine le_trans (card_pair (a := a.val) (b := a.val + 2 ^ 255) (by omega)).ge (card_le_card fun N hN => mem_fibre.2 ?_)
  simp only [mem_insert, mem_singleton, prime] at this hN ⊢
  omega

theorem card_fibre_zero : #(fibre 0) = 4 := by
  refine (card_fibre_le 0).antisymm (le_trans (by decide +kernel)
    (card_le_card (s := {0, prime, 2 ^ 255, prime + 2 ^ 255}) fun N hN => mem_fibre.2 ?_))
  simp only [mem_insert, mem_singleton, prime, ZMod.val_zero] at hN ⊢
  omega

theorem four_div : ((4 : ℕ) : ℝ≥0∞) / 2 ^ 256 = 1 / 2 ^ 254 := by
  rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num
theorem feLaw_le (a : Fp) : feLaw a ≤ 1 / 2 ^ 254 := by
  rw [feLaw_apply, ← four_div]; gcongr; exact card_fibre_le a
theorem le_feLaw (a : Fp) : 1 / 2 ^ 255 ≤ feLaw a := by
  have : ((2 : ℕ) : ℝ≥0∞) / 2 ^ 256 = 1 / 2 ^ 255 := by
    rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num
  rw [feLaw_apply, ← this]; gcongr; exact le_card_fibre a

theorem excess_fe : excess feLaw (unif Fp) ≤ 19 / 2 ^ 255 := by
  have low : (prime : ℝ≥0∞) * (1 / 2 ^ 255) ≤ ∑' a, min (feLaw a) (unif Fp a) := by
    rw [tsum_fintype]
    refine le_trans (by simp [ZMod.card]) (card_nsmul_le_sum _ _ (1 / 2 ^ 255) fun a _ => le_min (le_feLaw a) ?_)
    rw [unif_apply, ZMod.card, one_div, ENNReal.inv_le_inv]
    exact_mod_cast (Nat.le_add_right _ 19).trans_eq prime_eq
  have one : 19 / 2 ^ 255 + (prime : ℝ≥0∞) * (1 / 2 ^ 255) = 1 := by
    rw [mul_one_div, ← ENNReal.add_div, add_comm]
    have : (prime : ℝ≥0∞) + 19 = 2 ^ 255 := by exact_mod_cast prime_eq
    rw [this, ENNReal.div_self (by simp) (by simp)]
  refine (ENNReal.add_le_add_iff_right (a := prime * (1 / 2 ^ 255)) (by finiteness)).1 ?_
  rw [one]
  exact (add_le_add le_rfl low).trans_eq (excess_add_min ..)

theorem excess_pair {β γ : Type} (p p' : PMF β) (r r' : PMF γ) :
    excess (do pure (← p, ← r) : PMF (β × γ)) (do pure (← p', ← r')) ≤ excess p p' + excess r r' :=
  excess_bind_le_add p p' fun _ _ => excess_bind_left ..

theorem unif_pair {β γ : Type} [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] :
    unif (β × γ) = (do pure (← unif β, ← unif γ)) := unif_prod

theorem unif_each {β : Type} [Fintype β] [Nonempty β] : ∀ n : ℕ, unif (Fin n → β) = each n fun _ => unif β
  | 0 => ext_mean fun g => by
    rw [show g = fun _ => g Fin.elim0 from funext fun v => congrArg g (Subsingleton.elim _ _), mean_const, mean_const]
  | n + 1 => ext_mean fun g => by simp only [mean_unif_cons, each_succ, mean_bind', mean_pure', unif_each n]

theorem excess_masks (n : ℕ) (a : (Fin n → Fp × Fp) × Fp) : excess (masks n a) (unif _) ≤ (2 * n + 1) * (19 / 2 ^ 255) := by
  have e : masks n a = PMF.map (a + ·) (do pure (← each n fun _ => (do pure (← feLaw, ← feLaw) : PMF (Fp × Fp)), ← feLaw)) :=
    ext_mean fun g => by simp [masks]
  rw [e, ← unif_map_add a]
  refine (excess_map ..).trans ?_
  rw [unif_pair, unif_each, add_mul, one_mul]
  refine (excess_pair ..).trans (add_le_add ((excess_each ..).trans ?_) excess_fe)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm 2, mul_assoc, two_mul, unif_pair]
  gcongr
  exact (excess_pair ..).trans (add_le_add excess_fe excess_fe)

theorem mass : Mass := by
  refine ⟨feLaw_le, by rw [feLaw_apply, card_fibre_zero, four_div], ?_, fun n a => ?_⟩
  · simpa [ENNReal.toReal_div] using statDist_le_toReal (by finiteness) excess_fe
  · refine (statDist_le_toReal (by finiteness) (excess_masks n a)).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp [ENNReal.toReal_div]

theorem soundAtDesign : SoundAtDesign := by
  intro In View Other α Reply k O P Q hP
  have e : (Q : ℝ≥0∞) * (2 * (1 / 2 ^ 254)) = Q / 2 ^ 253 := by
    rw [div_eq_mul_inv (Q : ℝ≥0∞), mul_one_div, ← one_div]
    congr 1
    rw [ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num
  have d : ∀ x, unif Dig x ≤ (2 ^ 512)⁻¹ := fun x => by rw [unif_apply, card_Dig]
  exact ⟨fun sys see => (fiatShamir (S := design In View Other Reply k) two_ne _ _ O _ _ feLaw_le d sys see P Q hP).1.trans_eq e,
    fun sys see => (fiatShamirRead (S := design In View Other Reply k) two_ne _ _ O _ feLaw_le sys see P Q hP).trans_eq e,
    clashes (S := design In View Other Reply k) _ _ O _ d P Q hP⟩

theorem nine_le (Q : ℕ) : (9 : ℝ) * (Q / (prime : ℝ) ^ 2) ≤ Q / 2 ^ 506 := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by have := prime_prime.pos; positivity) (by positivity)]
  have : (9 * 2 ^ 506 : ℝ) ≤ (prime : ℝ) ^ 2 := by exact_mod_cast (by decide +kernel : 9 * 2 ^ 506 ≤ prime ^ 2)
  nlinarith [Nat.cast_nonneg (α := ℝ) Q]

theorem one_proof (Q : ℕ) : ENNReal.ofReal (19 * (19 / 2 ^ 255)) + (9 : ℕ) * (2 * (1 / 2 ^ 254) + Q / (Fintype.card Fp : ℝ≥0∞) ^ 2) ≤
    ENNReal.ofReal (1 / 2 ^ 245 + Q / 2 ^ 506) := by
  have p0 : (prime : ℝ≥0∞) ≠ 0 := by exact_mod_cast prime_prime.ne_zero
  rw [ZMod.card, ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one]
  push_cast
  have r : (19 : ℝ) * (19 / 2 ^ 255) + 9 * (2 * (1 / 2 ^ 254)) ≤ 1 / 2 ^ 245 := by norm_num
  linarith [nine_le Q]

theorem hidesAtDesign : HidesAtDesign := by
  refine ⟨fun {In View Other Reply k} O X Y p hp a h₀ L T Q hQ => ?_, fun {In View Other α Reply k} O A q r Q hq hr hQ h70 => ?_⟩
  · have h := hidesHashed (S := design In View Other Reply k) (unif Dig) feLaw O _ (feLaw_le 0) (feLaw_le 1) X Y p hp
      (masks 9 a) h₀ L T Q hQ
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h.trans (le_trans (add_le_add ?_ le_rfl) (one_proof Q)))
    exact ENNReal.ofReal_le_ofReal ((mass.2.2.2 9 a).trans_eq (by norm_num))
  · have h := hidesMany (S := design In View Other Reply k) (unif Dig) feLaw O _ (feLaw_le 0) (feLaw_le 1) _ A q r hq hr
    have h' := h.trans (mul_le_mul_right (one_proof (q + 9 * r)) r)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
    refine h'.trans ?_
    rw [mul_add, mul_one_div]
    refine add_le_add le_rfl ?_
    calc (r : ℝ) * (((q + 9 * r : ℕ) : ℝ) / 2 ^ 506) ≤ (2 : ℝ) ^ 70 * ((Q : ℝ) / 2 ^ 506) := by gcongr; exact_mod_cast h70
      _ ≤ (Q : ℝ) / 2 ^ 430 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_right_comm, mul_comm]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by decide +kernel : 2 ^ 70 * 2 ^ 430 ≤ 2 ^ 506)) (Nat.cast_nonneg Q)

end Pingo.Folding
