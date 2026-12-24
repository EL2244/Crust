import Common.LowBits.Proof.KeysMoment
import Common.LowBits.Proof.KeysRing
import Common.Regularity.Proof.CellsRound
/-! # Nearly all keys have a light low part -/
noncomputable section
namespace Common.LowBits
open Classical Finset Regularity _root_.Common.Regularity.Ring
open scoped BigOperators

theorem prod_le_head {g : Fin 256 → ℝ} {b : ℝ} (g0 : ∀ e, 0 ≤ g e) (gb : ∀ e, g e ≤ b) :
    ∏ e, g e ≤ (∏ e : Fin 237, g (early e)) * b ^ 19 := by
  refine (Fin.prod_univ_add (a := 237) (b := 19) g).trans_le (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => g0 _))
  exact (prod_le_prod₀ (fun _ _ => g0 _) fun _ _ => gb _).trans_eq (Fin.prod_const 19 b)

theorem exp_energy (t : Vec 6 Fq) : Real.exp (energy (low t) / 16777216) =
    ∏ r : Fin 6, ∏ e : Fin 256, lift (low t (finProdFinEquiv (r, e))) := by
  rw [← Fintype.prod_prod_type' fun r e => lift (low t (finProdFinEquiv (r, e))),
    finProdFinEquiv.prod_comp fun k => lift (low t k), energy, Int.cast_sum, sum_div, Real.exp_sum]
  simp only [lift, Int.cast_pow]

theorem low_image (A : Mat) (s : Pair) (r : Fin 6) (e : Fin 237) : low (image A s) (finProdFinEquiv (r, early e)) =
    modpm (head (modq s.1) (A r) e + modq s.2 (finProdFinEquiv (r, early e))).val 8192 := by
  simp only [low_form, image, Pi.add_apply, Mat.app, divNat_pair, modNat_pair, head_apply]

theorem expect_shift {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (b : G) : 𝔼 x, f (x + b) = 𝔼 x, f x :=
  expect_equiv (Equiv.addRight b) (fun _ => by simp only [mem_univ]) fun _ _ => rfl
theorem mean_shift (b : Fq) : 𝔼 x : Fq, lift (modpm (x + b).val 8192) ≤ 1.463 :=
  (expect_shift (fun x : Fq => lift (modpm x.val 8192)) b).trans_le mean_lift

theorem moment {s : Pair} (hs : 237 ≤ #(alive (modq s.1))) :
    𝔼 A : Mat, Real.exp (energy (low (image A s)) / 16777216) ≤ (1.463 ^ 237 * Real.exp 1 ^ 19) ^ 6 := by
  have pos (m : ℤ) : 0 ≤ lift m := (Real.exp_pos _).le
  have step (A : Mat) : Real.exp (energy (low (image A s)) / 16777216) ≤ ∏ r : Fin 6, ((∏ e : Fin 237, lift (modpm
      (head (modq s.1) (A r) e + modq s.2 (finProdFinEquiv (r, early e))).val 8192)) * Real.exp 1 ^ 19) := by
    rw [exp_energy]
    refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => pos _) fun r _ => ?_
    simp only [← low_image]
    exact prod_le_head (fun _ => pos _) fun _ => lift_le_exp (abs_low_le _ _)
  refine (expect_le_expect fun A _ => step A).trans ?_
  refine (expect_prod_pi fun (r : Fin 6) (c : Fin 5 → Fin 256 → Fq) => (∏ e : Fin 237, lift (modpm
    (head (modq s.1) c e + modq s.2 (finProdFinEquiv (r, early e))).val 8192)) * Real.exp 1 ^ 19).trans_le ?_
  refine (prod_le_prod₀ (fun r _ => expect_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => pos _) (by positivity))
    fun r _ => ?_).trans_eq (Fin.prod_const 6 _)
  rw [← expect_mul, expect_head hs fun e x => lift (modpm (x + modq s.2 (finProdFinEquiv (r, early e))).val 8192)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => pos _) fun _ _ => mean_shift _).trans_eq (Fin.prod_const 237 _)

theorem numbers : ((1.463 : ℝ) ^ 237 * Real.exp 1 ^ 19) ^ 6 / Real.exp (13400000000 / 16777216) ≤ 1 / 2 ^ 206 := by
  have h1 : (1.463 : ℝ) ≤ Real.exp 0.3806 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have h2 : (2 : ℝ) ^ 206 ≤ Real.exp (206 * 0.6931471808) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 206 by positivity), Real.log_pow, Real.exp_le_exp]
    push_cast
    linarith [Real.log_two_lt_d9]
  have h3 : ((1.463 : ℝ) ^ 237 * Real.exp 1 ^ 19) ^ 6 ≤ Real.exp (6 * (237 * 0.3806 + 19)) := by
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) h1 237) (by positivity)) 6).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
    norm_num
  rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  refine (mul_le_mul h3 h2 (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  norm_num

theorem heavy_le {s : Pair} (hs : 237 ≤ #(alive (modq s.1))) :
    chance (unif Mat) (fun A => ¬ Light (low (image A s))) ≤ 1 / 2 ^ 206 := by
  rw [chance_unif]
  refine le_trans ?_ ((div_le_div_of_nonneg_right (moment hs) (Real.exp_pos _).le).trans numbers)
  rw [expect_div]
  refine expect_le_expect fun A _ => ?_
  split_ifs with h
  · positivity
  · have : (13400000000 : ℝ) ≤ energy (low (image A s)) := by exact_mod_cast (not_le.1 h).le
    rw [one_le_div (Real.exp_pos _), Real.exp_le_exp]
    exact div_le_div_of_nonneg_right this (by norm_num)

theorem chance_elts {X : Type} [Fintype X] [Nonempty X] {m n : ℕ} (P : (Fin n → X) → Prop) :
    chance (unif (Fin (m * n) → X)) (fun v => ∀ j, P fun e => v (finProdFinEquiv (j, e))) =
      chance (unif (Fin n → X)) P ^ m :=
  chance_all ((finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)) P
theorem vanish_all {J : Finset (Fin 256)} (hJ : #J = 20) : chance (unif (Vec 5 (Fin 9)))
    (fun v => ∀ j, ∀ i ∈ J, ev (rt i) (fun e => digit (v (finProdFinEquiv (j, e)))) = 0) ≤ (1 / 9 ^ 20) ^ 5 :=
  (chance_elts (m := 5) (n := 256) fun p : Fin 256 → Fin 9 => ∀ i ∈ J, ev (rt i) (fun e => digit (p e)) = 0).trans_le
    (pow_le_pow_left₀ (chance_nonneg _ _) (vanish_le hJ) 5)

theorem dead_le : chance (boxInt 5 (-4) 8) (fun s1 => #(alive (modq s1)) < 237) ≤ 1 / 2 ^ 206 := by
  refine (chance_map _ _ _).trans_le (le_trans (chance_mono fun v _ h => ?_) ((chance_exists_mem_le _
    (powersetCard 20 univ) _).trans ((sum_le_card_nsmul _ _ _ fun J hJ => vanish_all (mem_powersetCard.1 hJ).2).trans ?_)))
  · obtain ⟨J, sub, hJ⟩ := exists_subset_card_eq (s := (alive (modq fun i => -4 + ((v i).val : ℤ)))ᶜ) (n := 20) (by
      rw [card_compl, Fintype.card_fin]
      omega)
    refine ⟨J, mem_powersetCard.2 ⟨subset_univ _, hJ⟩, fun j i hi => ?_⟩
    exact not_not.1 (not_exists.1 (mt mem_alive.2 (mem_compl.1 (sub hi))) j)
  · have : Nat.choose 256 20 ≤ 2 ^ 100 := by decide +kernel
    have : (Nat.choose 256 20 : ℝ) ≤ 2 ^ 100 := by exact_mod_cast this
    rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)

theorem mostKeysLight : MostKeysLight := by
  have swap : ((unif Mat).bind fun A => Stock.key.map fun s => low (image A s)) =
      (boxInt 5 (-4) 8).bind fun s1 => (boxInt 6 (-4) 8).bind fun s2 => (unif Mat).map fun A => low (image A (s1, s2)) := by
    refine (PMF.bind_comm (unif Mat) Stock.key fun A s => PMF.pure (low (image A s))).trans ?_
    refine (PMF.bind_bind ..).trans (congrArg _ (funext fun s1 => (PMF.bind_bind ..).trans (congrArg _ (funext fun s2 => ?_))))
    exact PMF.pure_bind ..
  rw [MostKeysLight, swap]
  refine (chance_bind_le_bad (E := fun s1 => #(alive (modq s1)) < 237) (r := 1 / 2 ^ 206) (by positivity)
    fun s1 _ h => chance_bind_le fun s2 _ => ?_).trans ((add_le_add dead_le le_rfl).trans (by norm_num))
  exact (chance_map _ _ _).trans_le (heavy_le (s := (s1, s2)) (not_lt.1 h))
end Common.LowBits
