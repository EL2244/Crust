import AllLive.Proof.Numbers
/-! # The all-live signer: the number at 3 of 5 for each level of the advantages -/
noncomputable section
namespace AllLive
open Classical Common Common.Hop Real Proof
open Finset hiding image
set_option exponentiation.threshold 600

/-- The factor 21 of `WithNumbers` holds at each level `2^-k` from 1 down to `2^-128`. So a reader puts in the advantage
that a cost model gives at the work of the solvers, which at the caps is larger than `2^-128`. -/
def AtLevel : Prop := ∀ κ C qc qs, let G := threeOfFive κ C qc qs
  ∀ (S : Finset G.Party) (A : Adversary G) (Qh k : ℕ), Capped G S A Qh → qc ≤ 2 ^ 68 → Qh ≤ 2 ^ 96 → k ≤ 128 →
    (∀ j ∉ C, advCpa A j ≤ 1 / 2 ^ k) → κ.fails ≤ 1 / 2 ^ k → advKey S A ≤ 1 / 2 ^ k → advTarget S A ≤ 1 / 2 ^ k →
    (game G).chance A ≤ 21 / 2 ^ k

theorem atLevel : AtLevel := by
  intro κ C qc qs G S A Qh k cap hc hQ hk cpa fails key target
  have u0 : (1 / 2 ^ 128 : ℝ) ≤ 1 / 2 ^ k := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hk)
  have k' : (k : ℝ) ≤ 128 := by exact_mod_cast hk
  have root : (1 / 2 ^ k : ℝ) ^ (127 / 128 : ℝ) ≤ 2 * (1 / 2 ^ k) := by
    rw [show (2 * (1 / 2 ^ k) : ℝ) = 2 ^ (1 : ℝ) * (1 / 2 ^ k) by rw [Real.rpow_one], one_div, ← Real.rpow_natCast,
      ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have scaled (x : ℝ) (x0 : 0 ≤ x) (h : x ≤ 6.6 * (1 / 2 ^ k)) : x ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ 6.6 * (1 / 2 ^ k) * 1.008 := by
    have e : exp (k * (1 / 2 ^ 14)) ≤ 1.008 :=
      ((exp_le_exp.2 (by linarith : (k * (1 / 2 ^ 14) : ℝ) ≤ 1 / 128)).trans
        (exp_le_of_small (by norm_num) (by norm_num))).trans (by norm_num)
    rw [mul_one_div] at h ⊢
    exact (rpow_le_scaled x0 (by norm_num) h (by norm_num) (by norm_num)).trans (mul_le_mul_of_nonneg_left e (by positivity))
  rw [← mul_one_div (21 : ℝ)]
  generalize (1 / 2 ^ k : ℝ) = u at cpa fails key target u0 root scaled ⊢
  have pos : 0 ≤ u := le_trans (by positivity) u0
  refine (atThreeOfFive κ C qc qs S A Qh cap).2.trans ?_
  obtain ⟨a0, a⟩ := qa_le (κ := κ) (C := C) (qc := qc) cap.sessions.2
  have c' : (qc : ℝ) ≤ 2 ^ 68 := by exact_mod_cast hc
  have Q' : (Qh : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hQ.trans (by norm_num : 2 ^ 96 ≤ 2 ^ 100)
  have g5 : ((#Cᶜ : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin 5)
  have ok : stock3of5.Ok := (Witness.rowsFit _ (by simp [rows])).1
  have x0 : 0 ≤ ε₃ G + advKey S A + advTarget S A := by
    have := lattice_nonneg A ok cap.few cap.apart cap.hidden'
    have : 0 ≤ ε₃ G := div_nonneg a0 (by positivity)
    linarith
  have t0 : ε₀ G A Qh ≤ 11 * u := by
    have s : ∑ j ∈ Cᶜ, (advCpa A j + κ.fails) ≤ 5 * (u + u) :=
      (sum_le_card_nsmul _ _ _ fun j hj => add_le_add (cpa j (mem_compl.1 hj)) fails).trans (by rw [nsmul_eq_mul]; gcongr)
    have rest : ((2 ^ 68) ^ 2 / 2 ^ 385 + 7 * (2 ^ 100) ^ 2 / 2 ^ 513 + 5 * 2 ^ 100 / 2 ^ 256 +
        (5 ^ 2 + 3 * 5) / 2 * 2 ^ 100 / 2 ^ 256 + (2 ^ 68 + 33 * ((5 : ℕ) : ℝ)) * 2 ^ 100 / 2 ^ 512 : ℝ) ≤ 1 / 2 ^ 128 := by norm_num
    calc _ ≤ (2 ^ 68) ^ 2 / 2 ^ 385 + 7 * (2 ^ 100) ^ 2 / 2 ^ 513 + 5 * 2 ^ 100 / 2 ^ 256 + 5 * (u + u) +
          (5 ^ 2 + 3 * 5) / 2 * 2 ^ 100 / 2 ^ 256 + (2 ^ 68 + 33 * ((5 : ℕ) : ℝ)) * 2 ^ 100 / 2 ^ 512 := by
          have q0 : (0 : ℝ) ≤ qc := by positivity
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (by gcongr) (by gcongr)) (by gcongr)) s) (by gcongr))
            (div_le_div_of_nonneg_right (mul_le_mul (add_le_add_left c' _) Q' (by positivity) (by positivity)) (by positivity))
      _ ≤ _ := by linarith
  have t1 : εA + ε₁ G Qh ≤ 1 / 2 ^ 200 := by
    have : ε₁ G Qh ≤ 2 ^ 68 * 2 ^ 100 / 2 ^ 384 := by unfold ε₁; gcongr
    unfold εA; exact (add_le_add_right this _).trans (by norm_num)
  have t2 : 0 ≤ ε₂ G Qh ∧ ε₂ G Qh ≤ 1 / 2 ^ 200 := by
    have e1 := one_le_es; have e2 := es_le
    refine ⟨by unfold ε₂; positivity, ?_⟩
    calc ε₂ G Qh ≤ 13 * 2 ^ 64 * 2 * (2 ^ 100 + 8 * (13 * 2 ^ 64)) / 2 ^ 500 :=
          div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul a (e2.trans (by norm_num)) (by linarith) (by positivity))
            (add_le_add Q' (mul_le_mul_of_nonneg_left a (by norm_num))) (by positivity) (by positivity)) (by positivity)
            (pow_le_pow_right₀ one_le_two (by decide))
      _ ≤ _ := by norm_num
  have tiny : (1 / 2 ^ 200 : ℝ) ≤ 0.0002 * u := le_trans (by norm_num) (mul_le_mul_of_nonneg_left u0 (by norm_num))
  have t3 : ε₃ G + advKey S A + advTarget S A ≤ 2.0002 * u := by
    have : ε₃ G ≤ 13 * 2 ^ 64 / 2 ^ 350 := div_le_div_of_nonneg_right a (by positivity)
    have : ε₃ G ≤ 1 / 2 ^ 200 := this.trans (by norm_num)
    linarith
  have t4 : (ε₃ G + advKey S A + advTarget S A) ^ (127 / 128 : ℝ) ≤ 2.0002 * (2 * u) := by
    refine (Real.rpow_le_rpow x0 t3 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) pos]
    exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) root (Real.rpow_nonneg pos _) (by norm_num)
  have t5 := scaled (ε₂ G Qh + 1.649 * (ε₃ G + advKey S A + advTarget S A) ^ (127 / 128 : ℝ))
    (add_nonneg t2.1 (mul_nonneg (by norm_num) (Real.rpow_nonneg x0 _))) (by linarith [t2.2])
  refine (add_le_add t0 (div_le_div_of_nonneg_right (c := (9 / 10) ^ 3) (b := 7 * u) (by linarith) (by positivity))).trans ?_
  rw [show (7 * u / (9 / 10) ^ 3 : ℝ) = 7000 / 729 * u by ring]
  linarith
end AllLive
