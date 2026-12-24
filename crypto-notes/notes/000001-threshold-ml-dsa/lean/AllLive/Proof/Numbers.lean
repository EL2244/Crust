import AllLive.Proof.All
import AllLive.Statement.Numbers
import AllLive.Witness.Rate
import AllLive.Witness.Rows
import AllLive.Witness.Wider
/-! # The bound with numbers at the stock row for 3 of 5 -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Real
open Finset hiding image
set_option exponentiation.threshold 600

/-- The two lattice terms bound a chance, so their sum is not negative. -/
theorem lattice_nonneg {G : Setting} {S : Finset G.Party} (A : Adversary G) (ok : G.r.Ok) (few : #G.C < G.r.T) (dis : Disjoint S G.C)
    (card : #S = G.r.h) : 0 ≤ advKey S A + advTarget S A := by
  have a := keys _ _ S G.qs ((outer G).run A) ok few dis card true
  have b := solves _ _ S G.qs ((outer G).run A) ok few dis card
  have c := chance_nonneg (looped G.C G.qs S (startOnce S true)) ((outer G).run A)
  dsimp only at b
  unfold advKey advTarget; linarith
theorem two_rpow_le {x : ℝ} {n : ℕ} (h : n ≤ x) : (2 : ℝ) ^ (-x) ≤ 1 / 2 ^ n := by
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
theorem exp_le_of_small {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg x0]))).2]
theorem exp_half : exp 0.50004 ≤ 1.6488 := by
  have := Real.exp_bound' (x := 0.50004) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at this
  exact this.trans (by norm_num)
section
variable {κ : Kem} {C : Finset stock3of5.Party} {qc qs : ℕ} (hq : qs ≤ 2 ^ 64)
include hq
theorem qa_le : 0 ≤ (threeOfFive κ C qc qs).qa ∧ (threeOfFive κ C qc qs).qa ≤ 13 * 2 ^ 64 := by
  have : (qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  show (0 : ℝ) ≤ qs * (13 : ℕ) ∧ (qs : ℝ) * (13 : ℕ) ≤ _
  exact ⟨by positivity, by push_cast; linarith⟩
theorem samplers_le : exp (Λs (threeOfFive κ C qc qs)) ≤ 1.001 := by
  obtain ⟨a0, a⟩ := qa_le (κ := κ) (C := C) (qc := qc) hq
  have q : (qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
  have b1 := two_rpow_le (x := 92.43) (n := 92) (by norm_num)
  have b2 := two_rpow_le (x := 118.1) (n := 118) (by norm_num)
  have b3 := two_rpow_le (x := 105.1) (n := 105) (by norm_num)
  have : Λs (threeOfFive κ C qc qs) ≤ 0.0007 := by
    calc _ ≤ (5 : ℕ) * (13 * 2 ^ 64) * (2819 * (1 / 2 ^ 92) + 2 * (1 / 2 ^ 118) + 1 / 2 ^ 91) +
          2 * 2 ^ 64 * ((5 : ℕ) : ℝ) ^ 2 * 1280 * (1 / 2 ^ 105) := by unfold Λs; gcongr <;> rfl
      _ ≤ _ := by norm_num
  exact (exp_le_exp.2 this).trans ((exp_le_of_small (by norm_num) (by norm_num)).trans (by norm_num))
theorem images_le : 1 ≤ es ^ ((((5 : ℕ) : ℝ) + 2) * (threeOfFive κ C qc qs).qa) ∧
    es ^ ((((5 : ℕ) : ℝ) + 2) * (threeOfFive κ C qc qs).qa) ≤ 1 + 1e-8 := by
  obtain ⟨a0, a⟩ := qa_le (κ := κ) (C := C) (qc := qc) hq
  have e1 := one_le_es
  refine ⟨Real.one_le_rpow e1 (by positivity), ?_⟩
  have l : Real.log es ≤ 1 / 2 ^ 100 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith [es_le])
  rw [Real.rpow_def_of_pos (by linarith)]
  refine (exp_le_exp.2 (show _ ≤ (1 / 2 ^ 100 * (7 * (13 * 2 ^ 64)) : ℝ) from
    mul_le_mul l (by push_cast; linarith) (by positivity) (by positivity))).trans ?_
  exact (exp_le_of_small (by positivity) (by norm_num)).trans (by norm_num)
end
theorem le_boundAt (κ C qc qs) : let G := threeOfFive κ C qc qs
    ∀ (S : Finset G.Party) (A : Adversary G) (Qh : ℕ) (c : ℝ), Capped G S A Qh → 0 < c → c ≤ stock3of5.π →
      (game G).chance A ≤ boundAt G S A Qh c := by
  intro G S A Qh c ⟨few, dis, card, ⟨q1, hq⟩, q, M, cnt, hc, hQ⟩ c0 cπ
  have ok : stock3of5.Ok := (Witness.rowsFit _ (by simp [rows])).1
  have g : #Cᶜ = 5 - #C := by rw [card_compl, Fintype.card_fin]; rfl
  have few' : #C < 3 := few
  obtain ⟨F, f1, f2⟩ := Witness.sharpCosts #Cᶜ (by omega) (by omega)
  refine (claim G S 128 F A q M Qh ok few dis card (by norm_num) (c0.trans_le cπ) q1 cnt hc hQ).trans (add_le_add_right ?_ _)
  obtain ⟨a0, a⟩ := qa_le (κ := κ) (C := C) (qc := qc) hq
  obtain ⟨i1, i2⟩ : 1 ≤ es ^ (((G.r.N : ℝ) + 2) * G.qa) ∧ es ^ (((G.r.N : ℝ) + 2) * G.qa) ≤ 1 + 1e-8 := images_le hq
  have x0 : 0 ≤ ε₃ G + advKey S A + advTarget S A := by
    have := lattice_nonneg A ok few dis card
    have : 0 ≤ ε₃ G := div_nonneg a0 (by positivity)
    linarith
  have e2 : 0 ≤ ε₂ G Qh := by have := one_le_es; unfold ε₂; positivity
  have e1 : 0 ≤ εA + ε₁ G Qh := by unfold εA ε₁; positivity
  have lam : exp (Λ G F / 128) ≤ 1.6488 := by
    refine (exp_le_exp.2 ?_).trans exp_half
    have q' : (qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hq
    have g5 : ((#Cᶜ : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : #Cᶜ ≤ 5)
    have t1 : 2 * (qs : ℝ) * F.release ≤ 2 * 2 ^ 64 * (1 / 2 ^ 59) :=
      (mul_le_mul_of_nonneg_left f1 (by positivity)).trans (by gcongr)
    have t2 : (#Cᶜ : ℝ) * G.qa * F.bit ≤ 5 * (13 * 2 ^ 64) * (1 / 2 ^ 78) :=
      (mul_le_mul_of_nonneg_left f2 (by positivity)).trans (by gcongr)
    rw [div_le_iff₀ (by norm_num)]
    exact (add_le_add t1 t2).trans (by norm_num)
  have core : εcore G S A Qh F ≤ ε₂ G Qh + 1.649 * (ε₃ G + advKey S A + advTarget S A) ^ (127 / 128 : ℝ) := by
    refine add_le_add_right ?_ _
    rw [show (1 - 1 / 128 : ℝ) = 127 / 128 by norm_num, Real.mul_rpow (zero_le_one.trans i1) x0, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg x0 _)
    exact (mul_le_mul lam ((Real.rpow_le_self_of_one_le i1 (by norm_num)).trans i2) (Real.rpow_nonneg (zero_le_one.trans i1) _)
      (by norm_num)).trans (by norm_num)
  have core0 : 0 ≤ εcore G S A Qh F := add_nonneg e2 (mul_nonneg (exp_pos _).le (Real.rpow_nonneg (mul_nonneg (zero_le_one.trans i1) x0) _))
  have top := mul_le_mul (samplers_le (κ := κ) (C := C) (qc := qc) hq) (Real.rpow_le_rpow core0 core (z := 1 - 1 / 2 ^ 14) (by norm_num))
    (Real.rpow_nonneg core0 _) (by norm_num)
  exact div_le_div₀ (add_nonneg e1 (mul_nonneg (by norm_num) (Real.rpow_nonneg (core0.trans core) _))) (add_le_add_right top _)
    (pow_pos c0 3) (pow_le_pow_left₀ c0.le cπ 3)
theorem atThreeOfFive : AtThreeOfFive := fun κ C qc qs S A Qh cap =>
  ⟨le_boundAt κ C qc qs S A Qh _ cap (lt_of_lt_of_le (by norm_num) Witness.passRate) le_rfl,
    le_boundAt κ C qc qs S A Qh _ cap (by norm_num) Witness.passRate⟩
/-- A power of a number below `b / 2^n`, where `b ≥ 1`. -/
theorem rpow_le_scaled {x b z : ℝ} {n : ℕ} (x0 : 0 ≤ x) (b1 : 1 ≤ b) (h : x ≤ b / 2 ^ n) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    x ^ (1 - z) ≤ b / 2 ^ n * exp (n * z) := by
  refine (Real.rpow_le_rpow x0 h (by linarith)).trans ?_
  rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv _ (_ ^ z)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_le_comm₀ (by positivity) (exp_pos _), ← exp_neg]
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right b1 (by positivity)) z0)
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, ← Real.rpow_mul zero_le_two, Real.rpow_def_of_pos two_pos]
  have := Real.log_two_lt_d9
  exact exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) z0])
theorem withNumbers : WithNumbers := by
  intro κ C qc qs G S A Qh cap hc hQ cpa fails key target
  refine (atThreeOfFive κ C qc qs S A Qh cap).2.trans (le_trans ?_ (by norm_num : (11 / 2 ^ 128 + 7 / 2 ^ 128 / (9 / 10) ^ 3 : ℝ) ≤ _))
  obtain ⟨a0, a⟩ := qa_le (κ := κ) (C := C) (qc := qc) cap.sessions.2
  have c' : (qc : ℝ) ≤ 2 ^ 68 := by exact_mod_cast hc
  have Q' : (Qh : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hQ.trans (by norm_num : 2 ^ 96 ≤ 2 ^ 100)
  have g5 : ((#Cᶜ : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin 5)
  have ok : stock3of5.Ok := (Witness.rowsFit _ (by simp [rows])).1
  have x0 : 0 ≤ ε₃ G + advKey S A + advTarget S A := by
    have := lattice_nonneg A ok cap.few cap.apart cap.hidden'
    have : 0 ≤ ε₃ G := div_nonneg a0 (by positivity)
    linarith
  have t0 : ε₀ G A Qh ≤ 11 / 2 ^ 128 := by
    have s : ∑ j ∈ Cᶜ, (advCpa A j + κ.fails) ≤ 5 * (1 / 2 ^ 128 + 1 / 2 ^ 128) :=
      (sum_le_card_nsmul _ _ _ fun j hj => add_le_add (cpa j (mem_compl.1 hj)) fails).trans (by rw [nsmul_eq_mul]; gcongr)
    calc _ ≤ (2 ^ 68) ^ 2 / 2 ^ 385 + 7 * (2 ^ 100) ^ 2 / 2 ^ 513 + 5 * 2 ^ 100 / 2 ^ 256 + 5 * (1 / 2 ^ 128 + 1 / 2 ^ 128) +
          (5 ^ 2 + 3 * 5) / 2 * 2 ^ 100 / 2 ^ 256 + (2 ^ 68 + 33 * ((5 : ℕ) : ℝ)) * 2 ^ 100 / 2 ^ 512 := by
          have q0 : (0 : ℝ) ≤ qc := by positivity
          exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (by gcongr) (by gcongr)) (by gcongr)) s) (by gcongr))
            (div_le_div_of_nonneg_right (mul_le_mul (add_le_add_left c' _) Q' (by positivity) (by positivity)) (by positivity))
      _ ≤ _ := by norm_num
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
  have t3 : ε₃ G + advKey S A + advTarget S A ≤ 1.0001 / 2 ^ 127 := by
    have : ε₃ G ≤ 13 * 2 ^ 64 / 2 ^ 350 := div_le_div_of_nonneg_right a (by positivity)
    exact (add_le_add (add_le_add this key) target).trans (by norm_num)
  have t4 : (ε₃ G + advKey S A + advTarget S A) ^ (127 / 128 : ℝ) ≤ 1.0001 / 2 ^ 126 := by
    refine (Real.rpow_le_rpow x0 t3 (by norm_num)).trans ?_
    rw [Real.div_rpow (by norm_num) (by positivity), ← Real.rpow_natCast 2 127, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 126]
    exact div_le_div₀ (by norm_num) (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num))
  have t5 := rpow_le_scaled (x := ε₂ G Qh + 1.649 * (ε₃ G + advKey S A + advTarget S A) ^ (127 / 128 : ℝ)) (b := 1.65) (n := 126)
    (z := 1 / 2 ^ 14) (add_nonneg t2.1 (mul_nonneg (by norm_num) (Real.rpow_nonneg x0 _))) (by norm_num)
    ((add_le_add t2.2 (mul_le_mul_of_nonneg_left t4 (by norm_num))).trans (by norm_num)) (by norm_num) (by norm_num)
  have t6 := t5.trans (mul_le_mul_of_nonneg_left (exp_le_of_small (by positivity) (by norm_num)) (by positivity))
  refine add_le_add t0 (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (add_le_add t1 (mul_le_mul_of_nonneg_left t6 (by norm_num))).trans (by norm_num)
end AllLive.Proof
