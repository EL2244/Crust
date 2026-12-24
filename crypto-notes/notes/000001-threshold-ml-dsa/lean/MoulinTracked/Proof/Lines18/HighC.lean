import MoulinTracked.Proof.Lines18.HighB
import MoulinTracked.Proof.Lines18.HighChkA
import MoulinTracked.Proof.Lines18.HighChkB
import MoulinTracked.Proof.Lines18.HighChkC
import MoulinTracked.Proof.Lines18.LiebBeta
import MoulinTracked.Proof.Lines18.SharpMix
import Moulin.Proof.Renyi.HClose2

open MeasureTheory Matrix Finset
open scoped Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines18.High

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs.Names

lemma blocks_ok : ∀ b ∈ blocks, b.OK := fun b hb => by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hb
  have e' : b ∈ blocks[i]? := by rw [List.getElem?_eq_getElem hi, e]; rfl
  have : i < 27 := hi
  interval_cases i
  exacts [blk0 b e', blk1 b e', blk2 b e', blk3 b e', blk4 b e', blk5 b e', blk6 b e', blk7 b e', blk8 b e', blk9 b e', blk10 b e', blk11 b e', blk12 b e', blk13 b e', blk14 b e', blk15 b e', blk16 b e', blk17 b e', blk18 b e', blk19 b e', blk20 b e', blk21 b e', blk22 b e', blk23 b e', blk24 b e', blk25 b e', blk26 b e']

lemma opx_nn (s J : ℕ) : 0 ≤ opx s J := by unfold opx; positivity

lemma opx_succ (s : ℕ) {J : ℕ} (hJ : 1 ≤ J) : opx s (J + 1) = opx s J * ((2 * J + 1) * (25 * s / (4 * 670400))) := by
  unfold opx
  rw [show 2 * (J + 1) - 1 = 2 * J - 1 + 2 by omega, Nat.doubleFactorial_add_two, show 2 * J - 1 + 2 = 2 * J + 1 by omega]
  push_cast
  ring

lemma opx_ends (s : ℕ) {a b J : ℕ} (ha : 1 ≤ a) (h1 : a ≤ J) (h2 : J ≤ b) : opx s J ≤ max (opx s a) (opx s b) := by
  have c0 : (0 : ℚ) ≤ 25 * s / (4 * 670400) := by positivity
  have mono : ∀ {i j : ℕ}, i ≤ j → ((2 * i + 1 : ℚ) * (25 * s / (4 * 670400))) ≤ (2 * j + 1) * (25 * s / (4 * 670400)) :=
    fun h => mul_le_mul_of_nonneg_right (by exact_mod_cast by omega) c0
  by_cases h : 1 ≤ (2 * J + 1 : ℚ) * (25 * s / (4 * 670400))
  · refine le_max_of_le_right ?_
    induction b, h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => rw [opx_succ s (by omega)]; exact ih.trans (le_mul_of_one_le_right (opx_nn _ _) (h.trans (mono hn)))
  · refine le_max_of_le_left ?_
    have key : ∀ n, a ≤ n → n ≤ J → opx s n ≤ opx s a := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ n hn ih =>
        intro h'
        rw [opx_succ s (by omega)]
        exact (mul_le_of_le_one_right (opx_nn _ _) ((mono (by omega)).trans (not_le.1 h).le)).trans (ih (by omega))
    exact key J h1 le_rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}

lemma Con.mono {s s' K : ℕ} {b b' : ℝ} (h : Con U s K b) (hs : s' ≤ s) (hb : b ≤ b') : Con U s' K b' :=
  fun R a hR hc => (h R a hR (hc.trans hs)).trans (mul_le_mul_of_nonneg_left hb (sum_nonneg fun _ _ => sq_nonneg _))

lemma con_op (hU : Flat U) (hH : Fintype.card ι = 670400) (s J : ℕ) :
    Con U s (2 * J) ((opx s J : ℝ) * (2 / 5) ^ (2 * J)) := fun R a hR hc => by
  have h := Sharp.oneLe_op hU J R a hR
  rw [nrm2_sq, hH] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have hc' : (R.card : ℝ) ≤ s := by exact_mod_cast hc
  unfold opx
  push_cast
  rw [mul_assoc, pow_mul, ← mul_pow, show (25 * s / (4 * 670400) * (2 / 5) ^ 2 : ℝ) = s / 670400 by ring]
  gcongr

lemma con_beta (hU : Flat U) (hH : Fintype.card ι = 670400) {b : Blk} (hb : b.OK) {K : ℕ} (hK : b.Kb ≤ K) :
    Con U (b.r2 + 55) K b.th1 := fun R a hR hc => by
  obtain ⟨-, -, h1, -, h2, h3, h4, h5, h6, -⟩ := hb
  have v0 : (0 : ℝ) < b.vq := by exact_mod_cast h4
  have v1 : (b.vq : ℝ) ≤ 16384 := by exact_mod_cast h5
  have he : Real.exp ((b.vq : ℝ) / 1024) ≤ (b.sg : ℝ) / 2 ^ 24 := by
    have x0 : (0 : ℝ) ≤ b.vq / 16384 := by positivity
    have e := H2.Cl.exp_le (x := (b.vq : ℝ) / 16384) (by rw [abs_of_nonneg x0]; linarith)
    rw [abs_of_nonneg x0] at e
    have h6' := (Rat.cast_le (K := ℝ)).2 h6
    unfold tay at h6'
    push_cast at h6'
    rw [show (b.vq : ℝ) / 1024 = (16 : ℕ) * (b.vq / 16384) by push_cast; ring, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le e 16).trans h6'
  have hβ := Lieb.beta_rat_peak hU hR hc h2 (hH ▸ h3) h1 (by positivity) he
  refine ((l2S0 ι).one U R K a hU.orth).trans (mul_le_mul_of_nonneg_left
    ((Khin.betaAnti U hU R _ _ hK).trans (hβ.trans (le_of_eq ?_))) (sum_nonneg fun _ _ => sq_nonneg _))
  unfold Blk.th1
  push_cast
  rfl

lemma cd_le {ν : ℚ} (hν : 0 ≤ ν) (d : ℕ) : ((670400 : ℕ).choose d : ℝ) ^ 2 * (ν : ℝ) ^ d ≤ cd ν d := by
  have h : ((670400 : ℕ).choose d : ℝ) ≤ (670400 : ℕ) ^ d / d ! := Nat.choose_le_pow_div _ _
  have hν' : (0 : ℝ) ≤ ν := by exact_mod_cast hν
  unfold cd
  push_cast at h ⊢
  gcongr

noncomputable def Blk.row (b : Blk) : Row where
  D := 55
  μ d := 7 / 8 * (if d < 55 then (b.tq d : ℝ) / b.T else 0) + 1 / 448
  θ0 d := b.th0 d
  θ1 _ := b.th1

lemma tq_nn (b : Blk) (d : ℕ) : (0 : ℝ) ≤ b.tq d := by unfold Blk.tq; push_cast; positivity
lemma T_eq (b : Blk) : (b.T : ℝ) = ∑ d ∈ range 55, (b.tq d : ℝ) := by unfold Blk.T; push_cast; rfl
lemma T_nn (b : Blk) : (0 : ℝ) ≤ b.T := T_eq b ▸ sum_nonneg fun d _ => tq_nn b d
lemma mu_ge (b : Blk) (d : ℕ) : 1 / 448 ≤ b.row.μ d := by
  have := tq_nn b d; have := T_nn b
  refine le_add_of_nonneg_left ?_
  split_ifs <;> positivity
lemma th0_nn (b : Blk) (d : ℕ) : (0 : ℝ) ≤ b.th0 d := by
  unfold Blk.th0; split_ifs; exacts [by exact_mod_cast le_max_of_le_left (opx_nn _ _), by simp]
lemma th1_nn (b : Blk) : (0 : ℝ) ≤ b.th1 := by unfold Blk.th1; push_cast; positivity

lemma row_ok (hU : Flat U) (hH : Fintype.card ι = 670400) {b : Blk} (hb : b.OK) {r : ℕ} (h1 : b.r1 ≤ r) (h2 : r ≤ b.r2) :
    b.row.OK U (2 / 5) r where
  pos d := lt_of_lt_of_le (by norm_num) (mu_ge b d)
  sum := by
    show ∑ d ∈ range (55 + 1), (7 / 8 * (if d < 55 then (b.tq d : ℝ) / b.T else 0) + 1 / 448) ≤ 1
    rw [sum_add_distrib, ← mul_sum, sum_range_succ, if_neg (lt_irrefl _), add_zero,
      sum_congr rfl fun d hd => if_pos (mem_range.1 hd), ← sum_div, ← T_eq, sum_const, card_range, nsmul_eq_mul]
    have := div_self_le_one (b.T : ℝ)
    push_cast
    linarith
  n0 := th0_nn b
  n1 _ := th1_nn b
  con d hd J hJ hr := by
    have hd' : d < 55 := hd
    by_cases h : J < b.J1
    · have h0 : b.J0 d ≤ J := max_le hJ (by omega)
      refine (con_op hU hH (b.r2 + d) J).mono (by omega) (le_add_of_le_of_nonneg ?_ (th1_nn b))
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      show _ ≤ (b.th0 d : ℝ)
      rw [Blk.th0, if_pos (by omega)]
      exact_mod_cast opx_ends _ (le_trans (by norm_num) (le_max_left 27 _)) h0 h.le
    · have := hb.2.2.2.1
      exact (con_beta hU hH hb (by omega)).mono (by omega)
        (le_add_of_nonneg_left (mul_nonneg (th0_nn b d) (by positivity)))

lemma row_A0 {b : Blk} (hb : b.OK) {r : ℕ} (h1 : b.r1 ≤ r) : b.row.A0 670400 nu0 ≤ 1 / 2 ^ 256 * (9 / 2) ^ r := by
  have h := (Rat.cast_le (K := ℝ)).2 hb.2.1
  push_cast at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h1) (by positivity)))
  rw [pow_two, ← mul_assoc]
  conv_rhs => rw [mul_comm, T_eq b, sum_mul, ← T_eq b]
  refine sum_le_sum fun d hd => ?_
  have hd' : d < 55 := mem_range.1 hd
  have c := (Rat.cast_le (K := ℝ)).2 (hb.1 d hd')
  push_cast at c
  have c2 := (mul_le_mul_of_nonneg_right (cd_le (ν := nu0) (by norm_num [nu0]) d) (th0_nn b d)).trans c
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (mu_ge b d))]
  refine c2.trans ?_
  have t0 := tq_nn b d
  have tT : (b.tq d : ℝ) ≤ b.T := T_eq b ▸ single_le_sum (f := fun d => (b.tq d : ℝ)) (fun d _ => tq_nn b d) hd
  show _ ≤ _ * (7 / 8 * (if d < 55 then (b.tq d : ℝ) / b.T else 0) + 1 / 448)
  rw [if_pos hd']
  rcases t0.eq_or_lt with e | e
  · rw [← e]; simp
  · have T0 : (0 : ℝ) < b.T := e.trans_le tT
    have : (b.tq d : ℝ) * (8 / 7 * b.T) * (7 / 8 * (b.tq d / b.T)) = b.tq d ^ 2 := by field_simp
    rw [mul_add, this]
    exact le_add_of_nonneg_right (by positivity)

lemma row_A1 {b : Blk} (hb : b.OK) {r : ℕ} (h1 : b.r1 ≤ r) : b.row.A1 670400 nu1 ≤ 1 / 2 ^ 768 * (5 / 4) ^ r := by
  have h := (Rat.cast_le (K := ℝ)).2 hb.2.2.2.2.2.2.2.2.2
  have e := (Rat.cast_le (K := ℝ)).2 c_E1
  push_cast at h e
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h1) (by positivity)))
  have n1 : (0 : ℝ) ≤ nu1 := by norm_num [nu1]
  have q : ∀ {a : ℝ} (d : ℕ), 0 ≤ a → a / b.row.μ d ≤ 448 * a := fun d ha =>
    (div_le_div_of_nonneg_left ha (by norm_num) (mu_ge b d)).trans_eq (by ring)
  have f0 : (0 : ℝ) ≤ ((55)! : ℕ) := Nat.cast_nonneg _
  have p0 : (0 : ℝ) ≤ 2 * (670400 * (nu1 : ℝ)) ^ 55 / ((55)! : ℕ) :=
    div_nonneg (mul_nonneg zero_le_two (pow_nonneg (mul_nonneg (by norm_num) n1) _)) f0
  rw [mul_add]
  refine add_le_add ?_ (q 55 p0)
  have := th1_nn b
  calc _ ≤ ∑ d ∈ range 55, 448 * ((cd nu1 d : ℝ) * b.th1) := sum_le_sum fun d _ =>
        (q d (mul_nonneg (by positivity) this)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (cd_le (ν := nu1) (by norm_num [nu1]) d) this) (by norm_num))
    _ ≤ _ := by rw [← mul_sum, ← sum_mul, mul_comm _ (b.th1 : ℝ)]; gcongr

theorem rows (hU : Flat U) (hH : Fintype.card ι = 670400) (r : ℕ) (hr : 1 ≤ r) :
    ∃ T : Row, T.OK U (2 / 5) r ∧ T.A0 (Fintype.card ι) nu0 ≤ 1 / 2 ^ 256 * (9 / 2) ^ r ∧
      T.A1 (Fintype.card ι) nu1 ≤ 1 / 2 ^ 768 * (5 / 4) ^ r := by
  rw [hH]
  by_cases h : r < 2400
  · obtain ⟨b, hb, h1, h2⟩ := blocks_cover r h hr
    exact ⟨b.row, row_ok hU hH (blocks_ok b hb) h1 h2, row_A0 (blocks_ok b hb) h1, row_A1 (blocks_ok b hb) h1⟩
  · refine ⟨⟨0, fun _ => 1, fun _ => 0, fun _ => 0⟩, ⟨fun _ => one_pos, by simp, fun _ => le_rfl, fun _ => le_rfl,
      fun d hd => absurd hd (Nat.not_lt_zero d)⟩, by simp only [Row.A0, range_zero, sum_empty]; positivity, ?_⟩
    have e := (Rat.cast_le (K := ℝ)).2 c_last
    push_cast at e
    refine le_trans ?_ (e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (not_lt.1 h)) (by positivity)))
    simp [Row.A1]

end MoulinTracked.Proof.Lines18.High
