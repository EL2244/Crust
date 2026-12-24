import Moulin.Proof.Nonce.NormRows
import Moulin.Proof.Renyi.Herm
import Moulin.Proof.Renyi.HermTailE4

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal Nat

namespace Moulin.Proof.Renyi.K21.Hl5
open Moulin.Proof.Renyi.HermSpec

lemma exp_neg_le {t : ℝ} {m : ℕ} (h : (m : ℝ) * (ln2 : ℝ) ≤ t) : Real.exp (-t) ≤ 1 / 2 ^ m := by
  have h2 : Real.log 2 ≤ (ln2 : ℝ) := by
    have := Real.log_two_lt_d9; unfold ln2; push_cast; linarith
  have : Real.exp (-t) ≤ Real.exp (-(m * Real.log 2)) := by
    apply Real.exp_le_exp.2
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
    linarith
  rw [Real.exp_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)] at this
  rw [Real.exp_neg, one_div]; exact this

lemma exp_le_c64 {t : ℝ} {n : ℕ} (h : t ≤ (n : ℝ) / 64) : Real.exp t ≤ (c64 : ℝ) ^ n := by
  have h1 : Real.exp (1 / 64) ≤ (c64 : ℝ) := by
    have := Real.exp_bound' (x := 1 / 64) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    refine this.trans ?_
    unfold c64
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  calc Real.exp t ≤ Real.exp (n * (1 / 64)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 64) ^ n := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

lemma E4_le (r : Row) (h : r.OK) : E4 r.th r.L ≤ 1 + (r.E1 : ℝ) := by
  obtain ⟨-, h2, h3, h4, -, -, -, h8, h9, -⟩ := h
  have h2' : (0 : ℝ) ≤ r.th := by exact_mod_cast h2
  have h3' : (6 : ℝ) ≤ r.L := by exact_mod_cast h3
  have h4' : (72 : ℝ) * r.th < 1 := by exact_mod_cast h4
  have h8' : (r.c : ℝ) * (ln2 : ℝ) ≤ 18 - 1296 * r.th := by exact_mod_cast h8
  have h9' : (r.c : ℝ) * (ln2 : ℝ) ≤ (r.L : ℝ) ^ 2 / 2 - r.th * (r.L : ℝ) ^ 4 := by exact_mod_cast h9
  have hb := herm_e4bound r.th 6 r.L 3 h2' (by norm_num) h3' (by linarith)
  refine hb.trans ?_
  set u : ℝ := 1 - 72 * r.th with hu
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have e1 : (1 : ℝ) - 2 * r.th * 6 ^ 2 = u := by rw [hu]; ring
  have hs : u ≤ √u := Real.le_sqrt_of_sq_le (by nlinarith)
  have a1 : Real.exp (r.th * 6 ^ 4 - 6 ^ 2 / 2) ≤ 1 / 2 ^ r.c := by
    have := exp_neg_le h8'; convert this using 2; ring
  have a2 : Real.exp (r.th * (r.L : ℝ) ^ 4 - (r.L : ℝ) ^ 2 / 2) ≤ 1 / 2 ^ r.c := by
    have := exp_neg_le h9'; convert this using 2; ring
  have a3 := mul_le_mul_of_nonneg_left (max_le a1 a2)
    (show (0 : ℝ) ≤ (r.L - 6) * (4 / 5) by nlinarith)
  have a4 : (r.th : ℝ) ^ 3 * 10395 / 6 / (u ^ 6 * √u) ≤ (r.th : ℝ) ^ 3 * 10395 / 6 / u ^ 7 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc u ^ 7 = u ^ 6 * u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have e2 : (r.E1 : ℝ) = 3 * r.th + 105 * (r.th : ℝ) ^ 2 / 2 + (r.th : ℝ) ^ 3 * 10395 / 6 / u ^ 7
      + (r.L - 6) * (4 / 5) * (1 / 2 ^ r.c) := by
    unfold Row.E1; push_cast; rw [hu]; ring
  rw [e1, e2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.doubleFactorial, Nat.factorial] at a3 a4 ⊢
  linarith

lemma mass_le (r : Row) (h : r.OK) :
    2 * Real.exp (-(11264 * (r.s : ℝ) ^ 2)) + 2 * (11264 : ℕ) * Real.exp (-(r.L : ℝ) ^ 2 / 2)
      + Real.exp (-(r.th * (11264 : ℕ) * r.t4)) * E4 r.th r.L ^ 11264 ≤ 3 / 2 ^ r.a := by
  have hE := E4_le r h
  obtain ⟨-, -, -, -, -, h6, h7, -, -, h10, -⟩ := h
  have h6' : ((r.a + 1 : ℕ) : ℝ) * (ln2 : ℝ) ≤ 11264 * (r.s : ℝ) ^ 2 := by exact_mod_cast h6
  have h7' : ((r.a + 15 : ℕ) : ℝ) * (ln2 : ℝ) ≤ (r.L : ℝ) ^ 2 / 2 := by exact_mod_cast h7
  have h10' : (r.a : ℝ) * (ln2 : ℝ) ≤ r.th * 11264 * r.t4 - 11264 * r.E1 := by exact_mod_cast h10
  have a1 := exp_neg_le h6'
  have a2 := exp_neg_le h7'
  have a3 := exp_neg_le h10'
  have hE0 : 0 ≤ E4 r.th r.L := integral_nonneg fun _ => (Real.exp_pos _).le
  have a4 : E4 r.th r.L ^ 11264 ≤ Real.exp (11264 * r.E1) := by
    have : E4 r.th r.L ≤ Real.exp r.E1 := hE.trans (by linarith [Real.add_one_le_exp (r.E1 : ℝ)])
    have h2 := pow_le_pow_left₀ hE0 this 11264
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat] at h2
  have a5 : Real.exp (-(r.th * (11264 : ℕ) * r.t4)) * E4 r.th r.L ^ 11264 ≤ 1 / 2 ^ r.a := by
    refine (mul_le_mul_of_nonneg_left a4 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine le_trans (le_of_eq ?_) a3
    congr 1; push_cast; ring
  have hp : (0 : ℝ) < 2 ^ r.a := by positivity
  have b1 : 2 * Real.exp (-(11264 * (r.s : ℝ) ^ 2)) ≤ 1 / 2 ^ r.a := by
    have : (1 : ℝ) / 2 ^ (r.a + 1) = 1 / 2 ^ r.a / 2 := by rw [pow_succ]; field_simp
    linarith
  have b2 : 2 * (11264 : ℕ) * Real.exp (-(r.L : ℝ) ^ 2 / 2) ≤ 1 / 2 ^ r.a := by
    have e : (1 : ℝ) / 2 ^ (r.a + 15) = 1 / 2 ^ r.a / 32768 := by rw [pow_add]; field_simp; norm_num
    have e' : -(r.L : ℝ) ^ 2 / 2 = -((r.L : ℝ) ^ 2 / 2) := by ring
    have : (0 : ℝ) < 1 / 2 ^ r.a := by positivity
    rw [e']; push_cast; linarith
  have : (3 : ℝ) / 2 ^ r.a = 1 / 2 ^ r.a + 1 / 2 ^ r.a + 1 / 2 ^ r.a := by ring
  linarith

lemma level_le (r : Row) (h : r.OK) (d : ℕ → ℝ) (hd : ∀ k ∈ range 19, |d k| * √(k ! : ℝ) ≤ w k) :
    ∑ k ∈ range 19, l5 11264 (d k) k (r.R k)
      (2 * √(11264 * (r.s : ℝ) ^ 2 / (11264 : ℕ)) + 2 * (11264 * (r.s : ℝ) ^ 2) / (11264 : ℕ)) r.t4 ≤ r.tau := by
  obtain ⟨h1, -, -, -, -, -, -, -, -, -, h11, h12⟩ := h
  have h1' : (0 : ℝ) ≤ r.s := by exact_mod_cast h1
  have e : 2 * √(11264 * (r.s : ℝ) ^ 2 / (11264 : ℕ)) + 2 * (11264 * (r.s : ℝ) ^ 2) / (11264 : ℕ)
      = 2 * r.s + 2 * (r.s : ℝ) ^ 2 := by
    have : 11264 * (r.s : ℝ) ^ 2 / (11264 : ℕ) = (r.s : ℝ) ^ 2 := by push_cast; ring
    rw [this, Real.sqrt_sq h1']; push_cast; ring
  rw [e]
  have h12' : ∑ k ∈ range 19, 11264 * (w k : ℝ) / (r.R k : ℝ) ^ k * (c64 : ℝ) ^ r.n k ≤ r.tau := by
    exact_mod_cast h12
  refine (sum_le_sum fun k hk => ?_).trans h12'
  have hw : (0 : ℝ) ≤ w k := by exact_mod_cast w_nonneg k hk
  have hdk := hd k hk
  have h0 : 0 ≤ |d k| * √(k ! : ℝ) := by positivity
  unfold l5
  rcases h11 k hk with ⟨hR, ht⟩ | ⟨hz, hR⟩
  · have hR' : (0 : ℝ) < r.R k := by exact_mod_cast hR
    have ht' : (r.R k : ℝ) ^ 2 * (2 * r.s + 2 * (r.s : ℝ) ^ 2) / 2
        + (r.R k : ℝ) ^ 4 * r.t4 / (6 * (11264 : ℕ)) ≤ (r.n k : ℝ) / 64 := by
      have := (Rat.cast_le (K := ℝ)).2 ht
      push_cast at this ⊢
      exact this
    have hx := exp_le_c64 ht'
    calc _ = 11264 * (|d k| * √(k ! : ℝ)) / (r.R k : ℝ) ^ k * Real.exp ((r.R k : ℝ) ^ 2 *
          (2 * r.s + 2 * (r.s : ℝ) ^ 2) / 2 + (r.R k : ℝ) ^ 4 * r.t4 / (6 * (11264 : ℕ))) := by
          push_cast; ring
      _ ≤ _ := by gcongr
  · have hz' : (w k : ℝ) = 0 := by exact_mod_cast hz
    have : |d k| * √(k ! : ℝ) = 0 := le_antisymm (hz' ▸ hdk) h0
    have e2 : ((11264 : ℕ) : ℝ) * |d k| * √(k ! : ℝ) = 0 := by rw [mul_assoc, this, mul_zero]
    rw [e2, hz']; simp

lemma R_pos (r : Row) (h : r.OK) : ∀ k ∈ range 19, (0 : ℝ) < r.R k := fun k hk => by
  rcases h.2.2.2.2.2.2.2.2.2.2.1 k hk with ⟨hR, -⟩ | ⟨-, hR⟩ <;> exact_mod_cast hR

lemma d_le {d : ℕ → ℝ} (hd : Hl4.Low d) : ∀ k ∈ range 19, |d k| * √(k ! : ℝ) ≤ w k := by
  intro k hk
  have hw : (0 : ℝ) ≤ w k := by exact_mod_cast w_nonneg k hk
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj : j ≤ 9 := by have := mem_range.1 hk; omega
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · interval_cases j
      · simpa [hd.d0] using hw
      · simpa [hd.d2] using hw
    · have h1 := hd.le j h2 (by omega)
      have h3 : (Hl4.g2 Hl4.aT 1 j : ℝ) * ((2 * j)! : ℝ) ≤ (w (2 * j) : ℝ) ^ 2 := by
        exact_mod_cast w_ok j (mem_Icc.2 ⟨h2, hj⟩)
      apply le_of_sq_le_sq _ hw
      rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h3
  · simpa [hd.odd _ ⟨j, rfl⟩] using hw

theorem p20 {ι : Type} [Fintype ι] [DecidableEq ι] (hH : Fintype.card ι = 11264)
    {d : ℕ → ℝ} (hd : Hl4.Low d) {U : Matrix ι ι ℝ} (hU : Flat U)
    (h30 : nrm (γ ι) 30 (Num.P20 d U) ≤ 1 / 2 ^ 9) : nrm (γ ι) 20 (Num.P20 d U) ≤ 39 / 2 ^ 26 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have ok : ∀ i ≤ 17, (row i).OK := fun i hi => rows_ok i (mem_range.2 (by omega))
  have key := herm_l5_lp d U hU (range 19) 20 30 (by norm_num) (by norm_num) 17
    (fun i k => (row i).R k) (fun i => 11264 * ((row i).s : ℝ) ^ 2) (fun i => (row i).th)
    (fun i => (row i).L) (fun i => (row i).t4) (fun i => (row i).tau) (fun i => 3 / 2 ^ (row i).a)
    (fun i hi => R_pos _ (ok i hi)) (fun i _ => by positivity)
    (fun i hi => by exact_mod_cast (ok i hi).2.1)
    (fun i hi => by
      have : (6 : ℝ) ≤ (row i).L := by exact_mod_cast (ok i hi).2.2.1
      linarith)
    (fun i => by exact_mod_cast tau_nonneg i)
    (fun i hi => by rw [hH]; exact level_le _ (ok i hi) d (d_le hd))
    (fun i hi => by rw [hH]; exact mass_le _ (ok i hi))
  set I30 : ℝ := ∫ y, |∑ k ∈ range 19, FrK d U 1 k y| ^ (30 : ℝ) ∂γ ι with hI
  have I0 : 0 ≤ I30 := integral_nonneg fun _ => by positivity
  have h30' : I30 ^ (1 / 30 : ℝ) ≤ 1 / 2 ^ 9 := h30
  have f1 : I30 ^ (20 / 30 : ℝ) ≤ 1 / 2 ^ 180 := by
    have : I30 ^ (20 / 30 : ℝ) = (I30 ^ (1 / 30 : ℝ)) ^ 20 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul I0]; norm_num
    rw [this]
    calc _ ≤ ((1 : ℝ) / 2 ^ 9) ^ 20 := pow_le_pow_left₀ (by positivity) h30' 20
      _ = _ := by norm_num
  have f2 : ((3 : ℝ) / 2 ^ (row 17).a) ^ (1 - 20 / 30 : ℝ) ≤ 1 / 2 ^ 243 := by
    have ha : (row 17).a = 731 := by decide
    have : (3 : ℝ) / 2 ^ 731 ≤ (1 / 2 ^ 243) ^ 3 := by
      rw [show (731 : ℕ) = 243 * 3 + 2 from rfl, pow_add, pow_mul, one_div, inv_pow]
      have : (0 : ℝ) < (2 ^ 243) ^ 3 := by positivity
      generalize ((2 : ℝ) ^ 243) ^ 3 = z at this
      rw [div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ this.ne']; norm_num
    rw [ha]
    calc _ ≤ (((1 : ℝ) / 2 ^ 243) ^ 3) ^ (1 - 20 / 30 : ℝ) :=
          Real.rpow_le_rpow (by positivity) this (by norm_num)
      _ = _ := by
          rw [show (1 - 20 / 30 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have tot : ((row 0).tau : ℝ) ^ 20 + ∑ i ∈ range 17, 3 / 2 ^ (row i).a * ((row (i + 1)).tau : ℝ) ^ 20
      + 1 / 2 ^ 180 * (1 / 2 ^ 243) ≤ (39 / 2 ^ 26 : ℝ) ^ 20 := by
    have := (Rat.cast_le (K := ℝ)).2 total_ok
    push_cast at this
    exact this
  have f3 := mul_le_mul f1 f2 (by positivity) (by positivity)
  have e20 : ∀ x : ℝ, x ^ (20 : ℝ) = x ^ 20 := fun x => by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have fin : ∫ y, |Num.P20 d U y| ^ (20 : ℝ) ∂γ ι ≤ (39 / 2 ^ 26 : ℝ) ^ 20 := by
    refine key.trans (le_trans ?_ tot)
    simp only [e20]
    linarith
  unfold nrm
  calc _ ≤ ((39 / 2 ^ 26 : ℝ) ^ 20) ^ (1 / 20 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) fin (by norm_num)
    _ = _ := by
        rw [show (1 / 20 : ℝ) = ((20 : ℕ) : ℝ)⁻¹ by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

end Moulin.Proof.Renyi.K21.Hl5
