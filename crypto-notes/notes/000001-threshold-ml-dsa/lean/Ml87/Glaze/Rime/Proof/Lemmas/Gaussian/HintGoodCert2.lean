import Ml87.Glaze.Common.Smoothing.Proof.Sound
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodAvg
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodCert
import Ml87.Glaze.Rime.Proof.Lemmas.Hybrids.Rg2D3
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodCert2`, cut to what is used here, with no constant changed.
open Common Common.Smoothing Rime.Lemmas.Hybrids Rime.Lemmas.Smoothing

open scoped BigOperators ENNReal
open Real Finset Matrix

namespace Rime.Lemmas.GaussianHints.Good
open Common (Fq)
open Common.Smoothing (Rq)
open Common.Smoothing (th dualVar)
open Rime.Lemmas.Smoothing (SJ IJ WJ)
open Common.Smoothing (theta)

theorem th_pow_le_SJ (u : ℝ) (J : Finset (Fin 256)) : th u 0 ^ 256 ≤ Smoothing.SJ (th u) J := by
  rw [Smoothing.SJ_eq_avg, ← Smoothing.prod_zero_eq]
  exact Finset.single_le_sum (f := fun x : Rq => ∏ i, th u (x i))
    (fun x _ => Finset.prod_nonneg fun i _ => th_nonneg _ _) (Smoothing.zero_mem_WJ J)

theorem tag1_sound {N : ℕ} {U : ℚ} {r : Row} {d : ℕ}
    (h : (r.okE U (256 - d) && decide (r.K < 1) && decide (1 ≤ r.val N * (1 - r.K))) = true)
    {u : ℝ} (hu : 0 < u) (huU : u ≤ U) (J : Finset (Fin 256)) (hJ : #J = 256 - d) :
    Smoothing.SJ (th u) J ≤ (r.val N : ℝ) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hE, hK⟩, hB⟩ := h
  obtain ⟨hT, hKs⟩ := K_sound hE hu huU
  have hii := Smoothing.SJ_le_ii hu hT (rho_nonneg _) J (by rw [hJ]; exact r2_ok _)
  have hK' : (r.K : ℝ) < 1 := by exact_mod_cast hK
  have hB' : (1 : ℝ) ≤ (r.val N : ℝ) * (1 - (r.K : ℝ)) := by exact_mod_cast hB
  have hS := Smoothing.one_le_SJ hu J
  have h3 : Smoothing.SJ (th u) J - 1 ≤ (r.K : ℝ) * Smoothing.SJ (th u) J :=
    hii.trans (mul_le_mul_of_nonneg_right hKs (by linarith))
  have h4 : Smoothing.SJ (th u) J * (1 - (r.K : ℝ)) ≤ (r.val N : ℝ) * (1 - (r.K : ℝ)) := by linarith
  exact le_of_mul_le_mul_right h4 (by linarith)

theorem row_sound {N : ℕ} {V U P : ℚ} {L : List Row} (hV : (0 : ℝ) < V) (huU : dualVar (V : ℝ) ≤ U)
    (hth : theta U 0 ≤ (P : ℝ)) (hW : th (U : ℝ) 0 ^ 256 ≤ (bnd N L 0 : ℝ))
    {d : ℕ} (hd : d ≤ 256) (hr : rowOK N V U P L d = true) (J : Finset (Fin 256)) (hJ : #J = 256 - d)
    (ih : 0 < d → ∀ J' : Finset (Fin 256), #J' = 256 - (d - 1) →
      Smoothing.SJ (th (dualVar (V : ℝ))) J' ≤ (bnd N L (d - 1) : ℝ)) :
    Smoothing.SJ (th (dualVar (V : ℝ))) J ≤ (bnd N L d : ℝ) := by
  have hu := dualVar_pos hV
  have hU : (0 : ℝ) < U := hu.trans_le huU
  unfold rowOK at hr
  have hbd : bnd N L d = (L.getD d default).val N := rfl
  rw [hbd]
  generalize L.getD d default = r at hr ⊢
  simp only at hr
  split_ifs at hr with t0 t1 t2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨_, hB⟩ := hr
    have hB' : ((P ^ d * bnd N L 0 : ℚ) : ℝ) ≤ (r.val N : ℝ) := Rat.cast_le.2 hB
    rw [Rat.cast_mul, Rat.cast_pow] at hB'
    refine (Smoothing.SJ_mono hu huU J).trans ((Smoothing.SJ_le_i hU J).trans (le_trans ?_ hB'))
    have h0 := (theta_pos hU 0).le
    have h1 := Smoothing.one_le_th_zero hU
    rw [show 256 - #J = d by omega]
    exact mul_le_mul (pow_le_pow_left₀ h0 hth d)
      ((pow_le_pow_right₀ h1 (by omega : #J ≤ 256)).trans hW)
      (pow_nonneg (th_nonneg _ _) _) (pow_nonneg (h0.trans hth) _)
  · exact tag1_sound hr hu huU J hJ
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hd0, hB⟩ := hr
    have hB' : ((q : ℕ) : ℝ) * (bnd N L (d - 1) : ℝ) ≤ (r.val N : ℝ) := by exact_mod_cast hB
    have hne : J ≠ univ := by
      intro h; rw [h, card_univ, Fintype.card_fin] at hJ; omega
    obtain ⟨a, ha⟩ : ∃ a, a ∉ J := by
      by_contra hc; push Not at hc; exact hne (eq_univ_iff_forall.2 hc)
    refine (Smoothing.SJ_le_iii hu J a).trans (le_trans ?_ hB')
    exact mul_le_mul_of_nonneg_left (ih hd0 _ (by rw [card_insert_of_notMem ha]; omega))
      (Nat.cast_nonneg _)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hE, hK⟩, hB⟩ := hr
    obtain ⟨hT, hKs⟩ := K_sound hE hV (le_refl _)
    have hK' : (r.K : ℝ) < 1 := by exact_mod_cast hK
    have hD := Rg2D.SJ_dual_le_ii hV hT (rho_nonneg d) J
      (by rw [show 256 - #J = d by omega]; exact r2_ok d) (hKs.trans_lt hK')
    rw [show 256 - #J = d by omega] at hD
    have hB' : ((q : ℚ) : ℝ) ^ d * (Rg2C.piInv V : ℝ) ≤ (r.val N : ℝ) * (1 - (r.K : ℝ)) := by
      have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this ⊢; exact this
    have hpi := Rg2C.piInv_le (by exact_mod_cast hV : (0 : ℚ) < V)
    have hQ : (0 : ℝ) ≤ (q : ℝ) ^ d := by positivity
    have hv0 : (0 : ℝ) ≤ (r.val N : ℝ) := by
      have : (0 : ℚ) ≤ r.val N := by unfold Row.val; positivity
      exact_mod_cast this
    have hX : (q : ℝ) ^ d / (2 * π * (V : ℝ)) ^ 128 ≤ (r.val N : ℝ) * (1 - (r.K : ℝ)) := by
      rw [div_eq_mul_one_div]
      calc (q : ℝ) ^ d * (1 / (2 * π * (V : ℝ)) ^ 128)
          ≤ (q : ℝ) ^ d * (Rg2C.piInv V : ℝ) := mul_le_mul_of_nonneg_left hpi hQ
        _ ≤ _ := by exact_mod_cast hB'
    refine hD.trans ?_
    rw [div_le_iff₀ (by linarith)]
    exact hX.trans (mul_le_mul_of_nonneg_left (by linarith) hv0)

theorem dualVar_le_of {V U : ℚ} (hV : (0 : ℝ) < V) (hU : 0 ≤ U)
    (h : (70231389093889 : ℚ) ≤ U * (4 * (3141592 / 1000000) ^ 2 * V)) : dualVar (V : ℝ) ≤ U := by
  refine dualVar_le hV hU ?_
  have := (Rat.cast_le (K := ℝ)).2 h
  push_cast at this
  have e : (4 * 3.141592 ^ 2 : ℝ) = 4 * (3141592 / 1000000) ^ 2 := by norm_num
  rw [e]; exact this

theorem block_sound {N : ℕ} {V U P0 : ℚ} {L : List Row} (h : blockOK N V U P0 L = true) :
    ∀ d ≤ 256, ∀ J : Finset (Fin 256), #J = 256 - d → Smoothing.SJ (th (dualVar (V : ℝ))) J ≤ (bnd N L d : ℝ) := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨hV, h10⟩, hP⟩, hP2⟩, hq⟩, h0⟩, hrows⟩ := h
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have h10' : (10 : ℝ) ≤ U := by exact_mod_cast h10
  have hU : (0 : ℝ) < U := by linarith
  have huU := dualVar_le_of hV' (by exact_mod_cast hU.le) hq
  have hth := theta_le_P h10 hP hP2
  generalize P0 * (1 + 1 / 1000000000) = P at hrows hth
  have hW : th (U : ℝ) 0 ^ 256 ≤ (bnd N L 0 : ℝ) := by
    have hr := hrows 0 (by norm_num)
    unfold rowOK at hr
    have e : bnd N L 0 = (L.getD 0 default).val N := rfl
    rw [e]
    generalize L.getD 0 default = r at hr h0 ⊢
    simp only [h0, if_true, if_neg (show ¬ (1 = 0) by norm_num)] at hr
    exact (th_pow_le_SJ _ univ).trans (tag1_sound hr hU le_rfl univ (by simp))
  intro d
  induction d with
  | zero =>
    intro hd J hJ
    exact row_sound hV' huU hth hW (by omega) (hrows 0 (by norm_num)) J hJ (fun h => absurd h (lt_irrefl 0))
  | succ d ih =>
    intro hd J hJ
    exact row_sound hV' huU hth hW hd (hrows (d + 1) (by omega)) J hJ
      (fun _ J' hJ' => ih (by omega) J' (by simpa using hJ'))

theorem sum_map_range (g : ℕ → ℚ) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem cert_sound (k l N : ℕ) {V1 V2 U1 U2 P1 P2 : ℚ} {L1 L2 : List Row}
    (b1 : blockOK N V1 U1 P1 L1 = true) (b2 : blockOK N V2 U2 P2 L2 = true) :
    avgB k l (th (dualVar (V1 : ℝ))) (th (dualVar (V2 : ℝ))) ≤ (total k l N L1 L2 : ℝ) := by
  have s1 := block_sound b1
  have s2 := block_sound b2
  have hv1 : (0 : ℝ) < V1 := by
    simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at b1; exact_mod_cast b1.1.1.1.1.1.1
  have hv2 : (0 : ℝ) < V2 := by
    simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at b2; exact_mod_cast b2.1.1.1.1.1.1
  have hu1 := dualVar_pos hv1
  have hu2 := dualVar_pos hv2
  unfold avgB total
  rw [sum_map_range, Rat.cast_add]
  refine add_le_add ?_ ?_
  · have a1 := (th_pow_le_SJ _ univ).trans (s1 0 (by norm_num) univ (by simp))
    have a2 := (th_pow_le_SJ _ univ).trans (s2 0 (by norm_num) univ (by simp))
    have n1 := pow_nonneg (th_nonneg (dualVar (V1 : ℝ)) 0) 256
    have n2 := pow_nonneg (th_nonneg (dualVar (V2 : ℝ)) 0) 256
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_one, pow_mul, pow_mul]
    exact sub_le_sub_right (mul_le_mul (pow_le_pow_left₀ n1 a1 l) (pow_le_pow_left₀ n2 a2 k)
      (pow_nonneg n2 k) (pow_nonneg (n1.trans a1) l)) 1
  · have key : ∀ J : Finset (Fin 256),
        0 ≤ (Smoothing.SJ (th (dualVar (V2 : ℝ))) J ^ k - 1) * (Smoothing.SJ (th (dualVar (V1 : ℝ))) J / (q : ℝ) ^ (256 - #J)) ^ l ∧
        (Smoothing.SJ (th (dualVar (V2 : ℝ))) J ^ k - 1) * (Smoothing.SJ (th (dualVar (V1 : ℝ))) J / (q : ℝ) ^ (256 - #J)) ^ l ≤
          (term k l N L1 L2 (256 - #J) : ℝ) := by
      intro J
      have hc : #J ≤ 256 := by simpa using card_le_univ J
      have e1 := s1 (256 - #J) (by omega) J (by omega)
      have e2 := s2 (256 - #J) (by omega) J (by omega)
      have o1 := Smoothing.one_le_SJ hu1 J
      have o2 := Smoothing.one_le_SJ hu2 J
      have p6 : 0 ≤ Smoothing.SJ (th (dualVar (V2 : ℝ))) J ^ k - 1 := sub_nonneg.2 (one_le_pow₀ o2)
      have hQ : (0 : ℝ) ≤ (q : ℝ) ^ (256 - #J) := pow_nonneg (Nat.cast_nonneg _) _
      have p5 : 0 ≤ Smoothing.SJ (th (dualVar (V1 : ℝ))) J / (q : ℝ) ^ (256 - #J) := div_nonneg (by linarith) hQ
      refine ⟨mul_nonneg p6 (pow_nonneg p5 l), ?_⟩
      unfold term
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_pow, Rat.cast_div, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_one]
      have q6 := sub_le_sub_right (pow_le_pow_left₀ (by linarith) e2 k) 1
      exact mul_le_mul q6 (pow_le_pow_left₀ p5 (div_le_div_of_nonneg_right e1 hQ) l)
        (pow_nonneg p5 l) (p6.trans q6)
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => (key J).1).trans ?_
    refine (sum_le_sum fun J _ => (key J).2).trans ?_
    rw [← powerset_univ, sum_powerset_apply_card (fun j => (term k l N L1 L2 (256 - j) : ℝ)), card_univ,
      Fintype.card_fin, Rat.cast_sum]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [← Nat.choose_eq_descFactorial_div_factorial, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]

end Rime.Lemmas.GaussianHints.Good
