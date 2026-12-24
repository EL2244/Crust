import Moulin.Proof.Renyi.AdStepT

open MeasureTheory ProbabilityTheory Matrix Finset Set
open scoped NNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad.StepP

namespace RhoP

lemma geom_Icc {X : ℝ} (hX : X ≠ 1) (a : ℕ) :
    ∀ N : ℕ, a ≤ N + 1 → ∑ n ∈ Icc a N, X ^ n + X ^ (N + 1) / (1 - X) = X ^ a / (1 - X) := by
  have h1 : (1 - X) ≠ 0 := sub_ne_zero.2 (Ne.symm hX)
  intro N
  induction N with
  | zero =>
    intro ha
    interval_cases a
    · simp; field_simp; ring
    · simp
  | succ N ih =>
    intro ha
    rcases Nat.lt_or_ge (N + 1) a with h | h
    · have : a = N + 2 := by omega
      subst this
      simp [Finset.Icc_eq_empty (by omega : ¬ (N + 2 ≤ N + 1))]
    · rw [Finset.sum_Icc_succ_top h, ← ih h]
      field_simp
      ring

lemma sum_le_geom {X : ℝ} (h0 : 0 ≤ X) (h1 : X < 1) (N : ℕ) :
    ∑ n ∈ Icc 1 N, X ^ n ≤ X / (1 - X) := by
  have := geom_Icc (ne_of_lt h1) 1 N (by omega)
  rw [pow_one] at this
  have : 0 ≤ X ^ (N + 1) / (1 - X) := div_nonneg (pow_nonneg h0 _) (by linarith)
  linarith

lemma tail_mono {X Y : ℝ} (h0 : 0 ≤ X) (hXY : X ≤ Y) (hY : Y < 1) (k : ℕ) :
    X ^ k / (1 - X) ≤ Y ^ k / (1 - Y) :=
  div_le_div₀ (pow_nonneg (h0.trans hXY) _) (pow_le_pow_left₀ h0 hXY k) (by linarith) (by linarith)

lemma sqdiv_mono {m c : ℝ} (h0 : 0 ≤ m) (hmc : m ≤ c) (hc : c < 1) :
    m ^ 2 / (1 - m) ≤ c ^ 2 / (1 - c) :=
  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h0 hmc 2) (by linarith) (by linarith)

lemma scalar {g S t1 Smax K : ℝ} {N : ℕ} (hN : 1 ≤ N) (hg : 0 < g) (ht : t1 ≤ Smax)
    (hc : g * Real.exp Smax < 1) (hK : 0 ≤ K) :
    g * Real.exp S + min (g * Real.exp S) (g * Real.exp Smax) ^ 2 /
        (1 - min (g * Real.exp S) (g * Real.exp Smax)) ≤
      ∑ n ∈ Icc 1 N, (g * Real.exp S) ^ n + (g * Real.exp t1) ^ (N + 1) / (1 - g * Real.exp t1) +
        (g * Real.exp Smax) ^ 2 / (1 - g * Real.exp Smax) * Real.exp (K * (S - t1)) := by
  set X := g * Real.exp S with hXd
  set c := g * Real.exp Smax with hcd
  set r := g * Real.exp t1 with hrd
  have hX0 : 0 < X := by positivity
  have hr0 : 0 < r := by positivity
  have hrc : r ≤ c := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ht) hg.le
  have hr1 : r < 1 := hrc.trans_lt hc
  have hc0 : 0 < c := by positivity
  have hsplit : ∑ n ∈ Icc 1 N, X ^ n = X + ∑ n ∈ Icc 2 N, X ^ n := by
    rw [← Finset.sum_Ioc_add_eq_sum_Icc hN, pow_one, add_comm]
    congr 1
  have hs2 : 0 ≤ ∑ n ∈ Icc 2 N, X ^ n := sum_nonneg fun n _ => pow_nonneg hX0.le n
  have hT : 0 ≤ c ^ 2 / (1 - c) * Real.exp (K * (S - t1)) := by
    have : 0 ≤ c ^ 2 / (1 - c) := div_nonneg (sq_nonneg _) (by linarith)
    positivity
  have hR : 0 ≤ r ^ (N + 1) / (1 - r) := div_nonneg (pow_nonneg hr0.le _) (by linarith)
  rw [hsplit]
  rcases le_or_gt S t1 with hS | hS
  · have hXr : X ≤ r := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hS) hg.le
    have hXc : X ≤ c := hXr.trans hrc
    rw [min_eq_left hXc]
    have hg1 := geom_Icc (ne_of_lt (hXr.trans_lt hr1)) 2 N (by omega)
    have ht1 := tail_mono hX0.le hXr hr1 (N + 1)
    linarith
  · have hm0 : 0 ≤ min X c := le_min hX0.le hc0.le
    have hm := sqdiv_mono hm0 (min_le_right X c) hc
    have he : 1 ≤ Real.exp (K * (S - t1)) := Real.one_le_exp (mul_nonneg hK (by linarith))
    have : c ^ 2 / (1 - c) ≤ c ^ 2 / (1 - c) * Real.exp (K * (S - t1)) :=
      le_mul_of_one_le_right (div_nonneg (sq_nonneg _) (by linarith)) he
    linarith

end RhoP

open Moulin.Proof.Renyi.Ad.StepP.RhoP

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type}
  {Y : Layout ι J}

noncomputable def Phr (g s r' C1 K : ℝ) (N : ℕ) (u : ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ n ∈ Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) * wl ((n : ℝ) • u) y +
    r' ^ (N + 1) / (1 - r') + C1 * wl (K • u) y

lemma tame_Phr (g s r' C1 K : ℝ) (N : ℕ) (u : ι → ℝ) : Tame (Phr g s r' C1 K N u) :=
  ((Tame.sum _ fun n _ => (tame_wl _).const_mul _).add (Tame.const _)).add ((tame_wl _).const_mul _)

theorem Att.rho_test {A : Acts Y V} {ρ Smax gb cb bb κ Aρ : ℝ} {j : J} {b : V}
    (h : Att A ρ Smax gb cb bb κ Aρ j b) {N : ℕ} (hN : 1 ≤ N) {k1 kK q q2 r : ℝ}
    (hk1 : 0 < k1) (hk1κ : k1 ≤ κ) (hkK : 0 < kK)
    (hq : A.g j b * Real.exp (((N : ℝ) - 1) * bb ^ 2 / 2) ≤ q) (hq1 : q < 1)
    (hq2 : A.g j b * Real.exp (bb ^ 2 * (((N : ℝ) - 1) + N * Aρ) / 2) ≤ q2) (hq21 : q2 < 1)
    (hr : A.g j b * Real.exp (k1 * bb) ≤ r) (hr1 : r < 1) :
    ∃ Φ, Test Y j Φ (q / (1 - q) + r ^ (N + 1) / (1 - r) +
        cb ^ 2 / (1 - cb) * Real.exp (-(k1 * kK) + kK ^ 2 / 2))
      (q2 / (1 - q2) + r ^ (N + 1) / (1 - r) +
        cb ^ 2 / (1 - cb) * Real.exp (-(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2)) ∧
      ∀ x, aI ρ A j b x + min (aI ρ A j b x) (A.g j b * Real.exp Smax) ^ 2 /
        (1 - min (aI ρ A j b x) (A.g j b * Real.exp Smax)) ≤ Ad.sm ρ Φ x := by
  set g := A.g j b with hgd
  set u := A.vt ρ j b with hud
  set s := ρ ^ 2 * sq u with hsd
  set c := g * Real.exp Smax with hcd
  set t1 := k1 * bb with ht1d
  set K := kK / bb with hKd
  set r' := g * Real.exp t1 with hr'd
  set C1 := c ^ 2 / (1 - c) * Real.exp (-(K * t1) + K * (K - 1) * s / 2) with hC1d
  have hg := h.g_pos
  have hbb := h.bb_pos
  have hρ := h.ρ_pos
  have h1 := h.ρsq_lt
  have hc1 : c < 1 := h.c_le.trans_lt h.cb_lt
  have hc0 : 0 < c := by positivity
  have hcb : c ≤ cb := h.c_le
  have hcb1 : cb < 1 := h.cb_lt
  have ht : t1 ≤ Smax := (mul_le_mul_of_nonneg_right hk1κ hbb.le).trans h.κ_le
  have hK : 0 < K := by positivity
  have hKt : K * t1 = k1 * kK := by rw [hKd, ht1d]; field_simp
  have hs0 : 0 ≤ s := by rw [hsd]; exact mul_nonneg (sq_nonneg _) (sq_nonneg' _)
  have hs : s ≤ bb ^ 2 := h.s_le
  have hu0 : 0 ≤ sq u := sq_nonneg' _
  have hu : sq u ≤ Aρ * bb ^ 2 := h.u_le
  have hr'0 : 0 < r' := by positivity
  have hr'r : r' ≤ r := hr
  have hr'1 : r' < 1 := hr'r.trans_lt hr1
  have hC10 : 0 < C1 := by
    have : 0 < c ^ 2 / (1 - c) := div_pos (by positivity) (by linarith)
    positivity
  have hsupp := h.supp
  have coef_le : ∀ n ∈ Finset.Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) ≤ q ^ n := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have e : g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) = (g * Real.exp (((n : ℝ) - 1) * s / 2)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [e]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hq) n
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hg.le
    have : ((n : ℝ) - 1) * s ≤ ((N : ℝ) - 1) * bb ^ 2 :=
      mul_le_mul (by linarith) hs hs0 (by linarith)
    linarith
  have coef2_le : ∀ n ∈ Finset.Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
      Real.exp ((n : ℝ) ^ 2 * sq u / 2) ≤ q2 ^ n := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have e : g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) * Real.exp ((n : ℝ) ^ 2 * sq u / 2) =
        (g * Real.exp ((((n : ℝ) - 1) * s + n * sq u) / 2)) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [e]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ hq2) n
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hg.le
    have a1 : ((n : ℝ) - 1) * s ≤ ((N : ℝ) - 1) * bb ^ 2 :=
      mul_le_mul (by linarith) hs hs0 (by linarith)
    have a2 : (n : ℝ) * sq u ≤ N * (Aρ * bb ^ 2) :=
      mul_le_mul hnN' hu hu0 (by linarith)
    have : ((n : ℝ) - 1) * s + n * sq u ≤ bb ^ 2 * (((N : ℝ) - 1) + N * Aρ) := by nlinarith
    linarith
  have hC1le : C1 ≤ cb ^ 2 / (1 - cb) * Real.exp (-(k1 * kK) + kK ^ 2 / 2) := by
    refine mul_le_mul (sqdiv_mono hc0.le hcb hcb1) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (div_nonneg (sq_nonneg _) (by linarith))
    rw [hKt]
    have : K * (K - 1) * s ≤ K ^ 2 * bb ^ 2 := by
      have a1 : K * (K - 1) * s ≤ K ^ 2 * s := by nlinarith [mul_nonneg hK.le hs0]
      have a2 : K ^ 2 * s ≤ K ^ 2 * bb ^ 2 := mul_le_mul_of_nonneg_left hs (sq_nonneg K)
      linarith
    have e : K ^ 2 * bb ^ 2 = kK ^ 2 := by rw [hKd]; field_simp
    linarith
  have hC1le2 : C1 * Real.exp (K ^ 2 * sq u / 2) ≤
      cb ^ 2 / (1 - cb) * Real.exp (-(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2) := by
    have e1 : Real.exp (-(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2) =
        Real.exp (-(k1 * kK) + kK ^ 2 / 2) * Real.exp (kK ^ 2 * Aρ / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, ← mul_assoc]
    refine mul_le_mul hC1le (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have : K ^ 2 * sq u ≤ K ^ 2 * (Aρ * bb ^ 2) := mul_le_mul_of_nonneg_left hu (sq_nonneg K)
    have e : K ^ 2 * (Aρ * bb ^ 2) = kK ^ 2 * Aρ := by rw [hKd]; field_simp
    linarith
  refine ⟨Phr g s r' C1 K N u, ⟨tame_Phr _ _ _ _ _ _ _, fun y => ?_, fun y y' hyy => ?_, ?_, ?_, ?_⟩,
    fun x => ?_⟩
  ·
    unfold Phr
    have : 0 ≤ r' ^ (N + 1) / (1 - r') := div_nonneg (pow_nonneg hr'0.le _) (by linarith)
    have : 0 ≤ C1 * wl (K • u) y := mul_nonneg hC10.le (wl_pos_fn _ _).le
    have : 0 ≤ ∑ n ∈ Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) * wl ((n : ℝ) • u) y :=
      sum_nonneg fun n _ => mul_nonneg (by positivity) (wl_pos_fn _ _).le
    linarith
  ·
    unfold Phr
    rw [Upd.dep_wl (supp_smul hsupp K) y y' hyy]
    congr 2
    exact sum_congr rfl fun n _ => by rw [Upd.dep_wl (supp_smul hsupp (n : ℝ)) y y' hyy]
  ·
    have i1 : ∀ n ∈ Finset.Icc 1 N, Integrable (fun y => g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
        wl ((n : ℝ) • u) y) (γ ι) := fun n _ => ((tame_wl _).const_mul _).integrable
    have iS : Integrable (fun y => ∑ n ∈ Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
        wl ((n : ℝ) • u) y) (γ ι) := integrable_finsetSum _ i1
    have iS2 : Integrable (fun y => ∑ n ∈ Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
        wl ((n : ℝ) • u) y + r' ^ (N + 1) / (1 - r')) (γ ι) := iS.add (integrable_const _)
    have iK : Integrable (fun y => C1 * wl (K • u) y) (γ ι) := ((tame_wl _).const_mul _).integrable
    have e : ∫ y, Phr g s r' C1 K N u y ∂(γ ι) =
        ∑ n ∈ Icc 1 N, g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) + r' ^ (N + 1) / (1 - r') + C1 := by
      unfold Phr
      rw [integral_add iS2 iK, integral_add iS (integrable_const _), integral_finsetSum _ i1,
        integral_const_mul, int_wl]
      simp only [integral_const_mul, int_wl, mul_one, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    rw [e]
    have a1 := (sum_le_sum coef_le).trans (sum_le_geom (X := q) ?_ hq1 N)
    · have a2 := tail_mono hr'0.le hr'r hr1 (N + 1)
      linarith
    · exact le_trans (by positivity) hq
  ·
    have : 0 ≤ q2 := le_trans (by positivity) hq2
    have : 0 ≤ q2 / (1 - q2) := div_nonneg this (by linarith)
    have : 0 ≤ r ^ (N + 1) / (1 - r) := div_nonneg (pow_nonneg (hr'0.le.trans hr'r) _) (by linarith)
    have : 0 ≤ cb ^ 2 / (1 - cb) * Real.exp (-(k1 * kK) + kK ^ 2 * (1 + Aρ) / 2) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (Real.exp_pos _).le
    linarith
  ·
    have hNe : (Finset.Icc 1 N).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hN⟩⟩
    set an : ℕ → ℝ := fun n => g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
      Real.exp ((n : ℝ) ^ 2 * sq u / 2) with hand
    have an_pos : ∀ n ∈ Finset.Icc 1 N, 0 < an n := fun n _ => by simp only [hand]; positivity
    have l2n : ∀ n ∈ Finset.Icc 1 N, ∫ y, (g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
        wl ((n : ℝ) • u) y) ^ 2 ∂(γ ι) ≤ an n ^ 2 := fun n _ => by
      have pt : ∀ y, (g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) * wl ((n : ℝ) • u) y) ^ 2 =
          (g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2)) ^ 2 * wl ((n : ℝ) • u) y ^ 2 :=
        fun y => by ring
      simp_rw [pt]
      rw [integral_const_mul, int_wl_sq, Clip.sq_smul]
      apply le_of_eq
      simp only [hand, mul_pow]
      rw [← Real.exp_nat_mul (x := (n : ℝ) ^ 2 * sq u / 2) 2]
      push_cast; ring_nf
    have L1 := l2_sum (Finset.Icc 1 N) (fun n _ => (tame_wl ((n : ℝ) • u)).const_mul
      (g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2))) an_pos l2n
    have hAn : 0 < ∑ n ∈ Icc 1 N, an n := sum_pos an_pos hNe
    have hC0 : 0 < r' ^ (N + 1) / (1 - r') := div_pos (pow_pos hr'0 _) (by linarith)
    have L2 := l2_add (Tame.sum (Finset.Icc 1 N) fun (n : ℕ) _ => (tame_wl ((n : ℝ) • u)).const_mul
      (g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2))) (Tame.const (r' ^ (N + 1) / (1 - r')))
      hAn hC0 L1 (by simp)
    have hKK : 0 < C1 * Real.exp (K ^ 2 * sq u / 2) := by positivity
    have l2K : ∫ y, (C1 * wl (K • u) y) ^ 2 ∂(γ ι) ≤ (C1 * Real.exp (K ^ 2 * sq u / 2)) ^ 2 := by
      have pt : ∀ y, (C1 * wl (K • u) y) ^ 2 = C1 ^ 2 * wl (K • u) y ^ 2 := fun y => by ring
      simp_rw [pt]
      have e : (C1 * Real.exp (K ^ 2 * sq u / 2)) ^ 2 = C1 ^ 2 * Real.exp (K ^ 2 * sq u) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      rw [integral_const_mul, int_wl_sq, Clip.sq_smul, e]
    have L3 := l2_add ((Tame.sum (Finset.Icc 1 N) fun (n : ℕ) _ => (tame_wl ((n : ℝ) • u)).const_mul
      (g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2))).add (Tame.const (r' ^ (N + 1) / (1 - r'))))
      ((tame_wl (K • u)).const_mul C1) (add_pos hAn hC0) hKK L2 l2K
    refine le_trans (le_of_eq ?_) (L3.trans ?_)
    · rfl
    · have hsum : ∑ n ∈ Icc 1 N, an n ≤ q2 / (1 - q2) :=
        (sum_le_sum coef2_le).trans (sum_le_geom (le_trans (by positivity) hq2) hq21 N)
      have a2 := tail_mono hr'0.le hr'r hr1 (N + 1)
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      linarith
  ·
    have e1 : aI ρ A j b x = g * Real.exp (A.S ρ j b x) := rfl
    rw [e1]
    have sc := StepP.RhoP.scalar (S := A.S ρ j b x) (K := K) hN hg ht hc1 hK.le
    refine sc.trans (le_of_eq ?_)
    unfold Phr
    have tn : ∀ n ∈ Finset.Icc 1 N, Tame fun y => g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
        wl ((n : ℝ) • u) y := fun n _ => (tame_wl _).const_mul _
    rw [sm_add ((Tame.sum _ tn).add (Tame.const _)) ((tame_wl _).const_mul _),
      sm_add (Tame.sum _ tn) (Tame.const _), sm_sum _ tn, sm_const, sm_const_mul]
    have hn : ∀ n ∈ Finset.Icc 1 N, Ad.sm ρ (fun y => g ^ n * Real.exp ((n : ℝ) * ((n : ℝ) - 1) * s / 2) *
        wl ((n : ℝ) • u) y) x = (g * Real.exp (A.S ρ j b x)) ^ n := fun n _ => by
      rw [sm_const_mul, mul_assoc, ← exp_kS A hρ h1 j b (n : ℝ) x, mul_pow, ← Real.exp_nat_mul]
    rw [sum_congr rfl hn]
    have ek := exp_kS A hρ h1 j b K x
    rw [← hud, ← hsd] at ek
    have hK1 : C1 * Ad.sm ρ (wl (K • u)) x = c ^ 2 / (1 - c) * Real.exp (K * (A.S ρ j b x - t1)) := by
      calc C1 * Ad.sm ρ (wl (K • u)) x
          = c ^ 2 / (1 - c) * Real.exp (-(K * t1)) *
              (Real.exp (K * (K - 1) * s / 2) * Ad.sm ρ (wl (K • u)) x) := by
            rw [hC1d, Real.exp_add]; ring
        _ = c ^ 2 / (1 - c) * Real.exp (K * (A.S ρ j b x - t1)) := by
            rw [← ek, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hK1]

end

end Moulin.Proof.Renyi.Ad.StepP
