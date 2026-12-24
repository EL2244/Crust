import Common.Smoothing.Proof.Compute
import Common.Smoothing.Proof.Image

/-! # The certificate for even cosets, down to narrow widths

The test of `Common.Smoothing` with a larger cap on the variance of the dual sum. It admits widths from 134 on. -/
namespace MoulinCores.Rate
open Common Common.Smoothing Real Finset Matrix
open scoped ENNReal

def blockOK' (U P0 : ℚ) (L : List Row) : Bool :=
  decide (10 ≤ U) && decide (U ≤ 100000000) && decide (0 ≤ P0) &&
    decide (2 * (3141593 / 1000000) * U ≤ P0 ^ 2) &&
    (List.range 257).all (rowOK U (P0 * (1 + 1 / 1000000000)) L)

theorem th_pow_le' {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 100000000) {j : ℕ} (hj : j ≤ 256) :
    th u 0 ^ j ≤ (Wq : ℝ) := by
  have h1 := one_le_th_zero hu
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h60 : 60 ≤ dualVar u := by
    unfold dualVar
    rw [le_div_iff₀ (by positivity)]
    have : π ^ 2 ≤ 10 := by nlinarith
    have h3 : π ^ 2 * u ≤ 10 * 100000000 := by gcongr
    have : ((q : ℕ) : ℝ) ^ 2 = 70231389093889 := by norm_num [q]
    rw [this]; linarith
  have h2 : th u 0 ≤ 1 + 1 / 2 ^ 1000 := by
    rw [th_zero hu]; have := eps_le_1000 h60; exact add_le_add_right this 1
  have h3 : (((1 + 1 / 2 ^ 1000 : ℚ) ^ 256 : ℚ) : ℝ) ≤ (Wq : ℝ) := Rat.cast_le.2 pow_W
  rw [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3
  calc th u 0 ^ j ≤ th u 0 ^ 256 := pow_le_pow_right₀ h1 hj
    _ ≤ (1 + 1 / 2 ^ 1000) ^ 256 := pow_le_pow_left₀ (by linarith) h2 _
    _ ≤ _ := h3


theorem row_sound' {U P : ℚ} {L : List Row} (hU : (0 : ℝ) < U) (h2 : (U : ℝ) ≤ 100000000)
    (hth : theta U 0 ≤ (P : ℝ)) {d : ℕ} (hd : d ≤ 256) (hr : rowOK U P L d = true)
    (J : Finset (Fin 256)) (hJ : #J = 256 - d)
    (ih : 0 < d → ∀ J' : Finset (Fin 256), #J' = 256 - (d - 1) → SJ (th U) J' ≤ (bnd L (d - 1) : ℝ)) :
    SJ (th U) J ≤ (bnd L d : ℝ) := by
  unfold rowOK at hr
  unfold bnd
  generalize L.getD d default = r at hr ⊢
  simp only at hr
  split_ifs at hr with t0 t1
  · have hr' : ((P ^ d * Wq : ℚ) : ℝ) ≤ (r.val : ℝ) := Rat.cast_le.2 (of_decide_eq_true hr)
    rw [Rat.cast_mul, Rat.cast_pow] at hr'
    refine (SJ_le_i hU J).trans (le_trans ?_ hr')
    have h0 := (theta_pos hU 0).le
    rw [show 256 - #J = d by omega]
    exact mul_le_mul (pow_le_pow_left₀ h0 hth d) (th_pow_le' hU h2 (by omega))
      (pow_nonneg (th_nonneg _ _) _) (pow_nonneg (h0.trans hth) _)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨ha, hT⟩, hf⟩, hK⟩, hB⟩ := hr
    have hT' : (1 : ℝ) ≤ r.T := by exact_mod_cast hT
    have ha' : (r.r2 : ℝ) ^ 256 ≤ (q : ℝ) ^ (2 * #J) := by rw [hJ]; exact_mod_cast ha
    have hii := SJ_le_ii hU hT' (Nat.cast_nonneg r.r2) J ha'
    have hK' : (r.K U : ℝ) < 1 := by exact_mod_cast hK
    have hB' : (1 : ℝ) ≤ (r.val : ℝ) * (1 - (r.K U : ℝ)) := by exact_mod_cast hB
    have hS := one_le_SJ hU J
    have hy : (r.r2 : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * U) = r.n + (r.f U : ℝ) := by
      unfold Row.f; push_cast; ring
    have hL : (0 : ℝ) < (expLB r.n (r.f U) : ℝ) := by exact_mod_cast expLB_pos r.n hf
    have hKle : (r.T : ℝ) ^ 128 * exp (-((r.r2 : ℝ) * (1 - 1 / (r.T : ℝ)) / (2 * U))) ≤ (r.K U : ℝ) := by
      rw [hy, Real.exp_neg, ← div_eq_mul_inv]
      unfold Row.K
      rw [Rat.cast_div, Rat.cast_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg (by linarith) _) hL (expLB_le r.n hf)
    have h3 : SJ (th U) J - 1 ≤ (r.K U : ℝ) * SJ (th U) J :=
      hii.trans (mul_le_mul_of_nonneg_right hKle (by linarith))
    have h4 : SJ (th U) J * (1 - (r.K U : ℝ)) ≤ (r.val : ℝ) * (1 - (r.K U : ℝ)) := by linarith
    exact le_of_mul_le_mul_right h4 (by linarith)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hd0, hB⟩ := hr
    have hB' : ((q : ℕ) : ℝ) * (bnd L (d - 1) : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hB
    have hne : J ≠ univ := by
      intro h; rw [h, card_univ, Fintype.card_fin] at hJ; omega
    obtain ⟨a, ha⟩ : ∃ a, a ∉ J := by
      by_contra hc; push Not at hc; exact hne (eq_univ_iff_forall.2 hc)
    refine (SJ_le_iii hU J a).trans (le_trans ?_ hB')
    exact mul_le_mul_of_nonneg_left (ih hd0 _ (by rw [card_insert_of_notMem ha]; omega))
      (Nat.cast_nonneg _)

theorem block_sound' {U P0 : ℚ} {L : List Row} (h : blockOK' U P0 L = true) :
    ∀ d ≤ 256, ∀ J : Finset (Fin 256), #J = 256 - d → SJ (th U) J ≤ (bnd L d : ℝ) := by
  simp only [blockOK', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h10, h2⟩, hP⟩, hP2⟩, hrows⟩ := h
  have h10' : (10 : ℝ) ≤ U := by exact_mod_cast h10
  have h2' : (U : ℝ) ≤ 100000000 := by exact_mod_cast h2
  have hU : (0 : ℝ) < U := by linarith
  have hth := theta_le_P h10 hP hP2
  generalize P0 * (1 + 1 / 1000000000) = P at hrows hth
  intro d
  induction d with
  | zero =>
    intro hd J hJ
    have hr := hrows 0 (by norm_num)
    exact row_sound' hU h2' hth (by omega) hr J hJ (fun h => absurd h (lt_irrefl 0))
  | succ d ih =>
    intro hd J hJ
    have hr := hrows (d + 1) (by omega)
    exact row_sound' hU h2' hth hd hr J hJ (fun _ J' hJ' => ih (by omega) J' (by simpa using hJ'))


/-- Soundness of the certificate. -/
theorem cert_sound' {u1 u2 : ℝ} {U1 U2 P1 P2 : ℚ} {L1 L2 : List Row} (hu1 : 0 < u1) (hu2 : 0 < u2)
    (h1 : u1 ≤ U1) (h2 : u2 ≤ U2) (b1 : blockOK' U1 P1 L1 = true) (b2 : blockOK' U2 P2 L2 = true) :
    avgBound (th u1) (th u2) ≤ (total L1 L2 : ℝ) := by
  have s1 := block_sound' b1
  have s2 := block_sound' b2
  simp only [blockOK', Bool.and_eq_true, decide_eq_true_eq] at b1 b2
  have c1 : u1 ≤ 100000000 := h1.trans (by exact_mod_cast b1.1.1.1.2)
  have c2 : u2 ≤ 100000000 := h2.trans (by exact_mod_cast b2.1.1.1.2)
  unfold avgBound total
  rw [sum_map_range, Rat.cast_add]
  refine add_le_add ?_ ?_
  · have a1 := th_pow_le' hu1 c1 (le_refl 256)
    have a2 := th_pow_le' hu2 c2 (le_refl 256)
    have n1 := pow_nonneg (th_nonneg u1 0) 256
    have n2 := pow_nonneg (th_nonneg u2 0) 256
    rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_one, show 1280 = 256 * 5 from rfl,
      show 1536 = 256 * 6 from rfl, pow_mul, pow_mul, show 11 = 5 + 6 from rfl, pow_add]
    exact sub_le_sub_right (mul_le_mul (pow_le_pow_left₀ n1 a1 5) (pow_le_pow_left₀ n2 a2 6)
      (pow_nonneg n2 6) (pow_nonneg (n1.trans a1) 5)) 1
  · have key : ∀ J : Finset (Fin 256),
        0 ≤ (SJ (th u2) J ^ 6 - 1) * (SJ (th u1) J / (q : ℝ) ^ (256 - #J)) ^ 5 ∧
        (SJ (th u2) J ^ 6 - 1) * (SJ (th u1) J / (q : ℝ) ^ (256 - #J)) ^ 5 ≤
          (term L1 L2 (256 - #J) : ℝ) := by
      intro J
      have hc : #J ≤ 256 := by simpa using card_le_univ J
      have e1 := (SJ_mono hu1 h1 J).trans (s1 (256 - #J) (by omega) J (by omega))
      have e2 := (SJ_mono hu2 h2 J).trans (s2 (256 - #J) (by omega) J (by omega))
      have o1 := one_le_SJ hu1 J
      have o2 := one_le_SJ hu2 J
      have p6 : 0 ≤ SJ (th u2) J ^ 6 - 1 := sub_nonneg.2 (one_le_pow₀ o2)
      have hQ : (0 : ℝ) ≤ (q : ℝ) ^ (256 - #J) := pow_nonneg (Nat.cast_nonneg _) _
      have p5 : 0 ≤ SJ (th u1) J / (q : ℝ) ^ (256 - #J) := div_nonneg (by linarith) hQ
      refine ⟨mul_nonneg p6 (pow_nonneg p5 5), ?_⟩
      unfold term
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_pow, Rat.cast_div, Rat.cast_pow,
        Rat.cast_natCast, Rat.cast_one]
      have q6 := sub_le_sub_right (pow_le_pow_left₀ (by linarith) e2 6) 1
      exact mul_le_mul q6 (pow_le_pow_left₀ p5 (div_le_div_of_nonneg_right e1 hQ) 5)
        (pow_nonneg p5 5) (p6.trans q6)
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => (key J).1).trans ?_
    refine (sum_le_sum fun J _ => (key J).2).trans ?_
    rw [← powerset_univ, sum_powerset_apply_card (fun j => (term L1 L2 (256 - j) : ℝ)), card_univ,
      Fintype.card_fin, Rat.cast_sum]
    refine le_of_eq (sum_congr rfl fun j _ => ?_)
    rw [← Nat.choose_eq_descFactorial_div_factorial, nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast]


theorem finish' {v1 v2 : ℝ} {U1 U2 P1 P2 : ℚ} {L1 L2 : List Row} {k : ℕ} (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : dualVar v1 ≤ U1) (h2 : dualVar v2 ≤ U2) (b1 : blockOK' U1 P1 L1 = true)
    (b2 : blockOK' U2 P2 L2 = true) (ht : total L1 L2 ≤ 1 / 2 ^ k) :
    avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ k := by
  refine (cert_sound' (dualVar_pos hv1) (dualVar_pos hv2) h1 h2 b1 b2).trans ?_
  have := (Rat.cast_le (K := ℝ)).2 ht
  rwa [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at this


/-- The rows for the variance `v`, with the bound `U` on the dual variance and `P` on `√(2π U)`, checked and passed on. -/
def rowsFor' (v : ℚ) (k : List Row → Bool) : Bool :=
  force (max 10000 (70231389093889000 / (4 * (3141592 / 1000000) ^ 2 * v)).ceil.toNat) fun u =>
  force (rootBelow 2 (2 * 3141593000 * u) 40 0 + 1) fun p =>
  decide (70231389093889 ≤ (u / 1000 : ℚ) * (4 * (3141592 / 1000000) ^ 2 * v)) &&
    build (u / 1000) (p / 1000000 * (1 + 1 / 1000000000)) 257 0 default [] fun L =>
      blockOK' (u / 1000) (p / 1000000) L && k L
/-- The test that the mean of the error term at the variances `v1` and `v2` is at most `2^-k`. -/
def certified' (v1 v2 : ℚ) (k : ℕ) : Bool :=
  rowsFor' v1 fun L1 => rowsFor' v2 fun L2 => decide (total L1 L2 ≤ 1 / 2 ^ k)


theorem rowsFor_sound' {v : ℚ} {k : List Row → Bool} (hv : 0 < v) (h : rowsFor' v k = true) :
    ∃ (U P : ℚ) (L : List Row), dualVar v ≤ U ∧ blockOK' U P L = true ∧ k L = true := by
  simp only [rowsFor', force_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨L, hL⟩ := build_sound h.2
  rw [Bool.and_eq_true] at hL
  have key : ∀ U : ℚ, 70231389093889 ≤ U * (4 * (3141592 / 1000000) ^ 2 * v) →
      (70231389093889 : ℝ) ≤ U * (4 * 3.141592 ^ 2 * v) := fun U h => by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    rwa [show (3.141592 : ℝ) = 3141592 / 1000000 by norm_num]
  exact ⟨_, _, L, dualVar_le (by exact_mod_cast hv) (by positivity) (key _ h.1), hL⟩

theorem certified_sound' {v1 v2 : ℚ} {k : ℕ} (h1 : 0 < v1) (h2 : 0 < v2) (h : certified' v1 v2 k = true) :
    avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ k := by
  obtain ⟨U1, P1, L1, a1, b1, h⟩ := rowsFor_sound' h1 h
  obtain ⟨U2, P2, L2, a2, b2, h⟩ := rowsFor_sound' h2 h
  exact finish' (by exact_mod_cast h1) (by exact_mod_cast h2) a1 a2 b1 b2 (of_decide_eq_true h)


/-- A computed certificate at the exponent `a + b` proves `Mostly`. -/
theorem mostly_of_certified' {s1 s2 : ℚ} {a b : ℕ} (h1 : 0 < s1) (h2 : 0 < s2)
    (h : certified' (s1 ^ 2) (s2 ^ 2) (a + b) = true) : Mostly s1 s2 a b := by
  have r1 : (0 : ℝ) < s1 := by exact_mod_cast h1
  have r2 : (0 : ℝ) < s2 := by exact_mod_cast h2
  have hm := certified_sound' (pow_pos h1 2) (pow_pos h2 2) h
  rw [Rat.cast_pow, Rat.cast_pow] at hm
  refine (markov_unif (fun A => epsA A (s1 ^ 2) (s2 ^ 2)) (fun A => epsA_nonneg A (by positivity) (by positivity)) _
    (a := 1 / 2 ^ a) (b := 1 / 2 ^ b) (by positivity) (fun A hA => even_of_eps r1 r2 hA)
    (((mean_eps_le (by positivity)).trans hm).trans_eq ?_)).trans_eq (ofReal_half_pow a)
  rw [div_mul_div_comm, one_mul, pow_add]


end MoulinCores.Rate
