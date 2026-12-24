import Whiteout.Proof.Smoothing.Ideals
/-! # Certificates for the mean of the dual sum -/

namespace Whiteout.Smoothing
open Real Finset Matrix

structure Row where
  tag : ℕ
  m : ℕ
  ep : ℕ
  r2 : ℕ
  tn : ℕ
  n : ℕ
instance : Inhabited Row := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩
def Row.val (r : Row) : ℚ := 1 + (r.m : ℚ) * 2 ^ r.ep / 2 ^ 1300
def Wq : ℚ := 1 + 1 / 2 ^ 900
def bnd (L : List Row) (d : ℕ) : ℚ := (L.getD d default).val

def expLB (n : ℕ) (f : ℚ) : ℚ :=
  (27182818283 / 10000000000) ^ n * (1 + f + f ^ 2 / 2 + f ^ 3 / 6 + f ^ 4 / 24)
def Row.T (r : Row) : ℚ := (r.tn : ℚ) / 65536
def Row.f (r : Row) (U : ℚ) : ℚ := (r.r2 : ℚ) * (1 - 1 / r.T) / (2 * U) - r.n
def Row.K (r : Row) (U : ℚ) : ℚ := r.T ^ 128 / expLB r.n (r.f U)

def rowOK (U P : ℚ) (L : List Row) (d : ℕ) : Bool :=
  let r := L.getD d default
  if r.tag = 0 then decide (P ^ d * Wq ≤ r.val)
  else if r.tag = 1 then
    decide (r.r2 ^ 256 ≤ Base.Negacyclic.Q ^ (2 * (256 - d))) && decide (1 ≤ r.T) && decide (0 ≤ r.f U) &&
      decide (r.K U < 1) && decide (1 ≤ r.val * (1 - r.K U))
  else decide (0 < d) && decide ((Base.Negacyclic.Q : ℚ) * bnd L (d - 1) ≤ r.val)

def blockOK (U P0 : ℚ) (L : List Row) : Bool :=
  decide (10 ≤ U) && decide (U ≤ 2000000) && decide (0 ≤ P0) &&
    decide (2 * (3141593 / 1000000) * U ≤ P0 ^ 2) &&
    (List.range 257).all (rowOK U (P0 * (1 + 1 / 1000000000)) L)
def term (L1 L2 : List Row) (d : ℕ) : ℚ := (bnd L2 d ^ 6 - 1) * (bnd L1 d / (Base.Negacyclic.Q : ℚ) ^ d) ^ 5

def total (L1 L2 : List Row) : ℚ :=
  (Wq ^ 11 - 1) + ((List.range 257).map fun j =>
    ((Nat.descFactorial 256 j / j.factorial : ℕ) : ℚ) * term L1 L2 (256 - j)).sum

theorem eps_le_1000 {u : ℝ} (hu : 60 ≤ u) : Integers.eps u ≤ 1 / 2 ^ 1000 := by
  have hu0 : 0 < u := by linarith
  refine (Integers.eps_le hu0).trans ?_
  set x := Real.exp (-(2 * π ^ 2 * u)) with hx
  have hπ : 3.14 < π := Real.pi_gt_d2
  have h1 : ((1002 : ℕ) : ℝ) ≤ 2 * π ^ 2 * u := by push_cast; nlinarith
  have he : (2 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have hq1 : x ≤ 1 / 2 ^ 1002 := by
    calc x ≤ Real.exp (-((1002 : ℕ) : ℝ)) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / Real.exp 1 ^ 1002 := by
        rw [← Real.exp_nat_mul, Real.exp_neg, mul_one, one_div]
      _ ≤ 1 / (2 : ℝ) ^ 1002 := by gcongr
  have hq0 : 0 ≤ x := (Real.exp_pos _).le
  have h4 : (1 : ℝ) / 2 ^ 1000 = 4 * (1 / 2 ^ 1002) := by
    rw [show (1002 : ℕ) = 1000 + 2 from rfl, pow_add]
    generalize hy : (2 : ℝ) ^ 1000 = y
    have : 0 < y := hy ▸ by positivity
    field_simp; norm_num
  have h5 : (1 : ℝ) / 2 ^ 1002 ≤ 1 / 2 ^ 1 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  rw [h4]
  generalize (1 : ℝ) / 2 ^ 1002 = y at *
  rw [div_le_iff₀ (by linarith)]
  nlinarith
theorem pow_W : (1 + 1 / 2 ^ 1000 : ℚ) ^ 256 ≤ Wq := by decide +kernel

theorem th_pow_le {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 2000000) {j : ℕ} (hj : j ≤ 256) :
    th u 0 ^ j ≤ (Wq : ℝ) := by
  have h1 := one_le_th_zero hu
  have hπ : π < 3.15 := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h60 : 60 ≤ dualVar u := by
    unfold dualVar
    rw [le_div_iff₀ (by positivity)]
    have : π ^ 2 ≤ 10 := by nlinarith
    have h3 : π ^ 2 * u ≤ 10 * 2000000 := by gcongr
    have : ((Base.Negacyclic.Q : ℕ) : ℝ) ^ 2 = 70231389093889 := by norm_num [Base.Negacyclic.Q]
    rw [this]; linarith
  have h2 : th u 0 ≤ 1 + 1 / 2 ^ 1000 := by
    rw [th_zero hu]; have := eps_le_1000 h60; exact add_le_add_right this 1
  have h3 : (((1 + 1 / 2 ^ 1000 : ℚ) ^ 256 : ℚ) : ℝ) ≤ (Wq : ℝ) := Rat.cast_le.2 pow_W
  rw [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at h3
  calc th u 0 ^ j ≤ th u 0 ^ 256 := pow_le_pow_right₀ h1 hj
    _ ≤ (1 + 1 / 2 ^ 1000) ^ 256 := pow_le_pow_left₀ (by linarith) h2 _
    _ ≤ _ := h3

theorem theta_le_P {U P0 : ℚ} (h10 : 10 ≤ U) (hP : 0 ≤ P0)
    (h : 2 * (3141593 / 1000000) * U ≤ P0 ^ 2) :
    Integers.theta U 0 ≤ ((P0 * (1 + 1 / 1000000000) : ℚ) : ℝ) := by
  have h10' : (10 : ℝ) ≤ U := by exact_mod_cast h10
  have hP' : (0 : ℝ) ≤ P0 := by exact_mod_cast hP
  have h' : 2 * (3141593 / 1000000 : ℝ) * U ≤ (P0 : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  have hπ : π < 3.141593 := Real.pi_lt_d6
  have hs : √(2 * π * U) ≤ P0 := Real.sqrt_le_iff.2 ⟨hP', by nlinarith⟩
  have he : Integers.eps U ≤ 1 / 1000000000 := by
    refine (Integers.eps_le_of_ten_le h10').trans ?_
    refine le_trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (show 30 ≤ 280 by norm_num))) (by norm_num)
  have h0 := Integers.eps_nonneg (U : ℝ)
  refine (Integers.theta_le (by linarith) 0).trans ?_
  push_cast
  gcongr

theorem expLB_le (n : ℕ) {f : ℚ} (hf : 0 ≤ f) : (expLB n f : ℝ) ≤ exp (n + f) := by
  have hf' : (0 : ℝ) ≤ f := by exact_mod_cast hf
  have h1 := Real.sum_le_exp_of_nonneg hf' 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  have he : (27182818283 / 10000000000 : ℝ) ≤ exp 1 := (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9).le
  rw [exp_add, show exp (n : ℝ) = exp 1 ^ n by rw [← Real.exp_nat_mul, mul_one]]
  unfold expLB
  push_cast
  refine mul_le_mul (pow_le_pow_left₀ (by norm_num) he n) ?_ (by positivity) (by positivity)
  norm_num at h1
  linarith

theorem expLB_pos (n : ℕ) {f : ℚ} (hf : 0 ≤ f) : 0 < expLB n f := by
  unfold expLB; positivity

theorem row_sound {U P : ℚ} {L : List Row} (hU : (0 : ℝ) < U) (h2 : (U : ℝ) ≤ 2000000)
    (hth : Integers.theta U 0 ≤ (P : ℝ)) {d : ℕ} (hd : d ≤ 256) (hr : rowOK U P L d = true)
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
    refine (SJ_le_count hU J).trans (le_trans ?_ hr')
    have h0 := (Integers.theta_pos hU 0).le
    rw [show 256 - #J = d by omega]
    exact mul_le_mul (pow_le_pow_left₀ h0 hth d) (th_pow_le hU h2 (by omega))
      (pow_nonneg (th_nonneg _ _) _) (pow_nonneg (h0.trans hth) _)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨ha, hT⟩, hf⟩, hK⟩, hB⟩ := hr
    have hT' : (1 : ℝ) ≤ r.T := by exact_mod_cast hT
    have ha' : (r.r2 : ℝ) ^ 256 ≤ (Base.Negacyclic.Q : ℝ) ^ (2 * #J) := by rw [hJ]; exact_mod_cast ha
    have hii := SJ_le_short hU hT' (Nat.cast_nonneg r.r2) J ha'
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
    have hB' : ((Base.Negacyclic.Q : ℕ) : ℝ) * (bnd L (d - 1) : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hB
    have hne : J ≠ univ := by
      intro h; rw [h, card_univ, Fintype.card_fin] at hJ; omega
    obtain ⟨a, ha⟩ : ∃ a, a ∉ J := by
      by_contra hc; push Not at hc; exact hne (eq_univ_iff_forall.2 hc)
    refine (SJ_le_slots hU J a).trans (le_trans ?_ hB')
    exact mul_le_mul_of_nonneg_left (ih hd0 _ (by rw [card_insert_of_notMem ha]; omega))
      (Nat.cast_nonneg _)

theorem block_sound {U P0 : ℚ} {L : List Row} (h : blockOK U P0 L = true) :
    ∀ d ≤ 256, ∀ J : Finset (Fin 256), #J = 256 - d → SJ (th U) J ≤ (bnd L d : ℝ) := by
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h10, h2⟩, hP⟩, hP2⟩, hrows⟩ := h
  have h10' : (10 : ℝ) ≤ U := by exact_mod_cast h10
  have h2' : (U : ℝ) ≤ 2000000 := by exact_mod_cast h2
  have hU : (0 : ℝ) < U := by linarith
  have hth := theta_le_P h10 hP hP2
  generalize P0 * (1 + 1 / 1000000000) = P at hrows hth
  intro d
  induction d with
  | zero =>
    intro hd J hJ
    have hr := hrows 0 (by norm_num)
    exact row_sound hU h2' hth (by omega) hr J hJ (fun h => absurd h (lt_irrefl 0))
  | succ d ih =>
    intro hd J hJ
    have hr := hrows (d + 1) (by omega)
    exact row_sound hU h2' hth hd hr J hJ (fun _ J' hJ' => ih (by omega) J' (by simpa using hJ'))

theorem sum_map_range (g : ℕ → ℚ) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem cert_sound {u1 u2 : ℝ} {U1 U2 P1 P2 : ℚ} {L1 L2 : List Row} (hu1 : 0 < u1) (hu2 : 0 < u2)
    (h1 : u1 ≤ U1) (h2 : u2 ≤ U2) (b1 : blockOK U1 P1 L1 = true) (b2 : blockOK U2 P2 L2 = true) :
    avgBound (th u1) (th u2) ≤ (total L1 L2 : ℝ) := by
  have s1 := block_sound b1
  have s2 := block_sound b2
  simp only [blockOK, Bool.and_eq_true, decide_eq_true_eq] at b1 b2
  have c1 : u1 ≤ 2000000 := h1.trans (by exact_mod_cast b1.1.1.1.2)
  have c2 : u2 ≤ 2000000 := h2.trans (by exact_mod_cast b2.1.1.1.2)
  unfold avgBound total
  rw [sum_map_range, Rat.cast_add]
  refine add_le_add ?_ ?_
  · have a1 := th_pow_le hu1 c1 (le_refl 256)
    have a2 := th_pow_le hu2 c2 (le_refl 256)
    have n1 := pow_nonneg (th_nonneg u1 0) 256
    have n2 := pow_nonneg (th_nonneg u2 0) 256
    rw [Rat.cast_sub, Rat.cast_pow, Rat.cast_one, show 1280 = 256 * 5 from rfl,
      show 1536 = 256 * 6 from rfl, pow_mul, pow_mul, show 11 = 5 + 6 from rfl, pow_add]
    exact sub_le_sub_right (mul_le_mul (pow_le_pow_left₀ n1 a1 5) (pow_le_pow_left₀ n2 a2 6)
      (pow_nonneg n2 6) (pow_nonneg (n1.trans a1) 5)) 1
  · have key : ∀ J : Finset (Fin 256),
        0 ≤ (SJ (th u2) J ^ 6 - 1) * (SJ (th u1) J / (Base.Negacyclic.Q : ℝ) ^ (256 - #J)) ^ 5 ∧
        (SJ (th u2) J ^ 6 - 1) * (SJ (th u1) J / (Base.Negacyclic.Q : ℝ) ^ (256 - #J)) ^ 5 ≤
          (term L1 L2 (256 - #J) : ℝ) := by
      intro J
      have hc : #J ≤ 256 := by simpa using card_le_univ J
      have e1 := (SJ_mono hu1 h1 J).trans (s1 (256 - #J) (by omega) J (by omega))
      have e2 := (SJ_mono hu2 h2 J).trans (s2 (256 - #J) (by omega) J (by omega))
      have o1 := one_le_SJ hu1 J
      have o2 := one_le_SJ hu2 J
      have p6 : 0 ≤ SJ (th u2) J ^ 6 - 1 := sub_nonneg.2 (one_le_pow₀ o2)
      have hQ : (0 : ℝ) ≤ (Base.Negacyclic.Q : ℝ) ^ (256 - #J) := pow_nonneg (Nat.cast_nonneg _) _
      have p5 : 0 ≤ SJ (th u1) J / (Base.Negacyclic.Q : ℝ) ^ (256 - #J) := div_nonneg (by linarith) hQ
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

theorem dualVar_le {v : ℝ} {U : ℚ} (hv : 0 < v) (hU : 0 ≤ U)
    (h : (70231389093889 : ℝ) ≤ U * (4 * 3.141592 ^ 2 * v)) : dualVar v ≤ U := by
  have hπ : 3.141592 < π := Real.pi_gt_d6
  have hU' : (0 : ℝ) ≤ U := by exact_mod_cast hU
  unfold dualVar
  rw [div_le_iff₀ (by positivity), show ((Base.Negacyclic.Q : ℕ) : ℝ) ^ 2 = 70231389093889 by norm_num [Base.Negacyclic.Q]]
  refine h.trans ?_
  gcongr

theorem finish {v1 v2 : ℝ} {U1 U2 P1 P2 : ℚ} {L1 L2 : List Row} {k : ℕ} (hv1 : 0 < v1) (hv2 : 0 < v2)
    (h1 : dualVar v1 ≤ U1) (h2 : dualVar v2 ≤ U2) (b1 : blockOK U1 P1 L1 = true)
    (b2 : blockOK U2 P2 L2 = true) (ht : total L1 L2 ≤ 1 / 2 ^ k) :
    avgBound (th (dualVar v1)) (th (dualVar v2)) ≤ 1 / 2 ^ k := by
  refine (cert_sound (dualVar_pos hv1) (dualVar_pos hv2) h1 h2 b1 b2).trans ?_
  have := (Rat.cast_le (K := ℝ)).2 ht
  rwa [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] at this

theorem weaken {x : ℝ} {k : ℕ} (hk : 440 ≤ k) (h : x ≤ 1 / 2 ^ k) : x ≤ 1 / 2 ^ 440 :=
  h.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hk))

end Whiteout.Smoothing
