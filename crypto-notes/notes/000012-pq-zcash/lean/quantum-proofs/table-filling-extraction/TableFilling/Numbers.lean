import TableFilling.Keyed
/-! The parameters of Fill, the choices of Theorem 1, and its arithmetic. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace TableFilling
open Classical Fmt

open Real
variable {F : Fmt}
/-- The least numbers of epochs, the least window that is a power of two and the least number of turns, for the errors ζ. -/
def Par.least (F : Fmt) (T0 T L : ℕ) (q A χ : ℝ) (ζ : ℕ → ℝ) : Par :=
  let J := fun j => if F.pl j = ∅ then 0 else ⌈logb (5 / 4) (2 * F.t j / ζ j)⌉₊
  { T0 := T0, T := T, L := L, q := q, A := A, χ := χ, ζ := fun j => if F.pl j = ∅ then 0 else ζ j, J := J
    n := fun j => 2 ^ Nat.clog 2 ⌈66 * ((1 + χ) * (F.r - j) + 8 / 7) * J j * #(F.pl j) / ζ j⌉₊
    C := fun j => ⌈logb (4 / 3) (9 * J j / ζ j)⌉₊ }
/-- The choices of Theorem 1. -/
def Par.one (F : Fmt) (T0 T : ℕ) (q b : ℝ) : Par :=
  .least F T0 T ⌈√((2 + log F.r / 2) * (RealClock.Phi0 T q F.r F.ϖ b + 1000 * F.r))⌉₊ q (2 + log F.r / 2) (1 / 3)
    fun _ => 1 / (4 * F.r)

theorem least_fill {ν ζ N t : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (t1 : 1 ≤ t) (tN : t ≤ N) {J n C : ℕ}
    (hJ : J = ⌈logb (5 / 4) (2 * t / ζ)⌉₊) (hn : n = 2 ^ Nat.clog 2 ⌈66 * (ν + 8 / 7) * J * N / ζ⌉₊)
    (hC : C = ⌈logb (4 / 3) (9 * J / ζ)⌉₊) :
    GPar ν ζ N t J n C ∧ (J * (n + 2 * C) : ℝ) ≤ (160 + 132 * ν) * J ^ 2 * N / ζ := by
  have a : 2 ≤ 2 * t / ζ := by rw [le_div_iff₀ ζ0]; linarith
  have ep : 2 * t / ζ ≤ (5 / 4) ^ J := by
    rw [← rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) (by linarith), hJ]; exact Nat.le_ceil _
  have J4 : 4 ≤ J := by
    by_contra c
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 5 / 4 by norm_num) (show J ≤ 3 by omega)
    linarith [show ((5 / 4 : ℝ)) ^ 3 < 2 by norm_num]
  have J4' : (4 : ℝ) ≤ J := by exact_mod_cast J4
  have y4 : 4 ≤ J / ζ := by rw [le_div_iff₀ ζ0]; linarith
  have f1 := Nat.floor_le (show 0 ≤ 9 * (J / ζ) / 2 by linarith)
  have f2 := Nat.lt_floor_add_one (9 * (J / ζ) / 2)
  have p := pow43 ⌊9 * (J / ζ) / 2⌋₊ (Nat.le_floor (by push_cast; linarith))
  have z : 0 < 9 * J / ζ := by positivity
  have c1 : 9 * J / ζ ≤ (4 / 3) ^ C := by
    rw [← rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) z, hC]; exact Nat.le_ceil _
  have c2 : (C : ℝ) ≤ ⌊9 * (J / ζ) / 2⌋₊ := by
    rw [Nat.cast_le, hC, Nat.ceil_le, logb_le_iff_le_rpow (by norm_num) z, rpow_natCast, mul_div_assoc]; linarith
  have yN : J / ζ ≤ J / ζ * N := le_mul_of_one_le_right (by linarith) (by linarith)
  have νN := mul_nonneg hν (show 0 ≤ J / ζ * N by linarith)
  have e1 : 66 * (ν + 8 / 7) * J * N / ζ = 66 * (ν * (J / ζ * N)) + 528 / 7 * (J / ζ * N) := by ring
  generalize hx : 66 * (ν + 8 / 7) * J * N / ζ = x at hn e1
  have x2 : 1 < ⌈x⌉₊ := Nat.lt_ceil.2 (by push_cast; linarith)
  have n1 : x ≤ n := (Nat.le_ceil x).trans (by rw [hn]; exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have n2 : (n : ℝ) ≤ 2 * x := by
    have := Nat.lt_ceil.1 (Nat.pow_pred_clog_lt_self one_lt_two x2)
    have k := Nat.clog_pos one_lt_two x2
    rw [hn, ← Nat.succ_pred_eq_of_pos k, pow_succ]; push_cast at this ⊢; linarith
  refine ⟨⟨hν, ζ0, ζ1, t1, tN, ep, hx ▸ n1, ?_⟩, ?_⟩
  · rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, inv_pow, show ζ / (9 * J) = (9 * J / ζ)⁻¹ by field_simp]
    exact inv_anti₀ z c1
  · rw [show (160 + 132 * ν) * J ^ 2 * N / ζ = J * (160 * (J / ζ * N) + 132 * (ν * (J / ζ * N))) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
theorem least_ok {T0 T L : ℕ} {q A χ : ℝ} {ζ : ℕ → ℝ} (h0 : T0 ≤ T) (hT : 4000 ≤ T) (hq : q ≤ T) (hA : 2 ≤ A) (hL : A ≤ L)
    (hχ : 0 < χ) (h : ∀ j < F.r, F.pl j ≠ ∅ → 0 < ζ j ∧ ζ j ≤ 1 ∧ 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j)) {P : Par}
    (hP : P = .least F T0 T L q A χ ζ) : P.Ok F ∧ ∀ j < F.r,
      (P.J j * (P.n j + 2 * P.C j) : ℝ) ≤ (160 + 132 * P.ν F j) * P.J j ^ 2 * #(F.pl j) / P.ζ j := by
  have k : ∀ j < F.r, F.pl j ≠ ∅ → GPar (P.ν F j) (P.ζ j) #(F.pl j) (F.t j) (P.J j) (P.n j) (P.C j) ∧
      (P.J j * (P.n j + 2 * P.C j) : ℝ) ≤ (160 + 132 * P.ν F j) * P.J j ^ 2 * #(F.pl j) / P.ζ j := fun j hj c => by
    obtain ⟨a, b, d, e⟩ := h j hj c
    have z : P.ζ j = ζ j := by rw [hP]; exact if_neg c
    rw [z]
    refine least_fill (mul_nonneg (by rw [hP]; show 0 ≤ 1 + χ; linarith) (sub_nonneg.2 (Nat.cast_le.2 hj.le))) a b
      (by exact_mod_cast d) (by exact_mod_cast e) ?_ ?_ ?_ <;> rw [hP]
    exacts [if_neg c, rfl, rfl]
  refine ⟨⟨hP ▸ h0, hP ▸ hT, hP ▸ hq, hP ▸ hA, hP ▸ hL, hP ▸ hχ, fun j hj => ?_⟩, fun j hj => ?_⟩ <;> by_cases c : F.pl j = ∅
  · exact Or.inl ⟨c, by rw [hP]; exact if_pos c, by rw [hP]; exact if_pos c⟩
  · exact Or.inr (k j hj c).1
  · rw [show P.J j = 0 by rw [hP]; exact if_pos c]; simp
  · exact (k j hj c).2
theorem clock_numbers {r Φ A : ℝ} {L : ℕ} (r1 : 1 ≤ r) (hΦ : 2 * 10 ^ 7 * r ≤ Φ) (hA : A = 2 + log r / 2)
    (hL : L = ⌈√(A * Φ)⌉₊) : 2 ≤ A ∧ A ≤ L ∧ r / cosh A ^ 2 ≤ 0.0733 ∧ tailc A * Φ / (4 * L ^ 2) ≤ 0.092 ∧
      slope L A ≤ 1.01 * Φ := by
  have l0 := log_nonneg r1
  have l1 := log_le_sub_one_of_pos (show 0 < r by linarith)
  have A2 : 2 ≤ A := by linarith
  have a := Nat.le_ceil √(A * Φ)
  have c := Nat.ceil_lt_add_one (sqrt_nonneg (A * Φ))
  rw [← hL] at a c
  have Φ0 : 0 < Φ := by linarith
  have s2 := sq_sqrt (show 0 ≤ A * Φ by positivity)
  have s0 := sqrt_nonneg (A * Φ)
  have sA : A ≤ √(A * Φ) := le_sqrt_of_sq_le (by nlinarith)
  have sΦ : √(A * Φ) ≤ Φ / 3000 := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  generalize √(A * Φ) = s at *
  have AL := sA.trans a
  refine ⟨A2, AL, ?_, ?_, (slope_le A2 AL).2.trans ?_⟩
  · have e : exp A ^ 2 = exp 1 ^ 4 * r := by
      rw [← exp_nat_mul, ← exp_nat_mul, hA, show ((2 : ℕ) : ℝ) * (2 + log r / 2) = (4 : ℕ) * 1 + log r by push_cast; ring, exp_add,
        exp_log (by linarith)]
    have e4 : 54.59 ≤ exp 1 ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
    have h := pow_le_pow_left₀ (by positivity) (show exp A / 2 ≤ cosh A by rw [cosh_eq]; linarith [exp_pos (-A)]) 2
    rw [div_le_iff₀ (by have := cosh_pos A; positivity)]
    rw [div_pow, e] at h
    nlinarith
  · have t := mul_le_mul_of_nonneg_right (tailc_le A2).2 Φ0.le
    rw [div_le_iff₀ (by have : (0 : ℝ) < L := by linarith
                        positivity)]
    rw [show A / 2.718 * Φ = 500 / 1359 * (A * Φ) by ring] at t
    nlinarith [pow_le_pow_left₀ s0 a 2, mul_pos (show 0 < A by linarith) Φ0]
  · have : L * (L / A) ≤ Φ + (s + 1 / 2) := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul c.le c.le (Nat.cast_nonneg L) (by linarith)]
    nlinarith
theorem phi_low {T : ℕ} (hT : 4000 ≤ T) {q r v b : ℝ} (r0 : 0 ≤ r) : 2 * 10 ^ 7 * r ≤ RealClock.Phi0 T q r v b + 1000 * r := by
  have t : (4000 : ℝ) ≤ T := by exact_mod_cast hT
  have a : (4000 : ℝ) ^ 2 * (1.16 * √r) ^ 2 ≤ RealClock.Phi0 T q r v b := by
    unfold RealClock.Phi0; gcongr
    · linarith
    · linarith [sqrt_nonneg (5.02 * RealClock.QQ T q r v / b)]
  rw [mul_pow, sq_sqrt r0] at a; linarith

section one
variable (hF : F.Hyp) {T0 T t Λ J : ℕ} {q b : ℝ} (h0 : T0 ≤ T) (hT : 4000 ≤ T) (hq : q ≤ T)
  (ht : ∀ j < F.r, F.pl j ≠ ∅ → 1 ≤ F.t j ∧ F.t j ≤ #(F.pl j) ∧ F.t j ≤ t) (t1 : 1 ≤ t)
  (hJ : J = ⌈logb (5 / 4) (8 * F.r * t)⌉₊) {P : Par} (hP : P = .one F T0 T q b)
include hF h0 hT hq ht hP in
theorem one_ok : (P.Ok F ∧ ∀ j < F.r,
      (P.J j * (P.n j + 2 * P.C j) : ℝ) ≤ (160 + 132 * P.ν F j) * P.J j ^ 2 * #(F.pl j) / P.ζ j) ∧
    F.r / cosh P.A ^ 2 ≤ 0.0733 ∧ tailc P.A * P.Φ F b / (4 * P.L ^ 2) ≤ 0.092 ∧ slope P.L P.A ≤ 1.01 * P.Φ F b := by
  have r1 : (1 : ℝ) ≤ F.r := by exact_mod_cast hF.r1
  obtain ⟨a, c, d⟩ := clock_numbers r1 (phi_low (q := q) (v := F.ϖ) (b := b) hT (by linarith)) rfl rfl
  refine ⟨least_ok h0 hT hq a c (by norm_num) (fun j hj n => ⟨by positivity, ?_, (ht j hj n).1, (ht j hj n).2.1⟩) hP, hP ▸ d⟩
  rw [div_le_one (by positivity)]; linarith
include hF ht hJ hP in
theorem one_J {j : ℕ} (hj : j < F.r) : P.J j ≤ J := by
  have r1 : (1 : ℝ) ≤ F.r := by exact_mod_cast hF.r1
  rw [hP, hJ]
  show (if _ then _ else _) ≤ _
  split_ifs with c
  · exact Nat.zero_le _
  obtain ⟨a, -, d⟩ := ht j hj c
  have a : (1 : ℝ) ≤ F.t j := by exact_mod_cast a
  have d : (F.t j : ℝ) ≤ t := by exact_mod_cast d
  refine Nat.ceil_mono (logb_le_logb_of_le (by norm_num) (by positivity) ?_)
  rw [div_div_eq_mul_div, div_one]; nlinarith
include hF t1 hJ in
theorem one_ten : (10 : ℝ) ≤ J := by
  have r1 : (1 : ℝ) ≤ F.r := by exact_mod_cast hF.r1
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast t1
  have : 9 < J := by
    rw [hJ, Nat.lt_ceil, lt_logb_iff_rpow_lt (by norm_num) (by positivity), rpow_natCast]
    nlinarith [show ((5 / 4 : ℝ)) ^ 9 < 8 by norm_num]
  exact_mod_cast this
include hF h0 hT hq ht t1 hJ hP
/-- The passes of the longest first stage and of any second stage fit in K. -/
theorem one_count (Λ1 : 1 ≤ Λ) (hΛ : ∑ j ∈ range F.r, #(F.pl j) ≤ Λ) {j : ℕ} (hj : j < F.r) :
    (2 + ∑ i ∈ range F.r, P.J i * (2 * P.n i + 4 * P.C i) : ℕ) + (5 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j)
      ≤ (1550 * F.r * (F.r + 1) * J ^ 2 * Λ : ℝ) := by
  have r1 : (1 : ℝ) ≤ F.r := by exact_mod_cast hF.r1
  have J0 := one_ten hF t1 hJ
  have L1 : (1 : ℝ) ≤ Λ := by exact_mod_cast Λ1
  have hL : ∑ j ∈ range F.r, (#(F.pl j) : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have ν : ∀ i < F.r, 0 ≤ P.ν F i ∧ P.ν F i ≤ 4 / 3 * F.r := fun i hi => by
    have : (i : ℝ) ≤ F.r := by exact_mod_cast hi.le
    rw [Par.ν, show P.χ = 1 / 3 by rw [hP]; rfl]
    constructor <;> nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have z : ∀ i (x : ℝ), x * #(F.pl i) / P.ζ i = x * (4 * F.r) * #(F.pl i) := fun i x => by
    rw [show P.ζ i = if F.pl i = ∅ then (0 : ℝ) else 1 / (4 * F.r) by rw [hP]; rfl]
    split_ifs with c
    · simp [c]
    · field_simp
  have jJ : ∀ i < F.r, (P.J i : ℝ) ≤ J := fun i hi => Nat.cast_le.2 (one_J hF ht hJ hP hi)
  have a : ∑ i ∈ range F.r, (P.J i * (2 * P.n i + 4 * P.C i) : ℝ)
      ≤ ∑ i ∈ range F.r, (2 : ℝ) * ((160 + 132 * (4 / 3 * F.r)) * J ^ 2 * (4 * F.r)) * #(F.pl i) := sum_le_sum fun i hi => by
    have hi := mem_range.1 hi
    have k := (one_ok hF h0 hT hq ht hP).1.2 i hi
    rw [z] at k
    have : (160 + 132 * P.ν F i) * P.J i ^ 2 * (4 * F.r) * #(F.pl i) ≤ (160 + 132 * (4 / 3 * F.r)) * J ^ 2 * (4 * F.r) * #(F.pl i) := by
      have := ν i hi; have := jJ i hi; gcongr; tauto
    linarith
  rw [← mul_sum] at a
  have a := a.trans (mul_le_mul_of_nonneg_left hL (by positivity))
  have l : (#(F.pl j) : ℝ) ≤ Λ := (single_le_sum (f := fun j => (#(F.pl j) : ℝ)) (fun _ _ => by positivity) (mem_range.2 hj)).trans hL
  have c : 252 * (P.ν F j + 3 / 2) * P.J j * (4 * F.r) * #(F.pl j) ≤ 252 * (4 / 3 * F.r + 3 / 2) * (J ^ 2 / 10) * (4 * F.r) * Λ := by
    have := ν j hj; have := jJ j hj
    gcongr
    · tauto
    · nlinarith
  rw [z]; push_cast
  have w : 100 ≤ F.r * ((J : ℝ) ^ 2 * Λ) := by nlinarith [mul_le_mul r1 L1 zero_le_one (by linarith), mul_le_mul J0 J0 (by norm_num) (by linarith)]
  nlinarith [mul_le_mul r1 w (by norm_num) (by linarith)]
theorem one_passes (Λ1 : 1 ≤ Λ) (hΛ : ∑ j ∈ range F.r, #(F.pl j) ≤ Λ) {j : ℕ} (hj : j < F.r) :
    2 + ∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i) + ⌊4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j⌋₊
      ≤ 1550 * F.r * (F.r + 1) * J ^ 2 * Λ := by
  have a := one_count hF h0 hT hq ht t1 hJ hP Λ1 hΛ hj
  have ok := (one_ok hF h0 hT hq ht hP).1.1
  have z : 0 ≤ P.ζ j := (ok.fill j hj).elim (fun a => a.2.2.ge) fun g => g.ζ0.le
  have ν : 0 ≤ P.ν F j := mul_nonneg (by linarith [ok.χ]) (sub_nonneg.2 (Nat.cast_le.2 hj.le))
  have c := Nat.floor_le (show 0 ≤ 4 + 252 * (P.ν F j + 3 / 2) * P.J j * #(F.pl j) / P.ζ j by positivity)
  have d : ∑ i ∈ range F.r, P.J i * (2 * P.n i + 2 * P.C i) ≤ ∑ i ∈ range F.r, P.J i * (2 * P.n i + 4 * P.C i) :=
    sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
  have d := (Nat.cast_le (α := ℝ)).2 d
  rw [← Nat.cast_le (α := ℝ)]
  push_cast at a d ⊢
  linarith
omit t1
theorem Exp.one_le {A K : Type} [Fintype A] [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) (hX : X.queries P ≤ q)
    {s Cd Cl Cr : ℝ} (b0 : 0 < s) (l0 : 0 ≤ Cl) :
    1 / 2 - 17 * P.κ F * P.Φ F b * ∑ j, e j - J * F.r * F.k * Cl / (2 * s) - Cr / s - 4 * F.r * Cd / (3 * s)
      ≤ 1 - (1 + P.χ) * (F.r / Real.cosh P.A ^ 2 + tailc P.A * P.Φ F b / (4 * P.L ^ 2) + F.r * Cd / s) - ∑ j ∈ range F.r, P.ζ j
      - 0.461 * F.k / s * ∑ j ∈ range F.r, ∑ _i ∈ range (P.J j), Cl
      - (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * ∑ j, e j - Cr / s := by
  obtain ⟨⟨ok, -⟩, n1, n2, n3⟩ := one_ok hF h0 hT hq ht hP
  have hX' : X.queries P ≤ P.q := hX.trans_eq (by rw [hP]; rfl)
  have r1 : (1 : ℝ) ≤ F.r := by exact_mod_cast hF.r1
  have z : ∑ j ∈ range F.r, P.ζ j ≤ 1 / 4 := (sum_le_card_nsmul _ P.ζ (1 / (4 * F.r)) fun i _ => by
    rw [show P.ζ i = if F.pl i = ∅ then (0 : ℝ) else 1 / (4 * F.r) by rw [hP]; rfl]
    split_ifs; exacts [by positivity, le_rfl]).trans_eq (by rw [card_range, nsmul_eq_mul]; field_simp)
  have s1 : ∑ j ∈ range F.r, ∑ i ∈ range (P.J j), Cl ≤ F.r * (J * Cl) := (sum_le_card_nsmul _ _ (J * Cl) fun i hi => by
    rw [sum_const, card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (one_J hF ht hJ hP (mem_range.1 hi))) l0).trans_eq (by simp)
  have e0 : 0 ≤ ∑ j, e j := sum_nonneg fun j _ => nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
    ((X.hV (by by_contra c; simpa [Finset.eq_empty_of_isEmpty, not_nonempty_iff.1 c] using X.w1 : Nonempty K).some).dens j
      ((X.out X.ne.some).1, fun _ => none, fun _ => none) fun _ _ => F.dflt)) (by exact_mod_cast Fintype.card_pos)
  have κ0 := X.κ0 ok hX'
  have Φ0 : 0 ≤ P.Φ F b := le_trans (by positivity) (phi_low (q := P.q) (v := F.ϖ) (b := b) ok.T (by linarith))
  have s2 := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 0.461 * F.k / s by positivity)
  have s3 : 0 ≤ F.k / s * (F.r * (J * Cl)) := by positivity
  have s4 := mul_le_mul_of_nonneg_left n3 (mul_nonneg κ0 e0)
  have s5 := mul_nonneg (mul_nonneg κ0 e0) Φ0
  rw [show P.χ = 1 / 3 by rw [hP]; rfl, show J * F.r * F.k * Cl / (2 * s) = 1 / 2 * (F.k / s * (F.r * (J * Cl))) by field_simp,
    show 4 * F.r * Cd / (3 * s) = 4 / 3 * (F.r * Cd / s) by field_simp]
  rw [mul_div_assoc, mul_assoc] at s2
  rw [mul_div_assoc 0.461]
  linarith
theorem Exp.one {A K : Type} [Fintype A] [Fintype K] {e : Fin F.r → ℝ} (X : Exp F A K e) (hX : X.queries P ≤ q)
    {Cd Cl Cr : ℝ} (b0 : 0 < b) (hb : b ≤ X.accept P) (d0 : 0 ≤ Cd) (l0 : 0 ≤ Cl) (hd : ∀ j, X.digest P j ≤ Cd)
    (hl : ∀ j < F.r, ∀ i < P.J j, ∀ l < F.k, X.tree P j i l ≤ Cl) (hc : X.collision P ≤ Cr) :
    1 / 2 - 17 * P.κ F * P.Φ F b * ∑ j, e j - J * F.r * F.k * Cl / (2 * b) - Cr / b - 4 * F.r * Cd / (3 * b)
      ≤ X.witness P / X.accept P :=
  (Exp.one_le hF h0 hT hq ht hJ hP X hX b0 l0).trans (X.free hF (one_ok hF h0 hT hq ht hP).1.1
    (hX.trans_eq (by rw [hP]; rfl)) (Cl := fun _ _ => Cl) b0 hb d0 (fun _ _ => l0) hd hl hc)
end one
theorem exp_cubic (y : ℝ) : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ exp y := by
  rcases le_total 0 y with h | h
  · simpa [sum_range_succ, Nat.factorial] using sum_le_exp_of_nonneg h 4
  have a : ∀ x ≤ 0, exp x - 1 - x - x ^ 2 / 2 ≤ 0 := fun x hx => by
    have := anti (f := fun x => 1 + x + x ^ 2 / 2 - exp x) (f' := fun x => 1 + x - exp x) hx (fun x =>
      (((((hasDerivAt_id x).const_add 1).add (((hasDerivAt_id x).pow 2).div_const 2))).sub (hasDerivAt_exp x)).congr_deriv
        (by simp)) fun x _ _ => by linarith [add_one_le_exp x]
    simp only [exp_zero] at this; linarith
  have := anti (f := fun x => exp x - 1 - x - x ^ 2 / 2 - x ^ 3 / 6) (f' := fun x => exp x - 1 - x - x ^ 2 / 2) h (fun x =>
    (((((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).sub (((hasDerivAt_id x).pow 2).div_const 2)).sub
      (((hasDerivAt_id x).pow 3).div_const 6)).congr_deriv (by simp; ring)) fun x _ c => a x c
  simp only [exp_zero] at this; linarith
theorem cosh_example : 34.072 ≤ cosh 2.45 ^ 2 := by
  have a : 148.413 ≤ exp 1 ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5)
  have b := exp_cubic (-0.1)
  have c : exp 2.45 ^ 2 = exp 1 ^ 5 * exp (-0.1) := by rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; norm_num
  have d : exp 2.45 * exp (-2.45) = 1 := by rw [← exp_add]; simp
  rw [cosh_eq]; nlinarith [sq_nonneg (exp (-2.45))]
theorem tailc_example : tailc 2.45 ≤ 0.775 := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, sq_nonneg _⟩, rfl⟩ ?_
  rintro _ ⟨X, ⟨X0, X1⟩, rfl⟩
  have s := sq_sqrt (sub_nonneg.2 X1)
  have u0 := sqrt_nonneg (2.45 ^ 2 - X)
  have c := cosh_example
  show X * sinh _ ^ 2 / _ ≤ _
  generalize √(2.45 ^ 2 - X) = u at *
  rw [div_le_iff₀ (by linarith)]
  have u1 : u ≤ 2.45 := by nlinarith
  have e4 : exp 1 ^ 4 ≤ 54.599 := (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4).trans (by norm_num)
  have e4' : 54.598 ≤ exp 1 ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 4)
  have p := exp_cubic (4 - 2 * u)
  have m : exp u ^ 2 * exp (4 - 2 * u) = exp 1 ^ 4 := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have m' : exp (-u) ^ 2 * exp 1 ^ 4 = exp (4 - 2 * u) := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  have d : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have h : 4 * sinh u ^ 2 = exp u ^ 2 - 2 + exp (-u) ^ 2 := by rw [sinh_eq]; nlinarith
  have w : exp (-u) ^ 2 ≤ 1 := by
    have := exp_le_one_iff.2 (neg_nonpos.2 u0); nlinarith [exp_pos (-u)]
  obtain ⟨y, hy⟩ : ∃ y, y = 4 - 2 * u := ⟨_, rfl⟩
  rw [← hy] at p m m'
  have hX : X = 2.0025 + 2 * y - y ^ 2 / 4 := by rw [hy]; linarith
  have y0 : -0.9 ≤ y := by linarith
  have P0 : 0 < 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by nlinarith [sq_nonneg (y + 1), mul_nonneg (sub_nonneg.2 y0) (sq_nonneg y)]
  have E : exp u ^ 2 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ≤ 54.599 :=
    (mul_le_mul_of_nonneg_left p (sq_nonneg _)).trans (m.trans_le e4)
  suffices X * (4 * sinh u ^ 2) ≤ 105.62 by linarith
  rcases le_total y 1 with g | g
  · have w2 : exp (-u) ^ 2 ≤ 0.05 := by
      have := (exp_le_exp.2 g).trans exp_one_lt_d9.le
      nlinarith [sq_nonneg (exp (-u))]
    refine le_of_mul_le_mul_right ?_ P0
    have k : 4 * sinh u ^ 2 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ≤ 54.599 - 1.95 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) := by
      rw [h]; nlinarith
    refine (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left k X0).trans ?_)
    rw [hX]
    nlinarith [sq_nonneg (y + 0.03), mul_nonneg (sub_nonneg.2 y0) (sq_nonneg y), mul_nonneg (sub_nonneg.2 g) (sq_nonneg y),
      mul_nonneg (sub_nonneg.2 y0) (sq_nonneg (y ^ 2)), mul_nonneg (sub_nonneg.2 g) (sq_nonneg (y ^ 2)), sq_nonneg (y ^ 2)]
  · refine le_of_mul_le_mul_right ?_ P0
    have k : 4 * sinh u ^ 2 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ≤ 54.599 := by rw [h]; nlinarith
    refine (mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left k X0).trans ?_)
    rw [hX]; nlinarith [mul_nonneg (zero_le_one.trans g) (sq_nonneg y)]
theorem page_term {P : Par} (hr : F.r = 2) (hg : F.g = 12) (q1 : 2 ^ 60 ≤ P.q) (qT : P.q ≤ P.T) {e : ℝ} (e0 : 0 ≤ e)
    (he : P.q * P.T * e ≤ 1.415) : 17 * P.κ F * P.Φ F 0.45 * e ≤ 0.132 := by
  have lo := RealClock.Qlo (T := P.T) (q := P.q) (r := 2) (v := 1 / 2 ^ 12) (by linarith) qT (by norm_num) (by norm_num) (by norm_num)
  rw [Par.κ, Par.Φ, Fmt.ϖ, hr, hg, RealClock.k0, RealClock.Phi0, Nat.cast_ofNat]
  generalize RealClock.QQ P.T P.q 2 (1 / 2 ^ 12) = Q at *
  have Q1 : 2 ^ 47 ≤ Q := by linarith
  rw [show 5.02 * Q / 0.45 = 502 / 45 * Q by ring]
  have s2 := sq_sqrt (show 0 ≤ 502 / 45 * Q by positivity)
  have s1 : 10 ^ 7 ≤ √(502 / 45 * Q) := le_sqrt_of_sq_le (by linarith)
  have r2 : √2 ≤ 1.5 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have a : (√(502 / 45 * Q) + 1.16 * √2) ^ 2 ≤ 11.156 * Q :=
    (pow_le_pow_left₀ (by positivity) (show _ ≤ 1.000001 * √(502 / 45 * Q) by linarith) 2).trans (by
      rw [mul_pow, s2]; linarith)
  have T1 : (2 : ℝ) ^ 60 ≤ P.T := q1.trans qT
  have c : ((P.T : ℝ) + 1) ^ 2 * (√(502 / 45 * Q) + 1.16 * √2) ^ 2 + 1000 * 2 ≤ (P.T + 1) ^ 2 * (11.157 * Q) := by
    have := mul_le_mul_of_nonneg_left a (sq_nonneg ((P.T : ℝ) + 1))
    nlinarith [mul_le_mul (show 1 ≤ ((P.T : ℝ) + 1) ^ 2 by nlinarith) Q1 (by norm_num) (by positivity)]
  have d : (2 * P.q + 2) * (P.T + 1) ≤ 2.001 * (P.q * P.T) := by
    nlinarith [mul_le_mul_of_nonneg_left T1 (show 0 ≤ P.q by linarith), mul_le_mul_of_nonneg_right q1 (show (0 : ℝ) ≤ P.T by linarith)]
  have q0 : 0 ≤ P.q := by linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left c (by positivity)) e0).trans ?_
  rw [show 17 * ((2 * P.q + 2) * (1 / 2 ^ 12) / ((P.T + 1) * Q)) * ((P.T + 1) ^ 2 * (11.157 * Q)) * e
    = 17 * 11.157 / 4096 * ((2 * P.q + 2) * (P.T + 1) * e) by field_simp; ring]
  nlinarith [mul_le_mul_of_nonneg_right d e0]
theorem example_terms {P : Par} (hr : F.r = 2) (hg : F.g = 12) (q1 : 2 ^ 60 ≤ P.q) (qT : P.q ≤ P.T) {e : ℝ} (e0 : 0 ≤ e)
    (he : P.q * P.T * e ≤ 1.415) (hχ : P.χ = 0.12) (hA : P.A = 2.45) (hL : P.L = ⌈√(3 / 4 * P.Φ F 0.45)⌉₊) : P.A ≤ P.L ∧
    (1 + P.χ) * (F.r / cosh P.A ^ 2 + tailc P.A * P.Φ F 0.45 / (4 * P.L ^ 2) + 0.02) ≤ 0.378 ∧
      (1 + 1 / P.χ) * (4 * P.κ F * slope P.L P.A) * e ≤ 0.089 := by
  have k := page_term hr hg q1 qT e0 he
  have T4 : 4000 ≤ P.T := by exact_mod_cast (show (4000 : ℝ) ≤ P.T by linarith)
  have Φ1 := phi_low (q := P.q) (v := F.ϖ) (b := 0.45) (r := F.r) T4 (Nat.cast_nonneg _)
  have κ0 : 0 ≤ P.κ F := by
    have : 0 ≤ P.q := by linarith
    unfold Par.κ RealClock.k0 RealClock.QQ Fmt.ϖ; positivity
  change _ ≤ P.Φ F 0.45 at Φ1
  generalize P.Φ F 0.45 = Φ at *
  rw [hr] at Φ1 ⊢
  push_cast at Φ1 ⊢
  have a := Nat.le_ceil √(3 / 4 * Φ)
  have c := Nat.ceil_lt_add_one (sqrt_nonneg (3 / 4 * Φ))
  rw [← hL] at a c
  have s2 := sq_sqrt (show 0 ≤ 3 / 4 * Φ by linarith)
  have s1 : 5000 ≤ √(3 / 4 * Φ) := le_sqrt_of_sq_le (by linarith)
  generalize √(3 / 4 * Φ) = s at *
  have AL : P.A ≤ P.L := by linarith
  have sl := (slope_le (by rw [hA]; norm_num) AL).2
  rw [hA] at sl ⊢
  rw [hχ]
  have x : 2 / cosh 2.45 ^ 2 ≤ 0.0588 := by rw [div_le_iff₀ (by linarith [cosh_example])]; linarith [cosh_example]
  have y : tailc 2.45 * Φ / (4 * P.L ^ 2) ≤ 0.2584 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_right tailc_example (show 0 ≤ Φ by linarith), pow_le_pow_left₀ (by linarith) a 2]
  have z : slope P.L 2.45 ≤ 0.3066 * Φ := sl.trans (by
    rw [show P.L * (P.L / 2.45 + 1) = 20 / 49 * (P.L : ℝ) ^ 2 + P.L by ring]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) c.le 2])
  refine ⟨by linarith, by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left z (mul_nonneg κ0 e0)
  norm_num at this k ⊢
  nlinarith

end TableFilling
