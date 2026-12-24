import Mathlib
open Finset Real
set_option linter.unusedSectionVars false
namespace Walk

/-- uniform average -/
noncomputable def av {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

section av
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
theorem cpos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
theorem av_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) cpos.le
theorem av_const (c : ℝ) : av (fun _ : Ω => c) = c := by
  have := @cpos Ω _ _
  simp only [av, sum_const, card_univ, nsmul_eq_mul]; field_simp
theorem av_add (f g : Ω → ℝ) : av (fun ω => f ω + g ω) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]
theorem av_mul (c : ℝ) (f : Ω → ℝ) : av (fun ω => c * f ω) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]
theorem av_sub (f g : Ω → ℝ) : av (fun ω => f ω - g ω) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]
theorem av_nonneg {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun ω _ => h ω) cpos.le
theorem av_equiv (e : Ω ≃ Ω) (f : Ω → ℝ) : av (fun ω => f (e ω)) = av f := by
  simp only [av, e.sum_comp f]
theorem av_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Ω → ℝ) :
    av (fun ω : ι → Ω => ∏ j, f j (ω j)) = ∏ j, av (f j) := by
  simp only [av, prod_div_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  rw [Finset.prod_univ_sum]; simp
end av

theorem base (X : ℝ) (h : -1/2 ≤ X) : 1 / (1 + X) ≤ 2/3 + exp (-3 * X) / 3 := by
  rw [div_le_iff₀ (by linarith)]
  rcases le_total X 0 with a | a
  · have := Real.sum_le_exp_of_nonneg (x := -3 * X) (by linarith) 4
    simp [sum_range_succ, Nat.factorial] at this
    have e : exp (-3 * X) = exp (-(3 * X)) := by ring_nf
    rw [e]
    have h2 : X^2 ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 1 + X by linarith), mul_nonneg (sq_nonneg X) (show 0 ≤ 1/3 - X^2 by linarith)]
  · rcases le_total X 1 with b | b
    · have h1 : 1 - X ≤ exp (-X) := by linarith [Real.add_one_le_exp (-X)]
      have h3 : (1 - X)^3 ≤ exp (-3 * X) := by
        rw [show -3 * X = (3:ℕ) * (-X) by push_cast; ring, exp_nat_mul]
        exact pow_le_pow_left₀ (by linarith) h1 3
      nlinarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 + X by linarith), mul_nonneg (pow_nonneg a 3) (show 0 ≤ 2 - X by linarith)]
    · nlinarith [exp_pos (-3 * X)]

theorem mix (k : ℕ) (X : ℝ) (h : -1/2 ≤ X) : (1 / (1 + X))^k ≤ 2/3 + exp (-3 * k * X) / 3 := by
  have c := (convexOn_pow (𝕜 := ℝ) k).2 (show (1:ℝ) ∈ Set.Ici 0 by simp) (show exp (-3 * X) ∈ Set.Ici 0 from (exp_pos _).le)
    (show (0:ℝ) ≤ 2/3 by norm_num) (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
  simp only [smul_eq_mul, one_pow, ← exp_nat_mul] at c
  refine (pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) (base X h) k).trans ?_
  rw [show -3 * k * X = k * (-3 * X) by ring]
  convert c using 2 <;> ring

/-- capped potential as a function of S = r² + |a|² (c = 2r²). -/
noncomputable def cap (k : ℕ) (c s : ℝ) : ℝ := min 1 ((c / s)^k)

theorem ratio (k : ℕ) (c S S' : ℝ) (hc : 0 ≤ c) (hS : 0 < S) (h : S / 2 ≤ S') :
    (c / S')^k ≤ (c / S)^k * (2/3 + exp (-(3 * k / S) * (S' - S)) / 3) := by
  have p : 0 < S' := by linarith
  have := mix k ((S' - S) / S) (by rw [le_div_iff₀ hS]; linarith)
  have e : c / S' = c / S * (1 / (1 + (S' - S) / S)) := by
    rw [show 1 + (S' - S) / S = S' / S by field_simp; ring]; field_simp
  rw [e, mul_pow, show -(3 * k / S) * (S' - S) = -3 * k * ((S' - S) / S) by ring]
  exact mul_le_mul_of_nonneg_left this (by positivity)

section Main
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] (k : ℕ) (u c S N v : ℝ) (S' : Ω → ℝ)

theorem big (hv : 0 < v) (hS : 0 < S) (h : 1/4 ≤ 3 * k / S * v) : 1 / (4 * v) * S ≤ 3 * k := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hS] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
end Main

/-- centred binomial coin: b - b', values 0 (1/2), ±1 (1/4 each) -/
def cb (p : Bool × Bool) : ℤ := (if p.1 then 1 else 0) - (if p.2 then 1 else 0)
abbrev Coin := Bool × Bool
theorem av_coin (f : ℤ → ℝ) : av (fun p : Coin => f (cb p)) = (2 * f 0 + f 1 + f (-1)) / 4 := by
  simp [av, Fintype.sum_prod_type, cb]; ring
theorem cb_swap (p : Coin) : cb p.swap = - cb p := by simp [cb]
theorem cb_abs (p : Coin) : |cb p| ≤ 1 := by rcases p with ⟨_|_, _|_⟩ <;> simp [cb]

noncomputable def z {t : ℕ} (η : Fin t → ℝ) (ω : Fin t → Coin) : ℝ := ∑ k, (cb (ω k) : ℝ) * η k
noncomputable def var {t : ℕ} (η : Fin t → ℝ) : ℝ := (∑ k, η k ^ 2) / 2

theorem av_cons {t : ℕ} (f : (Fin (t+1) → Coin) → ℝ) :
    av f = av (fun p : Coin => av (fun ω : Fin t → Coin => f (Fin.cons p ω))) := by
  simp only [av, ← sum_div, div_div]
  rw [← (Fin.consEquiv (fun _ => Coin)).sum_comp f, Fintype.sum_prod_type]
  congr 1
  simp [pow_succ]

theorem moments {t : ℕ} (η : Fin t → ℝ) (y : ℝ) :
    av (fun ω => (y + z η ω)^2) = y^2 + var η ∧
    av (fun ω => (y + z η ω)^4) ≤ y^4 + 6 * y^2 * var η + 3 * var η ^ 2 := by
  induction t generalizing y with
  | zero => simp [z, var, av_const]
  | succ t ih =>
    have e : ∀ (p : Coin) (ω : Fin t → Coin), y + z η (Fin.cons p ω) = (y + cb p * η 0) + z (fun k => η k.succ) ω := by
      intro p ω; simp [z, Fin.sum_univ_succ, add_assoc]
    have v : var η = var (fun k => η k.succ) + η 0 ^ 2 / 2 := by simp [var, Fin.sum_univ_succ]; ring
    constructor
    · rw [av_cons]; simp only [e, (ih _ _).1]
      rw [av_coin (fun c => (y + c * η 0)^2 + var (fun k => η k.succ)), v]; push_cast; ring
    · rw [av_cons]; simp only [e]
      refine (av_mono fun p => (ih _ _).2).trans ?_
      rw [av_coin (fun c => (y + c * η 0)^4 + 6 * (y + c * η 0)^2 * var (fun k => η k.succ) + 3 * var (fun k => η k.succ) ^ 2), v]
      push_cast
      nlinarith [sq_nonneg (η 0 ^ 2)]

theorem subg {t : ℕ} (η : Fin t → ℝ) (s : ℝ) : av (fun ω => exp (s * z η ω)) ≤ exp (s^2 * var η / 2) := by
  simp only [z, var, mul_sum, sum_div, exp_sum]
  rw [av_pi (fun k (p : Coin) => exp (s * (cb p * η k)))]
  refine prod_le_prod₀ (fun k _ => av_nonneg fun _ => (exp_pos _).le) fun k _ => ?_
  rw [av_coin (fun c => exp (s * (c * η k)))]
  have h := Real.cosh_le_exp_half_sq (s * η k / 2)
  have h2 := pow_le_pow_left₀ (Real.cosh_pos _).le h 2
  rw [← exp_nat_mul] at h2
  have c := Real.cosh_two_mul (s * η k / 2)
  rw [Real.sinh_sq, Real.cosh_eq (2 * _)] at c
  have e1 : 2 * (s * η k / 2) = s * η k := by ring
  rw [e1] at c
  simp only [Int.cast_zero, zero_mul, mul_zero, exp_zero, Int.cast_one, one_mul, Int.cast_neg, neg_mul, mul_neg]
  rw [show s^2 * (η k ^ 2 / 2) / 2 = ((2:ℕ):ℝ) * ((s * η k / 2)^2 / 2) by push_cast; ring]
  linarith

def flip (t : ℕ) : (Fin t → Coin) ≃ (Fin t → Coin) := Equiv.piCongrRight fun _ => Equiv.prodComm _ _
theorem z_flip {t : ℕ} (η : Fin t → ℝ) (ω) : z η (flip t ω) = - z η ω := by
  simp [z, flip, cb_swap]

theorem exp_neg_le (x : ℝ) (h : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2 / 2 := by
  have a := Real.quadratic_le_exp_of_nonneg h
  have p : 0 < 1 + x + x^2 / 2 := by positivity
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by nlinarith [sq_nonneg (x - 1)])]
  refine le_trans ?_ a
  rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
  nlinarith [sq_nonneg (x^2)]

/-- potential on R^u: min(1, 2^k (1+|a|²/r²)^-k) -/
noncomputable def pot (k : ℕ) (r : ℝ) {u : ℕ} (a : Fin u → ℝ) : ℝ := cap k (2 * r^2) (r^2 + ∑ j, a j ^ 2)
theorem pot_le (k : ℕ) (r : ℝ) {u : ℕ} (a : Fin u → ℝ) : pot k r a ≤ 1 := min_le_left _ _
theorem pot_nonneg (k : ℕ) (r : ℝ) {u : ℕ} (a : Fin u → ℝ) : 0 ≤ pot k r a :=
  le_min zero_le_one (by positivity)

theorem z_zero {t : ℕ} (η : Fin t → ℝ) (h : ¬ 0 < var η) (ω) : z η ω = 0 := by
  have : ∑ k, η k ^ 2 = 0 := le_antisymm (by unfold var at h; linarith) (by positivity)
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at this
  exact sum_eq_zero fun k hk => by rw [pow_eq_zero_iff (by norm_num) |>.1 (this k hk), mul_zero]

theorem pot_one (k : ℕ) (r : ℝ) (hr : 0 < r) {u : ℕ} (a : Fin u → ℝ) (h : ∑ j, a j ^ 2 ≤ r^2) : pot k r a = 1 := by
  refine min_eq_left (one_le_pow₀ ?_)
  rw [le_div_iff₀ (by positivity)]; linarith

theorem pot_shift (k : ℕ) (r b : ℝ) (hr : 0 < r) (hb : 0 ≤ b) {u : ℕ} (a a' e : Fin u → ℝ)
    (h0 : ∀ j, 0 ≤ a' j) (h : ∀ j, a' j ≤ a j + e j) (he : ∑ j, e j ^ 2 ≤ b^2) :
    pot k r a ≤ pot k (r + b) a' := by
  set x := √(∑ j, a j ^ 2) with hx
  have x0 : 0 ≤ x := sqrt_nonneg _
  have x2 : ∑ j, a j ^ 2 = x^2 := (sq_sqrt (by positivity)).symm
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ a e
  have eb : √(∑ j, e j ^ 2) ≤ b := sqrt_le_iff.2 ⟨hb, he⟩
  have s : ∑ j, a' j ^ 2 ≤ (x + b)^2 := by
    have : ∑ j, a' j ^ 2 ≤ ∑ j, (a j ^ 2 + 2 * (a j * e j) + e j ^ 2) :=
      sum_le_sum fun j _ => (pow_le_pow_left₀ (h0 j) (h j) 2).trans (le_of_eq (by ring))
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, x2] at this
    nlinarith [mul_le_mul_of_nonneg_left eb x0]
  rcases le_total x r with c | c
  · rw [pot_one k (r + b) (by linarith) a' (s.trans (by gcongr))]; exact pot_le _ _ _
  · refine min_le_min le_rfl (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [x2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (r * (x + b))^2 ≤ ((r + b) * x)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    nlinarith [mul_le_mul_of_nonneg_left s (sq_nonneg r)]

/-- 2^k G_r(R/2) -/
noncomputable def far (k : ℕ) (r R : ℝ) : ℝ := (2 * r^2 / (r^2 + (R / 2)^2))^k
theorem pot_far (k : ℕ) (r r0 R : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R) {u : ℕ} (a : Fin u → ℝ) (j : Fin u)
    (h : R / 2 ≤ a j) : pot k r a ≤ far k r0 R := by
  refine (min_le_right _ _).trans (pow_le_pow_left₀ (by positivity) ?_ k)
  have p : 0 < r0 := by linarith
  have s : (R / 2)^2 ≤ ∑ j, a j ^ 2 :=
    (pow_le_pow_left₀ (by linarith) h 2).trans (single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j))
  have r2 : r^2 ≤ r0^2 := by gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul r2 s (sq_nonneg _) (sq_nonneg _)]

/-- no two neighbours: in ANY seminormed group -/
theorem half {A : Type*} [SeminormedAddCommGroup A] {t : ℕ} (η : Fin t → A) (y : A) (ρ : ℝ) (k : Fin t)
    (h : 2 * ρ < ‖η k‖) :
    av (fun ω : Fin t → Coin => if ‖y + ∑ i, cb (ω i) • η i‖ ≤ ρ then (1:ℝ) else 0) ≤ 1/2 := by
  let f : (Fin t → Coin) → (Fin t → Coin) := fun ω => Function.update ω k (!(ω k).1, (ω k).2)
  have inv : Function.Involutive f := by intro ω; ext i <;> by_cases e : i = k <;> simp [f, e]
  have a := av_equiv (Function.Involutive.toPerm f inv) (fun ω : Fin t → Coin => if ‖y + ∑ i, cb (ω i) • η i‖ ≤ ρ then (1:ℝ) else 0)
  have b : av (fun ω : Fin t → Coin => (if ‖y + ∑ i, cb (f ω i) • η i‖ ≤ ρ then (1:ℝ) else 0) +
      if ‖y + ∑ i, cb (ω i) • η i‖ ≤ ρ then (1:ℝ) else 0) ≤ 1 := by
    refine (av_mono fun ω => ?_).trans (av_const 1).le
    split_ifs with h1 h2 <;> try norm_num
    have d : ‖(y + ∑ i, cb (f ω i) • η i) - (y + ∑ i, cb (ω i) • η i)‖ = ‖η k‖ := by
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_eq_single k]
      · rw [← sub_smul]
        rcases hw : ω k with ⟨_|_, _|_⟩ <;> simp [f, hw, cb]
      · intro i _ e; simp [f, e]
      · simp
    linarith [norm_sub_le (y + ∑ i, cb (f ω i) • η i) (y + ∑ i, cb (ω i) • η i)]
  rw [av_add] at b; erw [a] at b; linarith

theorem half_all {A ι : Type*} [SeminormedAddCommGroup A] [Fintype ι] [DecidableEq ι] {t : ℕ} (η : Fin t → A)
    (y : ι → A) (ρ : ℝ) (k : Fin t) (h : 2 * ρ < ‖η k‖) :
    av (fun ω : ι → Fin t → Coin => if ∀ j, ‖y j + ∑ i, cb (ω j i) • η i‖ ≤ ρ then (1:ℝ) else 0) ≤
      (1/2)^Fintype.card ι := by
  have : ∀ ω : ι → Fin t → Coin, (if ∀ j, ‖y j + ∑ i, cb (ω j i) • η i‖ ≤ ρ then (1:ℝ) else 0) =
      ∏ j, if ‖y j + ∑ i, cb (ω j i) • η i‖ ≤ ρ then (1:ℝ) else 0 := by
    intro ω; rw [Finset.prod_boole]; simp
  simp only [this]
  rw [av_pi (fun j (ω : Fin t → Coin) => if ‖y j + ∑ i, cb (ω i) • η i‖ ≤ ρ then (1:ℝ) else 0), ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => av_nonneg fun _ => by positivity) fun j _ => half η (y j) ρ k h

section torus
variable {q : ℝ} {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] {u t : ℕ}

theorem lift (x : AddCircle q) : ∃ a : ℝ, (a : AddCircle q) = x ∧ |a| = ‖x‖ := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    refine ⟨a - round (q⁻¹ * a) * q, ?_, (AddCircle.norm_eq q).symm⟩
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

/-- g = min(1, 2^k · min over columns c of G_r(centred column c)) on (R/qZ)^(u × C); Z_q is the subgroup of integer classes. -/
noncomputable def g (k : ℕ) (r : ℝ) (y : Fin u → C → AddCircle q) : ℝ :=
  univ.inf' univ_nonempty fun c => pot k r fun j => ‖y j c‖
/-- y + ρ η -/
noncomputable def step (y : Fin u → C → AddCircle q) (η : Fin t → C → AddCircle q) (ρ : Fin u → Fin t → Coin) :
    Fin u → C → AddCircle q := fun j c => y j c + ∑ i, cb (ρ j i) • η i c

theorem g_le (k : ℕ) (r : ℝ) (y : Fin u → C → AddCircle q) (c : C) : g k r y ≤ pot k r fun j => ‖y j c‖ :=
  inf'_le _ (mem_univ c)
theorem g_mem (k : ℕ) (r : ℝ) (y : Fin u → C → AddCircle q) : 0 ≤ g k r y ∧ g k r y ≤ 1 :=
  ⟨le_inf' _ _ fun _ _ => pot_nonneg _ _ _, (g_le k r y (Classical.arbitrary C)).trans (pot_le _ _ _)⟩

theorem col_bd (ξ : Fin u → C → AddCircle q) (B : ℝ) (h : ∀ j c, ‖ξ j c‖ ≤ B) (c : C) :
    ∑ j, ‖ξ j c‖^2 ≤ (√u * B)^2 := by
  rw [mul_pow, sq_sqrt (by positivity)]
  refine (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j c) 2).trans (by simp)

theorem g_shift (k : ℕ) (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) (y ξ : Fin u → C → AddCircle q) (h : ∀ j c, ‖ξ j c‖ ≤ B) :
    g k r y ≤ g k (r + √u * B) (y + ξ) :=
  le_inf' _ _ fun c _ => (g_le k r y c).trans (pot_shift k r _ hr (by positivity) _ _ (fun j => ‖ξ j c‖)
    (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (col_bd ξ B h c))

/-- either nothing wraps in the minimising column, or every outcome is far -/
theorem unwrap (k : ℕ) (r r0 R : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R) (hq0 : 0 < q) (hq : (4 * t + 1) * R ≤ q)
    (y : Fin u → C → AddCircle q) (η : Fin t → C → AddCircle q) (hη : ∀ i c, ‖η i c‖ ≤ R) :
    (∀ ρ, g k r (step y η ρ) ≤ far k r0 R) ∨ ∃ (a : Fin u → ℝ) (e : Fin t → ℝ), g k r y = pot k r a ∧
      ∀ ρ, g k r (step y η ρ) ≤ pot k r fun j => a j + z e (ρ j) := by
  obtain ⟨c, -, hc⟩ := exists_mem_eq_inf' (univ_nonempty (α := C)) fun c => pot k r fun j => ‖y j c‖
  choose a ha ha' using fun j => lift (y j c)
  choose e he he' using fun i => lift (η i c)
  have zb : ∀ ω, |z e ω| ≤ t * R := fun ω => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => R) fun i _ => ?_).trans (by simp))
    have : |(cb (ω i) : ℝ)| ≤ 1 := by exact_mod_cast cb_abs (ω i)
    rw [abs_mul, he']; nlinarith [hη i c, norm_nonneg (η i c), abs_nonneg (cb (ω i) : ℝ)]
  have zc : ∀ ω, ((z e ω : ℝ) : AddCircle q) = ∑ i, cb (ω i) • η i c := fun ω => by
    simp only [z, ← he, ← zsmul_eq_mul, ← AddCircle.coe_zsmul]
    exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples q)) _ _
  by_cases w : ∀ j, |a j| + t * R ≤ q / 2
  · refine Or.inr ⟨a, e, ?_, fun ρ => (g_le _ _ _ c).trans (le_of_eq ?_)⟩
    · rw [g, hc]; simp only [pot, ← ha', sq_abs]
    · have : ∀ j, ‖step y η ρ j c‖ = |a j + z e (ρ j)| := fun j => by
        rw [step, ← zc, ← ha, ← AddCircle.coe_add, AddCircle.norm_coe_eq_abs_iff _ hq0.ne', abs_of_pos hq0]
        linarith [abs_add_le (a j) (z e (ρ j)), zb (ρ j), w j]
      simp only [pot, this, sq_abs]
  · push Not at w
    obtain ⟨j, w⟩ := w
    refine Or.inl fun ρ => (g_le _ _ _ c).trans (pot_far k r r0 R hr h0 hR _ j ?_)
    have n : ‖∑ i, cb (ρ j i) • η i c‖ ≤ t * R := by
      rw [← zc]; exact (QuotientAddGroup.norm_mk_le_norm).trans (zb _)
    have := norm_sub_le (step y η ρ j c) (∑ i, cb (ρ j i) • η i c)
    rw [step, add_sub_cancel_right, ← ha'] at this
    simp only [step]; linarith

/-- large noise: if some entry of η exceeds R, the average potential is at most (1/2)^u + far -/
theorem walk_large_noise (k : ℕ) (r r0 R : ℝ) (hr : 0 < r) (h0 : r ≤ r0) (hR : 0 ≤ R)
    (y : Fin u → C → AddCircle q) (η : Fin t → C → AddCircle q) (hη : ¬ ∀ i c, ‖η i c‖ ≤ R) :
    (av fun ρ => g k r (step y η ρ)) ≤ (1/2)^u + far k r0 R := by
  push Not at hη
  obtain ⟨i, c, h⟩ := hη
  have a := half_all (fun i => η i c) (fun j => y j c) (R / 2) i (by linarith)
  rw [Fintype.card_fin] at a
  refine le_trans ?_ (add_le_add a (av_const (Ω := Fin u → Fin t → Coin) _).le)
  rw [← av_add]; refine av_mono fun ρ => ?_
  have f0 : 0 ≤ far k r0 R := by unfold far; positivity
  split_ifs with w
  · linarith [(g_mem k r (step y η ρ)).2]
  · push Not at w
    obtain ⟨j, w⟩ := w
    rw [zero_add]; exact (g_le _ _ _ c).trans (pot_far k r r0 R hr h0 hR _ j w.le)

/-- large_shift_rare: Δ ∈ T^(t×L) with an entry above Λ ≥ 2ρ; γ ∈ CBD^(C × L). -/
theorem large_shift_rare {L : ℕ} (ρ Λ : ℝ) (h : 2 * ρ ≤ Λ) (y0 : Fin t → C → AddCircle q) (Δ : Fin t → Fin L → AddCircle q)
    (hΔ : ∃ i l, Λ < ‖Δ i l‖) :
    av (fun γ : C → Fin L → Coin => if ∀ i c, ‖y0 i c + ∑ l, cb (γ c l) • Δ i l‖ ≤ ρ then (1:ℝ) else 0) ≤
      (1/2)^Fintype.card C := by
  obtain ⟨i, l, w⟩ := hΔ
  refine le_trans (av_mono fun γ => ?_) (half_all (Δ i) (y0 i) ρ l (by linarith))
  split_ifs with a b
  · exact le_rfl
  · exact absurd (a i) b
  · norm_num
  · exact le_rfl

/-- a short ξ (√u B ≤ r) has full potential -/
theorem short_vector_full (k : ℕ) (r B : ℝ) (hr : 0 < r) (hB : 0 ≤ B) (h : √u * B ≤ r) (ξ : Fin u → C → AddCircle q)
    (hξ : ∀ j c, ‖ξ j c‖ ≤ B) : g k r ξ = 1 :=
  le_antisymm (g_mem _ _ _).2 (le_inf' _ _ fun c _ =>
    (pot_one k r hr _ ((col_bd ξ B hξ c).trans (by gcongr))).ge)
end torus

section zmod
variable (q : ℕ) [NeZero q]
noncomputable def emb : ZMod q →+ AddCircle (q:ℝ) :=
  ZMod.lift q ⟨(QuotientAddGroup.mk' _).comp (Int.castAddHom ℝ), by simp⟩
/-- centred absolute value on Z_q -/
def nrm {q : ℕ} (x : ZMod q) : ℝ := |(x.valMinAbs : ℝ)|
theorem norm_emb (x : ZMod q) : ‖emb q x‖ = nrm x := by
  have p : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  conv_lhs => rw [← ZMod.coe_valMinAbs x, emb, ZMod.lift_coe]
  refine (AddCircle.norm_coe_eq_abs_iff _ p.ne').2 ?_
  have := ZMod.natAbs_valMinAbs_le x
  have h : |x.valMinAbs| * 2 ≤ q := by rw [Int.abs_eq_natAbs]; omega
  have h' : ((|x.valMinAbs| * 2 : ℤ) : ℝ) ≤ ((q:ℤ):ℝ) := by exact_mod_cast h
  rw [abs_of_pos p]; push_cast at h'; simp only [Int.coe_castAddHom]; linarith

/-- matrix of centred binomial coins -/
def cm {a b : Type} (ω : a → b → Coin) : Matrix a b (ZMod q) := fun i j => (cb (ω i j) : ZMod q)
def Box {a b : Type} (B : ℝ) (x : Matrix a b (ZMod q)) : Prop := ∀ i j, nrm (x i j) ≤ B
end zmod
end Walk
