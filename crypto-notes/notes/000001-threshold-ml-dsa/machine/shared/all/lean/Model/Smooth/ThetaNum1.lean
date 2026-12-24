import Model.Smooth.Theta
import Model.Smooth.ExpBounds
set_option linter.unusedSectionVars false
namespace Sm.TN
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp th G

variable {t : ℝ}

theorem isExp' : IsExp exp := ⟨exp_add, add_one_le_exp⟩

theorem symSum_zero (f : Int → ℝ) : symSum 0 f = f 0 := by
  have a : symSum 0 f = sumTo 0 (fun i => f ((i : Int) - ((0 : Nat) : Int))) + f (((0 : Nat) : Int) - ((0 : Nat) : Int)) := by
    unfold symSum; exact sumTo_succ 0 _
  rw [a, sumTo_zero, show (((0 : Nat) : Int) - ((0 : Nat) : Int)) = 0 from rfl]; grind

theorem symSum_succ (N : Nat) (f : Int → ℝ) :
    symSum (N + 1) f = symSum N f + f ((N : Int) + 1) + f (-((N : Int) + 1)) := by
  have a : symSum (N + 1) f = sumTo (2 * N + 1 + 1) (fun i => f ((i : Int) - ((N + 1 : Nat) : Int)))
      + f (((2 * N + 1 + 1 : Nat) : Int) - ((N + 1 : Nat) : Int)) := by
    unfold symSum; rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 by omega]; exact sumTo_succ _ _
  have b : sumTo (2 * N + 1 + 1) (fun i => f ((i : Int) - ((N + 1 : Nat) : Int)))
      = f (((0 : Nat) : Int) - ((N + 1 : Nat) : Int))
        + sumTo (2 * N + 1) (fun i => f (((i + 1 : Nat) : Int) - ((N + 1 : Nat) : Int))) := sumTo_succ' _ _
  have c : sumTo (2 * N + 1) (fun i => f (((i + 1 : Nat) : Int) - ((N + 1 : Nat) : Int))) = symSum N f := by
    unfold symSum; exact sumTo_congr (fun i _ => by congr 1; omega)
  have d : f (((2 * N + 1 + 1 : Nat) : Int) - ((N + 1 : Nat) : Int)) = f ((N : Int) + 1) := by congr 1; omega
  have e : f (((0 : Nat) : Int) - ((N + 1 : Nat) : Int)) = f (-((N : Int) + 1)) := by congr 1
  rw [a, b, c, d, e]; grind

theorem cast_succ_int (N : Nat) : ((((N : Int) + 1 : Int)) : ℝ) = (N : ℝ) + 1 := by
  rw [Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_one]

theorem cast_succ (N : Nat) : ((N + 1 : Nat) : ℝ) = (N : ℝ) + 1 := by rw [cast_add, cast_one]

noncomputable def pt (t : ℝ) : Nat → ℝ
  | 0 => 1
  | n + 1 => pt t n + 2 * rho t ((n + 1 : Nat) : ℝ)

theorem pt_succ (t : ℝ) (n : Nat) : pt t (n + 1) = pt t n + 2 * rho t ((n + 1 : Nat) : ℝ) := rfl

theorem sym_pt (t : ℝ) (N : Nat) : symSum N (fun k : Int => rho t ((k : ℝ) - 0)) = pt t N := by
  induction N with
  | zero =>
    rw [symSum_zero]
    show rho t (((0 : Int) : ℝ) - 0) = 1
    rw [Ring.intCast_zero, show (0 : ℝ) - 0 = 0 by grind, rho_zero]
  | succ N ih =>
    have e1 : ((((N : Int) + 1 : Int)) : ℝ) - 0 = ((N + 1 : Nat) : ℝ) := by rw [cast_succ_int, cast_succ]; grind
    have e2 : (((-((N : Int) + 1) : Int)) : ℝ) - 0 = -((N + 1 : Nat) : ℝ) := by
      rw [Ring.intCast_neg, cast_succ_int, cast_succ]; grind
    rw [symSum_succ, ih, pt_succ]
    show pt t N + rho t (((((N : Int) + 1 : Int)) : ℝ) - 0) + rho t ((((-((N : Int) + 1) : Int)) : ℝ) - 0) = _
    rw [e1, e2, rho_neg]; grind

noncomputable def uu (t : ℝ) (n : Nat) : ℝ := exp (-((2 * (n : ℝ) + 1) / (2 * t)))

theorem uu_pos (t : ℝ) (n : Nat) : 0 < uu t n := exp_pos _

theorem rho_succ (t : ℝ) (n : Nat) : rho t ((n + 1 : Nat) : ℝ) = rho t (n : ℝ) * uu t n := by
  unfold rho uu
  rw [← exp_add, cast_succ]; congr 1
  simp only [Field.div_eq_mul_inv]
  generalize (2 * t)⁻¹ = j
  grind

theorem uu_succ (t : ℝ) (n : Nat) : uu t (n + 1) = uu t n * exp (-(1 / t)) := by
  have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  unfold uu
  rw [← exp_add, cast_succ]; congr 1
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  generalize t⁻¹ = j
  generalize (2 : ℝ)⁻¹ = i at *
  grind

theorem uu_anti (ht : 0 < t) {a b : Nat} (h : a ≤ b) : uu t b ≤ uu t a := by
  have h1 : (a : ℝ) ≤ (b : ℝ) := cast_le h
  have h2 : (0 : ℝ) ≤ (2 * t)⁻¹ := Noise.inv_nonneg' (by grind)
  have h3 := Noise.mul_le_right h2 (show 2 * (a : ℝ) + 1 ≤ 2 * (b : ℝ) + 1 by grind)
  unfold uu
  apply exp_le_exp
  simp only [Field.div_eq_mul_inv]
  grind

theorem pt_mono (t : ℝ) (a b : Nat) : pt t a ≤ pt t (a + b) := by
  induction b with
  | zero => exact Std.le_refl _
  | succ b ih => rw [← Nat.add_assoc, pt_succ]; have := rho_pos t ((a + b + 1 : Nat) : ℝ); grind

theorem pt_le (ht : 0 < t) (K : Nat) {r B : ℝ} (hr : uu t K ≤ r) (h1 : r < 1)
    (hB : 2 * rho t (K : ℝ) * r ≤ (1 - r) * B) (n : Nat) : pt t n ≤ pt t K + B := by
  have r0 : 0 < r := by have := uu_pos t K; grind
  have far : ∀ m, (1 - r) * pt t (K + m) + 2 * rho t ((K + m : Nat) : ℝ) * r ≤ (1 - r) * pt t K + 2 * rho t (K : ℝ) * r := by
    intro m
    induction m with
    | zero => exact Std.le_refl _
    | succ m ih =>
      have a := rho_succ t (K + m)
      have b := uu_anti ht (show K ≤ K + m by omega)
      have c := Noise.mul_le_left (Std.le_of_lt (rho_pos t ((K + m : Nat) : ℝ))) (Std.le_trans b hr)
      rw [← a] at c
      rw [← Nat.add_assoc, pt_succ]
      generalize rho t ((K + m + 1 : Nat) : ℝ) = x at *
      generalize rho t ((K + m : Nat) : ℝ) = y at *
      grind
  have a := pt_mono t n K
  have b := far n
  have c := Noise.mul_pos' (rho_pos t ((K + n : Nat) : ℝ)) r0
  rw [Nat.add_comm n K] at a
  refine Std.le_trans a (Noise.le_of_mul_le (c := 1 - r) (by grind) ?_)
  generalize rho t ((K + n : Nat) : ℝ) = y at *
  grind

theorem pt_le_th (ht : 0 < t) (n : Nat) : pt t n ≤ th t 0 := by
  rw [← sym_pt]; exact (th_hasSum ht 0).ub.symSum_le n

theorem th_le_of_pt (ht : 0 < t) {U : ℝ} (h : ∀ n, pt t n ≤ U) : th t 0 ≤ U :=
  (th_hasSum ht 0).least U (sumLe_int (fun _ => Std.le_of_lt (rho_pos _ _)) (fun N => by rw [sym_pt]; exact h N))

theorem th_le_pt (ht : 0 < t) (K : Nat) {r B : ℝ} (hr : uu t K ≤ r) (h1 : r < 1)
    (hB : 2 * rho t (K : ℝ) * r ≤ (1 - r) * B) : th t 0 ≤ pt t K + B := th_le_of_pt ht (pt_le ht K hr h1 hB)

noncomputable def ph (t : ℝ) : Nat → ℝ
  | 0 => 0
  | n + 1 => ph t n + rho t ((n : ℝ) + 1 / 2)

theorem ph_succ (t : ℝ) (n : Nat) : ph t (n + 1) = ph t n + rho t ((n : ℝ) + 1 / 2) := rfl

theorem sym_ph (t : ℝ) (N : Nat) : symSum N (fun k : Int => rho t ((k : ℝ) - 1 / 2)) = ph t N + ph t (N + 1) := by
  induction N with
  | zero =>
    rw [symSum_zero, ph_succ]
    show rho t (((0 : Int) : ℝ) - 1 / 2) = 0 + (0 + rho t (((0 : Nat) : ℝ) + 1 / 2))
    rw [Ring.intCast_zero, cast_zero, show (0 : ℝ) - 1 / 2 = -(0 + 1 / 2) by grind, rho_neg]; grind
  | succ N ih =>
    have e1 : ((((N : Int) + 1 : Int)) : ℝ) - 1 / 2 = (N : ℝ) + 1 / 2 := by rw [cast_succ_int]; grind
    have e2 : (((-((N : Int) + 1) : Int)) : ℝ) - 1 / 2 = -(((N + 1 : Nat) : ℝ) + 1 / 2) := by
      rw [Ring.intCast_neg, cast_succ_int, cast_succ]; grind
    rw [symSum_succ, ih, ph_succ t (N + 1), ph_succ t N]
    show ph t N + (ph t N + rho t ((N : ℝ) + 1 / 2)) + rho t (((((N : Int) + 1 : Int)) : ℝ) - 1 / 2)
      + rho t ((((-((N : Int) + 1) : Int)) : ℝ) - 1 / 2) = _
    rw [e1, e2, rho_neg]; grind

theorem rho_half_step (ht : 0 < t) (n : Nat) :
    rho t (((n + 1 : Nat) : ℝ) + 1 / 2) ≤ rho t ((n : ℝ) + 1 / 2) * exp (-(1 / t)) := by
  have h2 : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := Field.mul_inv_cancel (by grind)
  have h3 := Noise.mul_nonneg' (cast_nonneg (K := ℝ) n) (Noise.inv_nonneg' (Std.le_of_lt ht))
  unfold rho
  rw [← exp_add, cast_succ]
  apply exp_le_exp
  simp only [Field.div_eq_mul_inv, Field.inv_mul]
  generalize t⁻¹ = j at *
  have e : -(((n : ℝ) + 1 + 1 * (2 : ℝ)⁻¹) * ((n : ℝ) + 1 + 1 * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹ * j))
      = -(((n : ℝ) + 1 * (2 : ℝ)⁻¹) * ((n : ℝ) + 1 * (2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹ * j)) + -(1 * j) - (n : ℝ) * j := by
    generalize (2 : ℝ)⁻¹ = i at *
    grind
  rw [e]; grind

theorem ph_le (ht : 0 < t) {e' : ℝ} (he' : exp (-(1 / t)) ≤ e') (n : Nat) :
    (1 - e') * ph t n + rho t ((n : ℝ) + 1 / 2) ≤ rho t (((0 : Nat) : ℝ) + 1 / 2) := by
  induction n with
  | zero => show (1 - e') * 0 + _ ≤ _; grind
  | succ n ih =>
    have a := rho_half_step ht n
    have b := Noise.mul_le_left (Std.le_of_lt (rho_pos t ((n : ℝ) + 1 / 2))) he'
    rw [ph_succ]
    generalize rho t (((n + 1 : Nat) : ℝ) + 1 / 2) = x at *
    generalize rho t ((n : ℝ) + 1 / 2) = y at *
    grind

theorem th_half (ht : 0 < t) {e e' B : ℝ} (he : exp (-(1 / (8 * t))) ≤ e) (he' : exp (-(1 / t)) ≤ e')
    (h1 : e' < 1) (hB : 2 * e ≤ (1 - e') * B) : th t (1 / 2) ≤ B := by
  have r0 : rho t (((0 : Nat) : ℝ) + 1 / 2) = exp (-(1 / (8 * t))) := by
    have : t ≠ 0 := by grind
    unfold rho; rw [cast_zero]; congr 1; grind
  refine (th_hasSum ht (1 / 2)).least B (sumLe_int (fun _ => Std.le_of_lt (rho_pos _ _)) (fun N => ?_))
  rw [sym_ph]
  have a := ph_le ht he' N
  have b := ph_le ht he' (N + 1)
  have c := rho_pos t ((N : ℝ) + 1 / 2)
  have d := rho_pos t (((N + 1 : Nat) : ℝ) + 1 / 2)
  rw [r0] at a b
  apply Noise.le_of_mul_le (c := 1 - e') (by grind)
  generalize rho t (((N + 1 : Nat) : ℝ) + 1 / 2) = x at *
  generalize rho t ((N : ℝ) + 1 / 2) = y at *
  grind

def itr (Sc q r up : Nat) : Nat → Nat × Nat × Nat
  | 0 => (Sc, r, Sc)
  | n + 1 => match itr Sc q r up n with
    | (p, u, s) => (p * u / Sc + up, u * q / Sc + up, s + 2 * (p * u / Sc + up))

theorem itr_succ (Sc q r up n : Nat) : itr Sc q r up (n + 1) =
    ((itr Sc q r up n).1 * (itr Sc q r up n).2.1 / Sc + up, (itr Sc q r up n).2.1 * q / Sc + up,
      (itr Sc q r up n).2.2 + 2 * ((itr Sc q r up n).1 * (itr Sc q r up n).2.1 / Sc + up)) := rfl

theorem enc_itr {Sc ql qh rl rh : Nat} (hS : 0 < Sc) (hq : Enc Sc (exp (-(1 / t))) ql qh) (hr : Enc Sc (uu t 0) rl rh)
    (n : Nat) : Enc Sc (rho t (n : ℝ)) (itr Sc ql rl 0 n).1 (itr Sc qh rh 1 n).1 ∧
      Enc Sc (uu t n) (itr Sc ql rl 0 n).2.1 (itr Sc qh rh 1 n).2.1 ∧
      Enc Sc (pt t n) (itr Sc ql rl 0 n).2.2 (itr Sc qh rh 1 n).2.2 := by
  induction n with
  | zero =>
    have one : Enc Sc (1 : ℝ) Sc Sc := ⟨by grind, by grind⟩
    refine ⟨?_, hr, one⟩
    rw [cast_zero, rho_zero]; exact one
  | succ n ih =>
    have a := Enc.mul hS ih.1 ih.2.1
    have b := Enc.mul hS ih.2.1 hq
    rw [← rho_succ] at a
    rw [← uu_succ] at b
    rw [itr_succ, itr_succ]
    refine ⟨a, b, ?_⟩
    have c := ih.2.2
    constructor
    · show (((itr Sc ql rl 0 n).2.2 + 2 * ((itr Sc ql rl 0 n).1 * (itr Sc ql rl 0 n).2.1 / Sc) : Nat) : ℝ) ≤ _
      rw [pt_succ, cast_add, cast_mul, cast_ofNat 2]; have := a.1; have := c.1; grind
    · show _ ≤ (((itr Sc qh rh 1 n).2.2 + 2 * ((itr Sc qh rh 1 n).1 * (itr Sc qh rh 1 n).2.1 / Sc + 1) : Nat) : ℝ)
      rw [cast_add, cast_mul, cast_ofNat 2, pt_succ]; have := a.2; have := c.2; grind

def loT (Sc k a b K : Nat) : Nat × Nat × Nat := itr Sc (negLo Sc k b a) (negLo Sc k b (2 * a)) 0 K
def hiT (Sc k a b K : Nat) : Nat × Nat × Nat := itr Sc (negHi Sc k b a) (negHi Sc k b (2 * a)) 1 K
def thLo (Sc k a b K : Nat) : Nat := (loT Sc k a b K).2.2
def thHi (Sc k a b K : Nat) : Nat := (hiT Sc k a b K).2.2 + 2 * (hiT Sc k a b K).1

theorem enc_th {Sc k a b K : Nat} (hS : 0 < Sc) (ha : 0 < a) (hb : 0 < b) (h1 : b ≤ a * 2 ^ k)
    (h2 : 2 * (hiT Sc k a b K).2.1 ≤ Sc) :
    Enc Sc (th ((a : ℝ) / (b : ℝ)) 0) (thLo Sc k a b K) (thHi Sc k a b K) := by
  have pa : (0 : ℝ) < (a : ℝ) := cast_pos ha
  have pb : (0 : ℝ) < (b : ℝ) := cast_pos hb
  have pS : (0 : ℝ) < (Sc : ℝ) := cast_pos hS
  have na : (a : ℝ) ≠ 0 := by grind
  have nb : (b : ℝ) ≠ 0 := by grind
  have ht : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by
    rw [Field.div_eq_mul_inv]; exact Noise.mul_pos' pa (Noise.inv_pos' pb)
  have q := enc_neg isExp' (S := Sc) (k := k) (a := b) (b := a) hS ha h1
  have r := enc_neg isExp' (S := Sc) (k := k) (a := b) (b := 2 * a) hS (by omega)
    (Nat.le_trans h1 (Nat.mul_le_mul_right _ (by omega)))
  have e1 : (b : ℝ) / (a : ℝ) = 1 / ((a : ℝ) / (b : ℝ)) := by grind
  have e2 : exp (-((b : ℝ) / ((2 * a : Nat) : ℝ))) = uu ((a : ℝ) / (b : ℝ)) 0 := by
    unfold uu; rw [cast_mul, cast_ofNat 2, cast_zero]; congr 1; grind
  rw [e1] at q
  rw [e2] at r
  obtain ⟨x, y, z⟩ := enc_itr hS q r K
  have h3 := cast_le (K := ℝ) h2
  rw [cast_mul, cast_ofNat 2] at h3
  have lo := Noise.mul_le_left (Std.le_of_lt pS) (pt_le_th ht K)
  have uh : uu ((a : ℝ) / (b : ℝ)) K ≤ 1 / 2 := by
    apply Noise.le_of_mul_le pS
    have := y.2
    unfold hiT at h3
    grind
  have hi := Noise.mul_le_left (Std.le_of_lt pS)
    (th_le_pt ht K uh (by grind) (B := 2 * rho ((a : ℝ) / (b : ℝ)) (K : ℝ)) (by grind))
  constructor
  · exact Std.le_trans z.1 lo
  · unfold thHi hiT
    rw [cast_add, cast_mul, cast_ofNat 2]
    have := x.2; have := z.2; grind

end Sm.TN
