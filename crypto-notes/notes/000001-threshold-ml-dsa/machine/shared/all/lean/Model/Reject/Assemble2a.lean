import Model.Reject.Hidden
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub

namespace Asm.Pw

theorem sum5 (f : Nat → ℝ) : sumTo 5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [sumTo_succ, sumTo_succ, sumTo_succ, sumTo_succ, sumTo_succ, sumTo_zero]; grind

theorem prod4 (f : Nat → ℝ) : prodTo 4 f = f 0 * f 1 * f 2 * f 3 := by
  rw [prodTo_succ, prodTo_succ, prodTo_succ, prodTo_succ, prodTo_zero]; grind

def v5 (a0 a1 a2 a3 a4 : ℝ) : Nat → ℝ
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => a4

theorem exp_half_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 138075 / 10 ^ 8) : exp u ≤ 1 + 10014 / 10000 * u := by
  have a := add_one_le_exp (-u)
  have p := exp_pos u
  have m := exp_mul_exp_neg u
  have b := mul_le_left (Std.le_of_lt p) a
  have c := mul_le_left (Std.le_of_lt p) h1
  have d : exp u ≤ 10014 / 10000 := by grind
  have e := mul_le_left h0 d
  grind

theorem exp_685 : exp (685 / 1000) ≤ 2 := by
  have a := (exp_neg_bounds (x := 3425 / 10000) (by grind) (by grind)).1
  have p := exp_pos (3425 / 10000)
  have m := exp_mul_exp_neg (3425 / 10000)
  have b := mul_le_left (Std.le_of_lt p) a
  have d : exp (3425 / 10000) ≤ 141 / 100 := by grind
  have e := Noise.mul_le_mul4 (Std.le_of_lt p) d (Std.le_of_lt p) d
  rw [← exp_add, show (3425 / 10000 + 3425 / 10000 : ℝ) = 685 / 1000 by grind] at e
  grind

theorem exp_le_pow2 {y : ℝ} (m : Nat) (h : y ≤ (m : ℝ) * (685 / 1000)) : exp y ≤ 2 ^ m := by
  have a := exp_le_exp h
  rw [exp_nat_mul] at a
  exact Std.le_trans a (pow_le_pow_left' (Std.le_of_lt (exp_pos _)) exp_685 m)

theorem cosh_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ Bh2) :
    0 ≤ exp s + exp (-s) - 2 ∧ exp s + exp (-s) - 2 ≤ 76367 / 10 ^ 10 := by
  unfold Bh2 at h1
  have a := exp_half_le (u := s / 2) (by grind) (by grind)
  have b := add_one_le_exp (-(s / 2))
  have c := add_one_le_exp (s / 2)
  have d := exp_le_exp (show -(s / 2) ≤ 0 by grind)
  rw [exp_zero] at d
  have m := exp_mul_exp_neg (s / 2)
  have e1 : exp s = exp (s / 2) * exp (s / 2) := by rw [← exp_add]; congr 1; grind
  have e2 : exp (-s) = exp (-(s / 2)) * exp (-(s / 2)) := by rw [← exp_add]; congr 1; grind
  rw [e1, e2]
  generalize exp (s / 2) = X at *
  generalize exp (-(s / 2)) = Y at *
  have D0 : 0 ≤ X - Y := by grind
  have D1 : X - Y ≤ 276344 / 10 ^ 8 := by grind
  have q := Noise.mul_le_mul4 D0 D1 D0 D1
  have q0 := mul_nonneg' D0 D0
  constructor <;> grind

noncomputable def Qf (α : Nat → ℝ) (s : ℝ) : ℝ :=
  sumTo 5 (fun t => sumTo 5 (fun t' => α t * α t' * exp (cs t * cs t' * s)))

theorem Qf_le {α w : Nat → ℝ} {s : ℝ} (h0 : 0 ≤ s)
    (h : ∀ t, t < 5 → ab (α t) * exp (cs t * cs t * s / 2) ≤ w t) : ab (Qf α s) ≤ sumTo 5 w * sumTo 5 w := by
  have nn : ∀ t, 0 ≤ ab (α t) * exp (cs t * cs t * s / 2) := fun t =>
    mul_nonneg' (ab_nonneg _) (Std.le_of_lt (exp_pos _))
  refine Std.le_trans (ab_sumTo _ _) ?_
  rw [← sumTo_mul_right]
  apply sumTo_le; intro t ht
  refine Std.le_trans (ab_sumTo _ _) ?_
  rw [← sumTo_mul_left]
  apply sumTo_le; intro t' ht'
  refine Std.le_trans ?_ (Noise.mul_le_mul4 (nn t) (h t ht) (nn t') (h t' ht'))
  have e : exp (cs t * cs t' * s) ≤ exp (cs t * cs t * s / 2) * exp (cs t' * cs t' * s / 2) := by
    rw [← exp_add]; apply exp_le_exp
    have := mul_nonneg' (sq_nn (cs t - cs t')) h0
    grind
  rw [ab_mul, ab_mul, ab_of_nonneg (Std.le_of_lt (exp_pos _))]
  have k := mul_le_left (mul_nonneg' (ab_nonneg (α t)) (ab_nonneg (α t'))) e
  grind

theorem Qf_sym (a0 a1 s : ℝ) :
    Qf (v5 a0 a1 a1 0 0) s = a0 * a0 + 4 * (a0 * a1) + 2 * (a1 * a1) * (exp s + exp (-s)) := by
  have z1 : ∀ c : ℝ, exp (0 * c * s) = 1 := fun c => by rw [show 0 * c * s = 0 by grind, exp_zero]
  have z2 : ∀ c : ℝ, exp (c * 0 * s) = 1 := fun c => by rw [show c * 0 * s = 0 by grind, exp_zero]
  have p1 : exp (1 * 1 * s) = exp s := by congr 1; grind
  have p2 : exp (-1 * -1 * s) = exp s := by congr 1; grind
  have n1 : exp (1 * -1 * s) = exp (-s) := by congr 1; grind
  have n2 : exp (-1 * 1 * s) = exp (-s) := by congr 1; grind
  unfold Qf
  simp only [sum5, v5, cs, z1, z2, p1, p2, n1, n2]
  grind

theorem exp_cs {s : ℝ} (h1 : s ≤ Bh2) :
    exp (cs 0 * cs 0 * s / 2) ≤ 2 ∧ exp (cs 1 * cs 1 * s / 2) ≤ 2 ∧ exp (cs 2 * cs 2 * s / 2) ≤ 2 ∧
    exp (cs 3 * cs 3 * s / 2) ≤ 65536 ∧ exp (cs 4 * cs 4 * s / 2) ≤ 140737488355328 := by
  unfold Bh2 at h1
  have c1 : ((1 : Nat) : ℝ) = 1 := Noise.cast_one
  have c16 : ((16 : Nat) : ℝ) = 16 := Noise.cast_lit 16
  have c47 : ((47 : Nat) : ℝ) = 47 := Noise.cast_lit 47
  simp only [cs]
  have a0 := exp_le_pow2 (y := 0 * 0 * s / 2) 1 (by rw [c1]; grind)
  have a1 := exp_le_pow2 (y := 1 * 1 * s / 2) 1 (by rw [c1]; grind)
  have a2 := exp_le_pow2 (y := -1 * -1 * s / 2) 1 (by rw [c1]; grind)
  have a3 := exp_le_pow2 (y := 87 * 87 * s / 2) 16 (by rw [c16]; grind)
  have a4 := exp_le_pow2 (y := -152 * -152 * s / 2) 47 (by rw [c47]; grind)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

noncomputable def A3 (s i : ℝ) : ℝ := Ch * exp (r2 * (87 * (87 - 1)) * s / 2) * i
noncomputable def A4 (s i : ℝ) : ℝ := Cl * exp (r2 * (-152 * (-152 - 1)) * s / 2) * i

theorem A_range {s i : ℝ} (h1 : s ≤ Bh2) (i0 : 0 ≤ i) (i1 : i ≤ 25446 / 10000) :
    (0 ≤ A3 s i ∧ A3 s i ≤ 62 / 10 ^ 17) ∧ (0 ≤ A4 s i ∧ A4 s i ≤ 1 / 10 ^ 43) := by
  unfold Bh2 at h1
  have c15 : ((15 : Nat) : ℝ) = 15 := Noise.cast_lit 15
  have c47 : ((47 : Nat) : ℝ) = 47 := Noise.cast_lit 47
  have a3 := exp_le_pow2 (y := r2 * (87 * (87 - 1)) * s / 2) 15 (by rw [c15]; unfold r2; grind)
  have a4 := exp_le_pow2 (y := r2 * (-152 * (-152 - 1)) * s / 2) 47 (by rw [c47]; unfold r2; grind)
  have p3 := Std.le_of_lt (exp_pos (r2 * (87 * (87 - 1)) * s / 2))
  have p4 := Std.le_of_lt (exp_pos (r2 * (-152 * (-152 - 1)) * s / 2))
  have b3 := Noise.mul_le_mul4 p3 a3 i0 i1
  have b4 := Noise.mul_le_mul4 p4 a4 i0 i1
  have n3 := mul_nonneg' p3 i0
  have n4 := mul_nonneg' p4 i0
  unfold A3 A4 Ch Cl
  generalize exp (r2 * (87 * (87 - 1)) * s / 2) = X at *
  generalize exp (r2 * (-152 * (-152 - 1)) * s / 2) = Y at *
  rw [Semiring.mul_assoc, Semiring.mul_assoc]
  generalize X * i = U at *
  generalize Y * i = V at *
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind

theorem inv_range {p : ℝ} (h0 : 1 / 2 ≤ p) (h1 : p ≤ pmax) :
    (1 - p) * (1 - p)⁻¹ = 1 ∧ 2 ≤ (1 - p)⁻¹ ∧ (1 - p)⁻¹ ≤ 25446 / 10000 := by
  unfold pmax at h1
  have m := Field.mul_inv_cancel (a := 1 - p) (by grind)
  have ip := Std.le_of_lt (Noise.inv_pos' (a := 1 - p) (by grind))
  have a := mul_le_left ip h0
  have b := mul_le_left ip h1
  generalize (1 - p)⁻¹ = i at *
  refine ⟨m, ?_, ?_⟩ <;> grind

theorem prod_ite {F : Nat → ℝ} {a b : ℝ} {i : Nat} (hi : i < 4) (h0 : ∀ j, j < 4 → 0 ≤ F j)
    (h : ∀ j, j < 4 → F j ≤ if j = i then a else b) : prodTo 4 F ≤ a * (b * b * b) := by
  refine Std.le_trans (prodTo_le h0 h) ?_
  rw [prod4]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp <;> grind

theorem ipb_nonneg (j : Nat) (a : Nat → ℝ) : 0 ≤ ipb j a a := sumTo_nonneg (fun _ _ => sq_nn _)

end Asm.Pw
end Rej
