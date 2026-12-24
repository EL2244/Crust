import Model.Lighter.TeNum
import Model.Lighter.TeLaw
import Model.Lighter.TeMgf
/-! The envelope of the shortfall: a sum of exponentials in θ₁, θ₂. -/
set_option exponentiation.threshold 600
namespace Lighter.Te
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
variable {R : Row} {T : Cert}
def one (k1 k2 k3 : Nat) (r : Nat) : Int := if r = 0 then k1 else if r = 1 then -(k2 : Int) else k3
def exs (x k1 k2 k3 : Nat) (t : Nat) : Int × Int :=
  if t < x + 1 then (t, (x - t : Nat)) else if t - (x + 1) < 3 then (one k1 k2 k3 (t - (x + 1)), 0) else (0, one k1 k2 k3 (t - (x + 1) - 3))
noncomputable def cS (R : Row) (T : Cert) (k1 k2 k3 r : Nat) : ℝ :=
  if r = 0 then ofRat (kap * (T.Kl * Cx k1)) * exp (ofRat (y1 R k1)) else if r = 1 then ofRat (kap * T.Kl) * exp (ofRat (y2 R k2))
  else ofRat (kap * T.Ku) * exp (ofRat (y3 R k3))
noncomputable def cfs (R : Row) (T : Cert) (l : List Nat) (x k1 k2 k3 t : Nat) : ℝ :=
  if t < x + 1 then ofRat (aB R x) * exp (ofRat (yB R x)) * cB (thOf l) x t else cS R T k1 k2 k3 ((t - (x + 1)) % 3)
theorem sum_env (x : Nat) (f : Nat → ℝ) : sumTo (x + 7) f = sumTo (x + 1) f + (f (x + 1) + f (x + 2) + f (x + 3)) + (f (x + 4) + f (x + 5) + f (x + 6)) := by
  rw [sumTo_succ (x + 6), sumTo_succ (x + 5), sumTo_succ (x + 4), sumTo_succ (x + 3), sumTo_succ (x + 2), sumTo_succ (x + 1)]; grind
theorem exs_at (x k1 k2 k3 : Nat) : exs x k1 k2 k3 (x + 1) = ((k1 : Int), 0) ∧ exs x k1 k2 k3 (x + 2) = (-(k2 : Int), 0) ∧ exs x k1 k2 k3 (x + 3) = ((k3 : Int), 0) ∧
    exs x k1 k2 k3 (x + 4) = (0, (k1 : Int)) ∧ exs x k1 k2 k3 (x + 5) = (0, -(k2 : Int)) ∧ exs x k1 k2 k3 (x + 6) = (0, (k3 : Int)) := by
  have e : ∀ j, x + (j + 1) - (x + 1) = j := fun j => by omega
  have n : ∀ j, ¬ x + (j + 1) < x + 1 := fun j => by omega
  unfold exs
  rw [if_neg (n 0), if_neg (n 1), if_neg (n 2), if_neg (n 3), if_neg (n 4), if_neg (n 5), e 0, e 1, e 2, e 3, e 4, e 5]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem cfs_at (R : Row) (T : Cert) (l : List Nat) (x k1 k2 k3 : Nat) (j : Nat) : cfs R T l x k1 k2 k3 (x + (j + 1)) = cS R T k1 k2 k3 (j % 3) := by
  unfold cfs; rw [if_neg (by omega), show x + (j + 1) - (x + 1) = j by omega]
theorem exs_lt {x t : Nat} (k1 k2 k3 : Nat) (h : t < x + 1) : exs x k1 k2 k3 t = ((t : Int), ((x - t : Nat) : Int)) := by unfold exs; rw [if_pos h]
theorem cfs_lt (R : Row) (T : Cert) (l : List Nat) {x t : Nat} (k1 k2 k3 : Nat) (h : t < x + 1) :
    cfs R T l x k1 k2 k3 t = ofRat (aB R x) * exp (ofRat (yB R x)) * cB (thOf l) x t := by unfold cfs; rw [if_pos h]
theorem Cx_nonneg (x : Nat) : 0 ≤ Cx x := Skel.div_nonneg' Rat.natCast_nonneg Rat.natCast_nonneg
theorem c0_nonneg (R : Row) : 0 ≤ R.c0 := Skel.div_nonneg' Rat.natCast_nonneg (by decide +kernel)
theorem kap_pos : (0 : Rat) ≤ kap := by decide +kernel
theorem aB_nonneg (R : Row) (x : Nat) : 0 ≤ aB R x :=
  Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (Cx_nonneg x)
    (Rat.pow_nonneg (Rat.mul_nonneg (by decide +kernel) (c0_nonneg R))))) kap_pos
theorem exp_nn (a : ℝ) : 0 ≤ exp a := Std.le_of_lt (exp_pos a)
theorem cS_nonneg (R : Row) (hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku) (k1 k2 k3 r : Nat) : 0 ≤ cS R T k1 k2 k3 r := by
  unfold cS; split
  · exact mul_nonneg' (ofRat_nonneg (Rat.mul_nonneg kap_pos (Rat.mul_nonneg hK.1 (Cx_nonneg _)))) (exp_nn _)
  split
  · exact mul_nonneg' (ofRat_nonneg (Rat.mul_nonneg kap_pos hK.1)) (exp_nn _)
  · exact mul_nonneg' (ofRat_nonneg (Rat.mul_nonneg kap_pos hK.2)) (exp_nn _)
theorem cfs_nonneg (R : Row) (hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku) (l : List Nat) (x k1 k2 k3 t : Nat) : 0 ≤ cfs R T l x k1 k2 k3 t := by
  unfold cfs; split
  · exact mul_nonneg' (mul_nonneg' (ofRat_nonneg (aB_nonneg R x)) (exp_nn _)) (cB_nonneg l x t)
  · exact cS_nonneg R hK _ _ _ _
/-- The integer exponent against θ. -/
structure Link (R : Row) (t : Int) (θ : ℝ) : Prop where
  ex : ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ ≤ 1 / 100 ∧ θ = (t : ℝ) / ofRat R.Lp - ξ / (2 * 16291530649)
theorem kap_cast : ofRat kap = 1 + 1 / 2 ^ 30 := by
  unfold kap; rw [Real.ofRat_add, Real.ofRat_div, Real.ofRat_pow]; rfl
theorem pw_link {t t' : Int} {θ θ' : ℝ} (h : Link R t θ) (h' : Link R t' θ') (e e' y : Int) (he : e ≤ 500) (he' : e' ≤ 500) :
    R.pw ((y + (e * t + e' * t') : Int) : ℝ) ≤ ofRat kap * exp (ofRat ((y : Rat) / R.Lp)) * exp ((e : ℝ) * θ + (e' : ℝ) * θ') := by
  obtain ⟨ξ, a0, a1, rfl⟩ := h.ex
  obtain ⟨ξ', b0, b1, rfl⟩ := h'.ex
  have c : (e : ℝ) ≤ 500 := Sm.W.intCast_le he
  have c' : (e' : ℝ) ≤ 500 := Sm.W.intCast_le he'
  have m := mul_le_right a0 c
  have m' := mul_le_right b0 c'
  have s : exp (1 / 2 ^ 31 : ℝ) ≤ 1 + 1 / 2 ^ 30 := by
    have := dl_exp_small (y := 1 / 2 ^ 31) (by grind) (by grind); grind
  rw [kap_cast, Real.ofRat_div, Real.ofRat_intCast, Semiring.mul_assoc, ← exp_add]
  refine Std.le_trans ?_ (mul_le_right (exp_nn _) s)
  rw [← exp_add]
  unfold Row.pw
  refine exp_le_exp ?_
  rw [Ring.intCast_add, Ring.intCast_add, Ring.intCast_mul, Ring.intCast_mul]
  simp only [Field.div_eq_mul_inv]
  generalize (ofRat R.Lp)⁻¹ = z
  grind
theorem link_zero (R : Row) : Link R 0 0 := ⟨0, by grind, by grind, by rw [Ring.intCast_zero]; simp only [Field.div_eq_mul_inv]; grind⟩
theorem pw_one {t : Int} {θ : ℝ} (h : Link R t θ) (e y : Int) (he : e ≤ 500) :
    R.pw ((y + e * t : Int) : ℝ) ≤ ofRat kap * exp (ofRat ((y : Rat) / R.Lp)) * exp ((e : ℝ) * θ) := by
  have := pw_link h (link_zero R) e 0 y he (by decide)
  rw [show y + (e * t + 0 * 0) = y + e * t by omega, show (e : ℝ) * θ + ((0 : Int) : ℝ) * 0 = (e : ℝ) * θ by grind] at this
  exact this
theorem sing_le (hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku) {t : Int} {θ : ℝ} (h : Link R t θ) {k1 k2 k3 : Nat} (h1 : k1 ≤ 500) (h3 : k3 ≤ 500) :
    R.sing T.Ku T.Kl k1 k2 k3 t ≤ cS R T k1 k2 k3 0 * exp (((k1 : Int) : ℝ) * θ) + cS R T k1 k2 k3 1 * exp (((-(k2 : Int) : Int) : ℝ) * θ)
      + cS R T k1 k2 k3 2 * exp (((k3 : Int) : ℝ) * θ) := by
  have a := mul_le_left (ofRat_nonneg (Rat.mul_nonneg hK.1 (Cx_nonneg k1))) (pw_one h k1 (-(3 * 𝐒) + k1 * (3 * 𝐒 - R.wlo)) (by omega))
  have b := mul_le_left (ofRat_nonneg hK.1) (pw_one h (-(k2 : Int)) (-(R.nhi * 𝐠) + k2 * (R.wlo - (R.nhi - 1) * 𝐠)) (by omega))
  have c := mul_le_left (ofRat_nonneg hK.2) (pw_one h k3 (-((R.nhi + 1) * 𝐠 + 2 * 𝐒) - k3 * (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒)) (by omega))
  unfold Row.sing cS y1 y2 y3
  rw [show (-(3 * 𝐒) + k1 * (t - R.wlo + 3 * 𝐒) : Int) = -(3 * 𝐒) + k1 * (3 * 𝐒 - R.wlo) + k1 * t by grind,
    show (-(R.nhi * 𝐠) - k2 * (t - R.wlo + (R.nhi - 1) * 𝐠) : Int) = -(R.nhi * 𝐠) + k2 * (R.wlo - (R.nhi - 1) * 𝐠) + -(k2 : Int) * t by grind,
    show (-((R.nhi + 1) * 𝐠 + 2 * 𝐒) + k3 * (t - (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒)) : Int)
      = -((R.nhi + 1) * 𝐠 + 2 * 𝐒) - k3 * (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒) + k3 * t by grind]
  simp only [if_true, show ¬ (1 = 0) by decide, show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, if_false, Real.ofRat_mul kap]
  grind
theorem bino_le {t t' : Int} {θ θ' : ℝ} (h : Link R t θ) (h' : Link R t' θ') (l : List Nat) {x : Nat} (hx : x ≤ 500) :
    2 * R.bino (thOf l) x t t' ≤ sumTo (x + 1) fun i => ofRat (aB R x) * exp (ofRat (yB R x)) * cB (thOf l) x i *
      exp (((i : Int) : ℝ) * θ + (((x - i : Nat) : Int) : ℝ) * θ') := by
  unfold Row.bino
  rw [← sumTo_mul_left, ← sumTo_mul_left]
  refine sumTo_le fun i hi => ?_
  have a := pw_link h h' i (x - i : Nat) (-(x * R.wlo)) (by omega) (by omega)
  have e : R.pw ((-(x * R.wlo) + (i * t + (x - i : Nat) * t') : Int) : ℝ) = R.pw ((-(x * R.wlo) : Int) : ℝ) * R.pw ((i * t + (x - i : Nat) * t' : Int) : ℝ) := by
    unfold Row.pw; rw [← exp_add, Ring.intCast_add]; congr 1; simp only [Field.div_eq_mul_inv]; grind
  rw [e] at a
  have n : 0 ≤ ofRat (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) :=
    ofRat_nonneg (Rat.mul_nonneg (Cx_nonneg x) (Rat.pow_nonneg (Rat.mul_nonneg (by decide +kernel) (c0_nonneg R))))
  have m := mul_le_left (mul_nonneg' n (cB_nonneg l x i)) a
  unfold aB yB
  rw [Real.ofRat_mul _ kap, Real.ofRat_mul 2, show ofRat 2 = 2 from rfl]
  unfold cB at m ⊢
  grind
theorem env_ge (hK : 0 ≤ T.Kl ∧ 0 ≤ T.Ku) {t t' : Int} {θ θ' : ℝ} (h : Link R t θ) (h' : Link R t' θ') (l : List Nat) {x k1 k2 k3 : Nat}
    (hx : x ≤ 500) (h1 : k1 ≤ 500) (h3 : k3 ≤ 500) :
    2 * R.bino (thOf l) x t t' + R.sing T.Ku T.Kl k1 k2 k3 t + R.sing T.Ku T.Kl k1 k2 k3 t'
      ≤ sumTo (x + 7) fun j => cfs R T l x k1 k2 k3 j * exp (((exs x k1 k2 k3 j).1 : ℝ) * θ + ((exs x k1 k2 k3 j).2 : ℝ) * θ') := by
  have a := bino_le h h' l hx
  have b := sing_le (k2 := k2) hK h h1 h3
  have c := sing_le (k2 := k2) hK h' h1 h3
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := exs_at x k1 k2 k3
  rw [sum_env, e1, e2, e3, e4, e5, e6, cfs_at R T l x k1 k2 k3 0, cfs_at R T l x k1 k2 k3 1, cfs_at R T l x k1 k2 k3 2,
    cfs_at R T l x k1 k2 k3 3, cfs_at R T l x k1 k2 k3 4, cfs_at R T l x k1 k2 k3 5,
    sumTo_congr (g := fun i => ofRat (aB R x) * exp (ofRat (yB R x)) * cB (thOf l) x i * exp (((i : Int) : ℝ) * θ + (((x - i : Nat) : Int) : ℝ) * θ'))
      fun i hi => by rw [exs_lt k1 k2 k3 hi, cfs_lt R T l k1 k2 k3 hi]]
  have z : ∀ u : ℝ, u + ((0 : Int) : ℝ) * θ' = u := fun u => by rw [Ring.intCast_zero]; grind
  have z' : ∀ u : ℝ, ((0 : Int) : ℝ) * θ + u = u := fun u => by rw [Ring.intCast_zero]; grind
  simp only [z, z', Nat.reduceMod]
  grind
end Lighter.Te
