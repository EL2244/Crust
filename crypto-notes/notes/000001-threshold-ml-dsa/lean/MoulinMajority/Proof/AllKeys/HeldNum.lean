import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.TopNum
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Model.AllKeys
import MoulinMajority.Model.Bytes.MixedQueries
import MoulinMajority.Proof.Packed.Base
open Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Shared.Games Moulin.Proof Common _root_.Real
open Moulin.Proof.Chain (law21 eCell eMatrix dithered swapped pow_le_exp exp_le dithered_le swapped_le dithered_nonneg swapped_nonneg)
open Common (Gains)
set_option exponentiation.threshold 6000

def Slight (v : Gains) : Prop := ∀ N m : ℕ, N ≤ 2 ^ 171 → m ≤ 2 ^ 60 → v.freshE 2 N m eCell ≤ 1 / 2 ^ 4996 ∧
  0 ≤ v.freshX 2 N m eCell ∧ v.freshX 2 N m eCell ≤ √(1 / 2 ^ 4996)

theorem cells_le {c m : ℕ} (hc : c ≤ 2 ^ 300) (hm : m ≤ 2 ^ 60) : (c : ℝ) * m * eCell ≤ 1 / 2 ^ 4996 :=
  have c' : (c : ℝ) ≤ 2 ^ 300 := by exact_mod_cast hc
  have m' : (m : ℝ) ≤ 2 ^ 60 := by exact_mod_cast hm
  (mul_le_mul_of_nonneg_right (mul_le_mul c' m' (Nat.cast_nonneg _) (by positivity)) (by unfold eCell; positivity)).trans
    (by norm_num [eCell])
theorem slight_mixed {q d h : ℕ} (hq : q ≤ 2 ^ 190) (hh : h ≤ 2 ^ 190) : Slight (Mix.mixed q d h) := fun N m hN hm => by
  have e := cells_le (c := 2 * q + (N + 2 * h)) (le_trans (by omega : _ ≤ 2 ^ 200) (by norm_num)) hm
  simp only [Nat.cast_add, Nat.cast_mul] at e
  exact ⟨e, sqrt_nonneg _, sqrt_le_sqrt e⟩
theorem slight_counted {h : ℕ} (hh : h ≤ 2 ^ 190) : Slight (Gains.counted h) := fun N m hN hm => by
  have e := cells_le (c := 2 * h + N) (le_trans (by omega : _ ≤ 2 ^ 200) (by norm_num)) hm
  simp only [Nat.cast_add, Nat.cast_mul] at e
  exact ⟨e, le_rfl, sqrt_nonneg _⟩

theorem factor_le {k m : ℕ} (h : k ≤ 2 ^ 60) (h' : m ≤ 2 ^ 60) : (law21.s0 ^ k * law21.σ ^ m) ^ (1 / 512 : ℝ) ≤ 1.00221 := by
  refine (rpow_le_rpow (by positivity) (mul_le_mul (pow_le_exp (by positivity) (N := 2 ^ 60) (by exact_mod_cast h))
    (pow_le_exp (by positivity) (N := 2 ^ 60) (by exact_mod_cast h')) (by positivity) (exp_pos _).le)
    (by norm_num)).trans ?_
  rw [← exp_add, ← exp_mul]; exact exp_le (by norm_num) (by norm_num) (by norm_num)
theorem tilt_nonneg (C : Caps) {x : ℝ} (x0 : 0 ≤ x) : 0 ≤ tilt C law21 x := by
  unfold tilt law21; positivity
theorem tilt_le {C : Caps} (ho : C.opens ≤ 2 ^ 60) {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x ≤ 1.00001 * y) :
    tilt C law21 x ≤ 1.003 * y ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 := by
  have N : min C.blocks C.opens ≤ 2 ^ 60 := (min_le_right ..).trans ho
  have z := (rpow_le_rpow x0 h (by norm_num : (0 : ℝ) ≤ 511 / 512)).trans ((mul_rpow (by norm_num) y0).trans_le
    (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) (by norm_num)) (rpow_nonneg y0 _)))
  have w : ((min C.blocks C.opens : ℕ) : ℝ) * law21.eps ≤ 1 / 2 ^ 139 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast N) (by unfold law21; positivity) : _ ≤ 2 ^ 60 * law21.eps).trans
      (by norm_num [law21])
  refine add_le_add ((mul_le_mul (factor_le N ho) z (rpow_nonneg x0 _) (by norm_num)).trans ?_) w
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg y0 _)
theorem ratio_near {G : Setup} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) : samplerFactor G ≤ 1.0005 := by
  have h : (G.maxKeys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hR
  have h' : (G.maxBatches : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hB
  have e' : (2 : ℝ) ^ (-76.4 : ℝ) ≤ 1 / 2 ^ 76 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (show (-76.4 : ℝ) ≤ -76 by norm_num)).trans_eq (by
      rw [rpow_neg (by norm_num), one_div]; norm_num)
  have e : (2 : ℝ) ^ (-89.29 : ℝ) ≤ 1 / 2 ^ 89 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (show (-89.29 : ℝ) ≤ -89 by norm_num)).trans_eq (by
      rw [rpow_neg (by norm_num), one_div]; norm_num)
  exact (exp_le_exp.2 (add_le_add (mul_le_mul h e (rpow_nonneg (by norm_num) _) (by positivity))
    (mul_le_mul h' e' (rpow_nonneg (by norm_num) _) (by positivity)))).trans (exp_le (by norm_num) (by norm_num) (by norm_num))

def term (Y : ℝ) : ℝ := 1 / 2 ^ 87 +
  1.001 * (1.003 * (1.003 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139)

theorem root_near {s y Y E X : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1.000001) (y0 : 0 ≤ y) (hy : y ≤ Y) (hE : E ≤ 1 / 2 ^ 4996)
    (x0 : 0 ≤ X) (hX : X ≤ √(1 / 2 ^ 4996)) : (√(s * y + E) + X) ^ 2 ≤ 1.00001 * (Y + 1 / 2 ^ 4900) := by
  have a := Chain.root_le (mul_nonneg s0 y0) (show (0 : ℝ) ≤ 1 / 2 ^ 4996 by positivity) le_rfl
  have b := mul_le_mul s1 hy y0 (by norm_num)
  have t : (2 : ℝ) ^ 21 * (1 / 2 ^ 4996) ≤ 1.00001 * (1 / 2 ^ 4900) := by norm_num
  have Y0 := y0.trans hy
  refine (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) x0) (add_le_add (sqrt_le_sqrt (add_le_add le_rfl hE)) hX) 2).trans (a.trans ?_)
  generalize (1 / 2 ^ 4996 : ℝ) = u at *; generalize (1 / 2 ^ 4900 : ℝ) = u' at *
  nlinarith

theorem bound_le {C : Caps} {v : Gains} {r y Y : ℝ} (hk : C.keys ≤ 2 ^ 23) (hb : C.blocks ≤ 2 ^ 67) (ho : C.opens ≤ 2 ^ 60)
    (r0 : 0 ≤ r) (r1 : r ≤ 1.0005) (hc : v.collide 1 (34 * C.opens + 7) (1 / 2 ^ 512) ≤ 1 / 2 ^ 100)
    (hE : v.freshE 1 (34 * C.opens + 7) C.opens eCell ≤ 1 / 2 ^ 4996) (x0 : 0 ≤ v.freshX 1 (34 * C.opens + 7) C.opens eCell)
    (hX : v.freshX 1 (34 * C.opens + 7) C.opens eCell ≤ √(1 / 2 ^ 4996)) (y0 : 0 ≤ y) (hy : y ≤ Y) :
    r * bound C law21 v y ≤ term Y := by
  have k : (C.keys : ℝ) ≤ 2 ^ 23 := by exact_mod_cast hk
  have z0 : 0 ≤ Y + 1 / 2 ^ 4900 := add_nonneg (y0.trans hy) (by positivity)
  have one := tilt_le ho (sq_nonneg _) z0 (root_near (pow_nonneg swapped_nonneg _) (swapped_le (ho.trans (by norm_num))) y0 hy hE x0 hX)
  have w0 : 0 ≤ 1.003 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 := by positivity
  have two := tilt_le ho (tilt_nonneg C (sq_nonneg _)) w0 (one.trans (le_mul_of_one_le_left w0 (by norm_num)))
  have d := mul_le_mul (dithered_le hb) two (tilt_nonneg C (tilt_nonneg C (sq_nonneg _))) (by norm_num)
  have a : (C.keys : ℝ) ^ 2 / 2 ^ 250 ≤ (2 ^ 23) ^ 2 / 2 ^ 250 := by gcongr
  have b : C.keys * eMatrix ≤ 2 ^ 23 * (1 / 2 ^ 198) :=
    mul_le_mul k (by norm_num [eMatrix]) (by unfold eMatrix; positivity) (by positivity)
  have T0 : 0 ≤ 1.003 * (1.003 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 := by
    positivity
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hc a) b) d) r0).trans
    ((mul_le_mul_of_nonneg_right r1 (by positivity)).trans ?_)
  unfold term
  generalize 1.003 * (1.003 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 = T at T0 ⊢
  have n : (1.0005 : ℝ) * (1 / 2 ^ 100 + (2 ^ 23) ^ 2 / 2 ^ 250 + 2 ^ 23 * (1 / 2 ^ 198)) ≤ 1 / 2 ^ 87 := by norm_num
  rw [mul_add, ← mul_assoc]
  exact add_le_add n (mul_le_mul_of_nonneg_right (by norm_num) T0)
end MoulinMajority.AllKeys
