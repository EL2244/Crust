import Gyre.Unfiltered.Proof.Base3
import Gyre.Unfiltered.Proof.MassCount
open Common

noncomputable section
namespace Gyre.Unfiltered.Mass
open Classical Finset
open scoped ENNReal

theorem count_lift (d : Fq) (u w : ZMod 16) : Nat.card {x : Fq // u - (lift d x : ℤ) = w} ≤ 523777 := by
  refine count_lt (fun x => (x - (off d : Fq)).val / 16) (fun x _ => ?_) fun x x' hx hx' h => ?_
  · have := ZMod.val_lt (x - (off d : Fq))
    simp only [q] at this ⊢
    omega
  · have e : ((lift d x : ℤ) : ZMod 16) = (lift d x' : ℤ) := sub_right_injective (hx.trans hx'.symm)
    simp only [lift, Int.cast_add, Int.cast_natCast, add_right_inj, ZMod.natCast_eq_natCast_iff'] at e
    have v : (x - (off d : Fq)).val = (x' - (off d : Fq)).val := by
      rw [← Nat.div_add_mod (x - (off d : Fq)).val 16, ← Nat.div_add_mod (x' - (off d : Fq)).val 16, e]
      exact congrArg (16 * · + _) h
    exact sub_left_injective (ZMod.val_injective _ v)

theorem count_affine (d a b c : Fq) (u w : ZMod 16) :
    Nat.card {z : Fq // u - (lift d (16 • (z - a + b) + c) : ℤ) = w} ≤ 523777 := by
  refine le_trans (count_inj (fun z => 16 • (z - a + b) + c) (fun _ h => h) fun z z' _ _ h => ?_) (count_lift d u w)
  have h16 : ((16 : ℕ) : Fq) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; norm_num
  simp only [add_left_inj, nsmul_eq_mul] at h
  simpa using mul_left_cancel₀ h16 h

theorem count_floor (y : Fq) : Nat.card {x : Fq // ((x.val / 8 : ℕ) : Fq) - 523776 = y} ≤ 8 := by
  refine count_lt (fun x => x.val % 8) (fun x _ => Nat.mod_lt _ (by norm_num)) fun x x' hx hx' h => ?_
  have e : ((x.val / 8 : ℕ) : Fq) = (x'.val / 8 : ℕ) := sub_left_injective (hx.trans hx'.symm)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt x)),
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (ZMod.val_lt x'))] at e
  refine ZMod.val_injective _ ?_
  omega

theorem count_yOf (y : Vec 5 Fq) : Nat.card {xi // yOf xi = y} ≤ 8 ^ 1280 :=
  le_trans (count_inj id (fun _ h i => congrFun h i) fun _ _ _ _ h => h) (count_pi (n := 1280) fun i => count_floor (y i))

theorem app_sub (A : Mat) (v v' : Vec 5 Fq) : A.app (v - v') = A.app v - A.app v' := by
  funext c
  simp only [Mat.app, ringMul, Pi.sub_apply, smul_sub, sum_sub_distrib]

def rows (A : Mat) (y : Vec 5 Fq) : Fin 1280 → Fq := fun k => A.app y (k.castLE (by norm_num))
def kernel (A : Mat) : ℕ := Nat.card {v : Vec 5 Fq // ∀ k : Fin (6 * 256), k.val < 1280 → A.app v k = 0}

theorem rows_sub (A : Mat) (v v' : Vec 5 Fq) : rows A (v - v') = rows A v - rows A v' := by
  funext k
  simp only [rows, app_sub, Pi.sub_apply]

theorem count_rows (A : Mat) (t : Fin 1280 → Fq) : Nat.card {y // rows A y = t} ≤ kernel A := by
  refine (count_kernel (rows A) (rows_sub A) t).trans (count_inj id (fun v h k hk => ?_) fun _ _ _ _ h => h)
  simpa only [rows, Fin.castLE_mk, Fin.eta, Pi.zero_apply, id] using congrFun h ⟨k.val, hk⟩

theorem count_xi (A : Mat) (d U : Vec 6 Fq) (u w : Vec 6 (ZMod 16)) :
    Nat.card {xi // w1Of d (xOf A xi U u) u = w} ≤ kernel A * (8 * 523777) ^ 1280 := by
  let up (k : Fin 1280) : Fin (6 * 256) := k.castLE (by norm_num)
  let p (k : Fin 1280) (z : Fq) : Prop := u (up k) - (lift (d (up k))
    (16 • (z - U (up k) + (const 253696 : Vec 6 Fq) (up k)) + ((u (up k)).val : Fq)) : ℤ) = w (up k)
  have h1 : Nat.card {t : Fin 1280 → Fq // ∀ k, p k (t k)} ≤ 523777 ^ 1280 :=
    count_pi fun k => count_affine _ _ _ _ _ _
  have h2 : Nat.card {y // ∀ k, p k (rows A y k)} ≤ kernel A * Nat.card {t : Fin 1280 → Fq // ∀ k, p k (t k)} :=
    count_fibres (rows A) (fun _ h => h) (count_rows A)
  have h3 : Nat.card {xi // w1Of d (xOf A xi U u) u = w} ≤ 8 ^ 1280 * Nat.card {y // ∀ k, p k (rows A y k)} :=
    count_fibres yOf (fun _ h k => congrFun h (up k)) count_yOf
  rw [mul_pow, mul_left_comm]
  exact h3.trans (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h1)))

def mass (A : Mat) : ℝ≥0∞ := kernel A * (((8 * 523777 : ℕ) : ℝ≥0∞) * ((q : ℕ) : ℝ≥0∞)⁻¹) ^ 1280

theorem card_vec : Nat.card (Vec 5 Fq) = q ^ 1280 := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem prob_xi (A : Mat) (d U : Vec 6 Fq) (u w : Vec 6 (ZMod 16)) (f : Vec 5 Fq → Bool)
    (hf : ∀ xi, f xi = true → w1Of d (xOf A xi U u) u = w) (T : Table) :
    prob (Coin.unif (Vec 5 Fq) >>= fun xi => pure (f xi)) T ≤ mass A := by
  have h : Nat.card {xi // f xi = true} ≤ kernel A * (8 * 523777) ^ 1280 :=
    (count_inj id hf fun _ _ _ _ h => h).trans (count_xi A d U u w)
  rw [prob_count, card_vec, mass, mul_pow, ← mul_assoc, Nat.cast_pow, ENNReal.inv_pow, ← Nat.cast_pow, ← Nat.cast_mul]
  exact mul_le_mul_left (Nat.cast_le.2 h) _

theorem massLe (A : Mat) : MassLe A (mass A) := by
  intro d w
  simp only [masks, bind_assoc, pure_bind]
  refine prob_bind_le_const (fun lam T => prob_bind_le_const (fun lam' T => ?_) T) _
  rw [(Eqv.comm _ _ _).prob]
  exact prob_bind_le_const (fun u T => prob_xi A d _ u w _ (fun _ h => of_decide_eq_true h) T) T

theorem ratio_real : (2 : ℝ) ^ 256 * (8 * 523777 * 8380417⁻¹) ^ 1280 ≤ 2⁻¹ ^ 1023 := by
  have h1 : (8 * 523777 * 8380417⁻¹ : ℝ) ≤ 2⁻¹ * Real.exp (1 / 500000) := by
    have := Real.add_one_le_exp (1 / 500000 : ℝ)
    linarith [show (8 * 523777 * 8380417⁻¹ : ℝ) ≤ 2⁻¹ * (1 / 500000 + 1) by norm_num]
  have h2 : Real.exp (1 / 500000) ^ 1280 ≤ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log two_pos (x := 2)]
    exact Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9, show ((1280 : ℕ) : ℝ) * (1 / 500000) ≤ 1 / 2 by norm_num])
  calc (2 : ℝ) ^ 256 * (8 * 523777 * 8380417⁻¹) ^ 1280 ≤ 2 ^ 256 * (2⁻¹ * Real.exp (1 / 500000)) ^ 1280 := by gcongr
    _ ≤ 2 ^ 256 * (2⁻¹ ^ 1280 * 2) := by rw [mul_pow]; gcongr
    _ = 2⁻¹ ^ 1023 * ((2 * 2⁻¹) ^ 256 * (2 * 2⁻¹)) := by
      rw [show 1280 = 1023 + 256 + 1 from rfl, pow_add, pow_add, pow_one, mul_pow]
      generalize (2⁻¹ : ℝ) ^ 1023 = a; generalize (2⁻¹ : ℝ) ^ 256 = b; generalize (2 : ℝ) ^ 256 = c; ring
    _ = 2⁻¹ ^ 1023 := by rw [mul_inv_cancel₀ two_ne_zero, one_pow, mul_one, mul_one]

theorem ratio : (2 : ℝ≥0∞) ^ 256 * (((8 * 523777 : ℕ) : ℝ≥0∞) * ((q : ℕ) : ℝ≥0∞)⁻¹) ^ 1280 ≤ 2⁻¹ ^ 1023 := by
  have hq : ((q : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (by norm_num))
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hq)))
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [Nat.cast_mul]
  exact ratio_real

end Gyre.Unfiltered.Mass

namespace Gyre.Unfiltered
open scoped ENNReal

theorem entropy : KernelMean → Entropy := fun h => by
  refine ⟨Mass.mass, Mass.massLe, le_trans ?_ Mass.ratio⟩
  simp only [Mass.mass, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left h _

end Gyre.Unfiltered
