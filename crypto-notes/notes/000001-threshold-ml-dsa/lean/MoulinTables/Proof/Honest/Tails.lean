import MoulinTables.Statement.Honest
import MoulinTables.Proof.Coin.Tail
import MoulinCores.Proof.Table.Moments
import MoulinCores.Proof.Gauss
import Common.Tools.GaussTail

/-! # Tails of the response and of the gap in an honest run -/
noncomputable section
namespace MoulinTables.Rate
open Common Common.KeyOnly Common.Gauss Function Classical Real
open Finset hiding image
open MoulinCores (Chal bits byMass restAtZero mean_byMass mean_exp_symm ripple slight ripple_pow_le one_le_ripple)
open scoped ENNReal
variable {α β : Type}

/-- Exponential moments as of a normal value of variance `v`, up to the factor `K`. -/
def Sub (μ : PMF α) (X : α → ℝ) (v : ℝ) (K : ℝ≥0∞) : Prop := ∀ θ, mean μ (fun a => .ofReal (exp (θ * X a))) ≤ K * .ofReal (exp (θ ^ 2 * v / 2))
theorem exp_mul_exp (a b : ℝ) : ENNReal.ofReal (exp a) * .ofReal (exp b) = .ofReal (exp (a + b)) := by
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
theorem Sub.mono {μ : PMF α} {X v v' K K'} (h : Sub μ X v K) (hv : v ≤ v') (hK : K ≤ K') : Sub μ X v' K' := fun θ =>
  (h θ).trans (mul_le_mul' hK (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith [sq_nonneg θ]))))
theorem Sub.scale {μ : PMF α} {X v K} (h : Sub μ X v K) (d : ℝ) : Sub μ (fun a => d * X a) (d ^ 2 * v) K := fun θ => by
  have := h (θ * d); simp only [mul_assoc, mul_pow] at this ⊢; exact this
theorem Sub.bind {μ : PMF α} {ν : α → PMF β} {X : α → ℝ} {Y : α → β → ℝ} {v v' K K'} (h : Sub μ X v K) (h' : ∀ a, Sub (ν a) (Y a) v' K') (θ : ℝ) :
    mean μ (fun a => mean (ν a) fun b => .ofReal (exp (θ * (X a + Y a b)))) ≤ K * K' * .ofReal (exp (θ ^ 2 * (v + v') / 2)) := by
  have e (a) : (mean (ν a) fun b => .ofReal (exp (θ * (X a + Y a b)))) ≤ K' * .ofReal (exp (θ ^ 2 * v' / 2)) * .ofReal (exp (θ * X a)) := by
    simp only [mul_add, ← exp_mul_exp, mean_mul]
    rw [mul_comm]; exact mul_le_mul_left (h' a θ) _
  refine (mean_mono _ fun a _ => e a).trans ?_
  rw [mean_mul, show θ ^ 2 * (v + v') / 2 = θ ^ 2 * v' / 2 + θ ^ 2 * v / 2 by ring, ← exp_mul_exp]
  exact (mul_le_mul_right (h θ) _).trans_eq (by ring)
/-- Two draws, one after the other. -/
def joint (μ : PMF α) (ν : α → PMF β) : PMF (α × β) := μ.bind fun a => (ν a).map (a, ·)
theorem mean_joint (μ : PMF α) (ν : α → PMF β) (φ : α × β → ℝ≥0∞) : mean (joint μ ν) φ = mean μ fun a => mean (ν a) fun b => φ (a, b) := by
  simp only [joint, mean_bind, mean_map]
theorem Sub.joint {μ : PMF α} {ν : α → PMF β} {X : α → ℝ} {Y : α → β → ℝ} {v v' K K'} (h : Sub μ X v K) (h' : ∀ a, Sub (ν a) (Y a) v' K') :
    Sub (joint μ ν) (fun z => X z.1 + Y z.1 z.2) (v + v') (K * K') := fun θ => (mean_joint ..).trans_le (h.bind h' θ)
theorem ind_abs_le {a x θ : ℝ} (hθ : 0 ≤ θ) :
    ind (a ≤ |x|) ≤ .ofReal (exp (-(θ * a))) * (.ofReal (exp (θ * x)) + .ofReal (exp (-θ * x))) := by
  by_cases c : a ≤ |x|
  swap; · rw [ind_neg c]; exact zero_le
  rw [ind_pos c, mul_add, exp_mul_exp, exp_mul_exp]
  rcases le_abs.1 c with h | h
  · exact le_add_right (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
  · exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith)))
theorem Sub.tail {μ : PMF α} {X v K} (h : Sub μ X v K) (a : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    mean μ (fun z => ind (a ≤ |X z|)) ≤ K * .ofReal (2 * exp (θ ^ 2 * v / 2 - θ * a)) := by
  refine (mean_mono _ fun z _ => ind_abs_le hθ).trans ?_
  rw [mean_mul, mean_add]
  refine (mul_le_mul_right (add_le_add (h θ) (h (-θ))) _).trans_eq ?_
  rw [neg_sq, ← mul_add, mul_left_comm, ← two_mul, mul_left_comm _ 2, exp_mul_exp, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  congr 4; ring
theorem ind_exists_le {n : ℕ} (P : Fin n → Prop) : ind (∃ i, P i) ≤ ∑ i, ind (P i) := by
  by_cases c : ∃ i, P i
  swap; · rw [ind_neg c]; exact zero_le
  obtain ⟨i, hi⟩ := id c
  rw [ind_pos c, ← ind_pos hi]
  exact single_le_sum (f := fun i => ind (P i)) (fun _ _ => zero_le) (mem_univ i)

/-! ## The tables -/
theorem mean_signed {n : ℕ} (w : Fin (n + 1) → ℕ) (f : ℤ → ℝ≥0∞) :
    mean (Row.signed w) f = mean (byMass w) fun m => (f m.val + f (-m.val)) / 2 := by
  show mean (PMF.bind _ _) f = _
  rw [mean_bind]
  refine congrArg _ (funext fun m => ?_)
  show mean (PMF.bind _ _) f = _
  rw [mean_bind, mean_unif]
  have (x : ℤ) : mean (pure x : PMF ℤ) f = f x := mean_pure x f
  simp [this, add_comm]
theorem signed_neg {n : ℕ} (w : Fin (n + 1) → ℕ) (x : ℤ) : Row.signed w (-x) = Row.signed w x := by
  rw [← mean_ind_eq, ← mean_ind_eq, mean_signed, mean_signed]
  refine congrArg _ (funext fun m => ?_)
  rw [add_comm]; simp only [neg_eq_iff_eq_neg, neg_neg]
theorem signed_sub {n b : ℕ} {s : ℝ} (hs : s ≠ 0) {w : Fin (n + 1) → ℕ} (tot : ∑ m, w m = 2 ^ b)
    (h : ∀ m, m ≠ 0 → w m ≤ ⌊2 ^ b * (2 * (gauss s 0 (m.val : ℤ)).toReal)⌋₊) : Sub (Row.signed w) (fun x => x) (s ^ 2) 1 := fun l => by
  have g := mgf_le hs l
  have sym (x : ℤ) : gauss s 0 (-x) = gauss s 0 x := by simpa using gauss_neg hs 0 x
  rw [mean_exp_symm _ sym] at g
  rw [mean_exp_symm _ (signed_neg w), one_mul]
  refine le_trans (add_le_add le_rfl ?_) g
  let f (x : ℤ) : ℝ≥0∞ := .ofReal (cosh (l * x) - 1)
  have even (x : ℤ) : f (-x) = f x := by simp [f]
  rw [mean_signed, mean_byMass _ (by rw [tot]; positivity), tot]
  have one (m : Fin (n + 1)) : (w m : ℝ≥0∞) / (2 ^ b : ℕ) * ((f m.val + f (-m.val)) / 2) ≤
      gauss s 0 m.val * f m.val + gauss s 0 (-m.val) * f (-m.val) := by
    by_cases z : m = 0
    · simp [z, f]
    rw [even, sym, ← two_mul, ← add_mul, ← two_mul, mul_comm 2 (f _), mul_div_assoc, ENNReal.div_self (by simp) (by simp), mul_one]
    refine mul_le_mul_left (ENNReal.div_le_of_le_mul ?_) _
    have : (w m : ℝ) ≤ 2 ^ b * (2 * (gauss s 0 (m.val : ℤ)).toReal) := (Nat.cast_le.2 (h m z)).trans (Nat.floor_le (by positivity))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss s 0) m.val), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  refine (sum_le_sum fun m _ => one m).trans ?_
  have zero : gauss s 0 0 * f 0 = 0 := by simp [f]
  rw [mean, tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable, sum_add_distrib, Fin.sum_univ_succ (fun m : Fin (n + 1) =>
    gauss s 0 (-m.val) * f (-m.val))]
  simp only [Fin.val_zero, Nat.cast_zero, neg_zero, zero, zero_add, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  exact add_le_add ((Fin.sum_univ_eq_sum_range (fun m : ℕ => gauss s 0 m * f m) _).trans_le (ENNReal.sum_le_tsum _))
    ((Fin.sum_univ_eq_sum_range (fun m : ℕ => gauss s 0 (-(m + 1)) * f (-(m + 1))) _).trans_le (ENNReal.sum_le_tsum _))
theorem wide_sub : Sub (Row.signed Row.three.wideMasses) (fun x => x) (8 / 3) 1 := by
  have := signed_sub (s := √Row.three.v₁) (by simp [Row.v₁, Row.v₂]) (totals .three).1 fun m z => by simp [Row.wideMasses, restAtZero, z]
  rwa [sq_sqrt (by norm_num [Row.v₁, Row.v₂]), show Row.three.v₁ = 8 / 3 by norm_num [Row.v₁, Row.v₂]] at this
theorem narrow_sub : Sub (Row.signed Row.three.narrowMasses) (fun x => x) 8 1 := by
  have := signed_sub (s := √Row.three.v₂) (by simp [Row.v₂]) (totals .three).2.1 fun m z => by
    simp only [Row.narrowMasses, restAtZero, z, if_false, Row.leading]; exact Nat.sub_le ..
  rwa [sq_sqrt (by norm_num [Row.v₂]), show Row.three.v₂ = 8 by norm_num [Row.v₂]] at this

/-! ## The low part of `t` -/
theorem low_neg (t : Fq) (h : t ≠ 0) : modpm (-t).val 8192 = 1 - modpm t.val 8192 := by
  have a := t.val_lt
  have b : t.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  rw [ZMod.neg_val, if_neg h]
  simp only [modpm, q] at *
  omega
theorem low_sub : Sub (unif Fq) (fun t => (modpm t.val 8192 : ℤ)) (4096 ^ 2 + 126) (.ofReal (exp (1 / 1000))) := fun θ => by
  let g (t : Fq) : ℝ≥0∞ := .ofReal (exp (θ * (modpm t.val 8192 : ℤ)))
  have e : mean (unif Fq) g = mean (unif Fq) fun t => g (-t) := (mean_unif_equiv (Equiv.neg Fq) g).symm
  refine (ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [two_mul]
  nth_rw 2 [e]
  rw [← mean_add, exp_mul_exp]
  refine mean_le _ fun t _ => ?_
  have half : |θ| / 2 ≤ 1 / 1000 + θ ^ 2 * 63 := by nlinarith [sq_nonneg (|θ| - 1 / 252), sq_abs θ]
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases z : t = 0
  · have : 1 ≤ exp (1 / 1000 + θ ^ 2 * (4096 ^ 2 + 126) / 2) := one_le_exp (by positivity)
    simp [z, modpm]; linarith
  rw [low_neg t z]
  have r : |(modpm t.val 8192 : ℤ) - (1 / 2 : ℝ)| ≤ 4096 := by
    have : -4095 ≤ modpm t.val 8192 ∧ modpm t.val 8192 ≤ 4096 := by simp only [modpm]; omega
    have a : (-4095 : ℝ) ≤ (modpm t.val 8192 : ℤ) := by exact_mod_cast this.1
    have b : ((modpm t.val 8192 : ℤ) : ℝ) ≤ 4096 := by exact_mod_cast this.2
    rw [abs_le]; constructor <;> linarith
  push_cast
  generalize ((modpm t.val 8192 : ℤ) : ℝ) = x at r ⊢
  have c := cosh_le_exp_half_sq (θ * (x - 1 / 2))
  have s : (θ * (x - 1 / 2)) ^ 2 ≤ θ ^ 2 * 4096 ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.1 r).1 (abs_le.1 r).2) (sq_nonneg _)
  calc _ = 2 * (exp (θ / 2) * cosh (θ * (x - 1 / 2))) := by
        rw [cosh_eq, mul_div_assoc', mul_div_cancel₀ _ two_ne_zero, mul_add, ← exp_add, ← exp_add]; congr 2 <;> ring
    _ ≤ 2 * (exp (θ / 2) * exp ((θ * (x - 1 / 2)) ^ 2 / 2)) := by gcongr
    _ ≤ _ := by rw [← exp_add]; exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [le_abs_self θ])) zero_le_two
/-- The weight of a place of `v` in coefficient `i` of `c v`. -/
def weightAt (c : Chal) (i l : Fin (6 * 256)) : ℤ :=
  if l.divNat = i.divNat then (if l.modNat ≤ i.modNat then c (i.modNat - l.modNat) else -c (i.modNat - l.modNat)) else 0
theorem weightAt_pair (c : Chal) (i : Fin (6 * 256)) (j : Fin 6) (e : Fin 256) : weightAt c i (finProdFinEquiv (j, e)) =
    if j = i.divNat then (if e ≤ i.modNat then c (i.modNat - e) else -c (i.modNat - e)) else 0 := by
  rw [weightAt, Negacyclic.divNat_pair, Negacyclic.modNat_pair]
theorem sum_places (g : Fin (6 * 256) → ℤ) : ∑ l, g l = ∑ j, ∑ e, g (finProdFinEquiv (j, e)) :=
  (finProdFinEquiv.sum_comp g).symm.trans (Fintype.sum_prod_type _)
theorem scale_weights (c : Chal) (v : Vec 6 ℤ) (i) : scale c v i = ∑ l, weightAt c i l * v l := by
  rw [sum_places, sum_eq_single i.divNat (fun j _ h => by simp only [weightAt_pair, if_neg h]; simp) (by simp)]
  simp only [weightAt_pair, if_true, scale, ringMul, Int.cast_id]
theorem weights_le {c : Chal} (hc : Fit c) (i) : (∀ l, |weightAt c i l| ≤ 1) ∧ ∑ l, |weightAt c i l| ≤ 49 := by
  refine ⟨fun l => by unfold weightAt; split_ifs <;> simp [hc.2.1], ?_⟩
  rw [sum_places, sum_eq_single i.divNat (fun j _ h => by simp only [weightAt_pair, if_neg h]; simp) (by simp)]
  refine le_trans (le_of_eq ?_) hc.2.2
  rw [← (Equiv.subLeft i.modNat).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  simp only [weightAt_pair, if_true, Equiv.subLeft_apply]
  split_ifs <;> simp
theorem challenge_sub {c : Chal} (hc : Fit c) (i) :
    Sub (unif (Vec 6 Fq)) (fun t => (scale c (low t) i : ℤ)) (49 * (4096 ^ 2 + 126)) (.ofReal (exp (49 / 1000))) := fun θ => by
  obtain ⟨w1, w49⟩ := weights_le hc i
  have e (t : Vec 6 Fq) : ENNReal.ofReal (exp (θ * (scale c (low t) i : ℤ))) =
      ∏ l, .ofReal (exp (θ * (weightAt c i l * (modpm (t l).val 8192 : ℤ)))) := by
    rw [scale_weights, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← mul_sum]; push_cast; simp only [low_form]
  simp only [e]
  rw [unif_pi, mean_each_prod (fun _ => unif Fq) fun l t => .ofReal (exp (θ * (weightAt c i l * (modpm t.val 8192 : ℤ)))), exp_mul_exp]
  set y := 1 / 1000 + θ ^ 2 * (4096 ^ 2 + 126) / 2 with hy
  have y0 : 0 ≤ y := by positivity
  have one (l) : (mean (unif Fq) fun t => .ofReal (exp (θ * (weightAt c i l * (modpm t.val 8192 : ℤ))))) ≤ .ofReal (exp (|weightAt c i l| * y)) := by
    have := (low_sub.scale (weightAt c i l)) θ
    rw [exp_mul_exp] at this
    rcases (by have := w1 l; rw [abs_le] at this; omega : weightAt c i l = 0 ∨ weightAt c i l = 1 ∨ weightAt c i l = -1) with h | h | h <;>
      rw [h] at this ⊢
    · simp
    · simpa [hy] using this
    · simpa [hy] using this
  refine (prod_le_prod' fun l _ => one l).trans ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, ← sum_mul]
  have : ∑ l, ((|weightAt c i l| : ℤ) : ℝ) ≤ 49 := by
    have := (Int.cast_le (R := ℝ)).2 w49
    rwa [Int.cast_sum, Int.cast_ofNat] at this
  generalize ∑ l, ((|weightAt c i l| : ℤ) : ℝ) = s at this ⊢
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right this y0
  rw [hy] at this ⊢
  linarith

end MoulinTables.Rate
