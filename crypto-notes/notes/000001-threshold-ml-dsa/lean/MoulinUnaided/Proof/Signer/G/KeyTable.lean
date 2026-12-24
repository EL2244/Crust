import Moulin.Proof.Chain.MoveLift
import Moulin.Proof.Chain.MoveTable
import MoulinUnaided.Proof.Box.BaseNoise
import MoulinUnaided.Proof.Box.KeyPlan
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss.Core (xp xp_add xp_pow xp_mono)
open Moulin.Proof.Chain.Move (markov point_mean avg_unif pow_le_exp card_bytes card_zmod lazy_power)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {α : Type} {n : ℕ}
namespace KeyReal

theorem prime_q : q.Prime := by norm_num
theorem mean_once [Fintype α] [Nonempty α] {p : α → Prop} [DecidablePred p] (h : ∀ x y, p x → p y → x = y) :
    avg (unif α) (fun x => if p x then 1 else 0) ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  by_cases e : ∃ x, p x
  · obtain ⟨x, hx⟩ := e
    refine (mean_mono _ fun y _ => ?_).trans (mean_unif_point x).le
    split_ifs with a b
    exacts [le_rfl, absurd (h y x a hx) b, zero_le, le_rfl]
  · exact mean_le _ fun x _ => (if_neg fun a => e ⟨x, a⟩).le.trans zero_le
theorem mean_rows [Fintype α] [Nonempty α] (f : Fin n → α → ℝ≥0∞) :
    avg (unif (Fin n → α)) (fun w => ∏ l, f l (w l)) = ∏ l, avg (unif α) (f l) := by
  simp only [mean_unif]
  rw [prod_mul_distrib, Fintype.prod_sum, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
def rowSum (φ : Fin n → Fq) (v : Fin n → Fin 256) : Fq := ∑ i, (((v i).val - 128 : ℤ) : Fq) * φ i
theorem row_point {φ : Fin n → Fq} (h : φ ≠ 0) (a : Fq) :
    avg (unif (Fin n → Fin 256)) (fun v => if rowSum φ v = a then 1 else 0) ≤ 1 / 256 := by
  have := Fact.mk prime_q
  obtain ⟨i, hi⟩ := ne_iff.1 h
  have e (v : Fin n → Fin 256) (x : Fin 256) : rowSum φ (update v i x) =
      ((x.val - 128 : ℤ) : Fq) * φ i + ∑ k ∈ univ.erase i, (((v k).val - 128 : ℤ) : Fq) * φ k := by
    rw [rowSum, ← add_sum_erase _ _ (mem_univ i), update_self]
    exact congrArg _ (sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)])
  rw [(Lens.entry i).redraw]
  refine mean_le _ fun v _ => (mean_once fun x y hx hy => ?_).trans (by simp)
  have z := hx.trans hy.symm
  change rowSum φ (update v i x) = rowSum φ (update v i y) at z
  rw [e, e, add_left_inj, mul_left_inj' hi] at z
  push_cast at z
  rw [sub_left_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (x.2.trans (by norm_num)),
    Nat.mod_eq_of_lt (y.2.trans (by norm_num))] at z
  exact Fin.ext z
def Meet {k : ℕ} (φ : Fin n → Fq) (a b : Fin k → Fq) (w : Fin k → Fin n → Fin 256) : Prop :=
  ∀ l, rowSum φ (w l) = a l ∨ rowSum φ (w l) = b l
theorem rows_point {k : ℕ} {φ : Fin n → Fq} (h : φ ≠ 0) (a b : Fin k → Fq) :
    avg (unif (Fin k → Fin n → Fin 256)) (fun w => if Meet φ a b w then 1 else 0) ≤ (1 / 128) ^ k := by
  have e (w : Fin k → Fin n → Fin 256) : (if Meet φ a b w then 1 else 0 : ℝ≥0∞) =
      ∏ l, if rowSum φ (w l) = a l ∨ rowSum φ (w l) = b l then 1 else 0 := by
    rw [prod_boole]
    split_ifs with x y y
    exacts [rfl, absurd (fun l _ => x l) y, absurd (fun l => y l (mem_univ l)) x, rfl]
  simp only [e]
  rw [mean_rows fun l v => if rowSum φ v = a l ∨ rowSum φ v = b l then 1 else 0]
  refine (prod_le_pow_card _ _ _ fun l _ => ?_).trans (by rw [card_univ, Fintype.card_fin])
  refine le_trans (mean_mono _ fun v _ => ?_) ((mean_add ..).le.trans
    ((add_le_add (row_point h (a l)) (row_point h (b l))).trans ?_))
  · by_cases x : rowSum φ v = a l <;> by_cases y : rowSum φ v = b l <;> simp [x, y]
  · rw [ENNReal.div_add_div_same, show (256 : ℝ≥0∞) = 2 * 128 by norm_num, one_add_one_eq_two, ← mul_one (2 : ℝ≥0∞),
      mul_assoc, one_mul, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

theorem card_field (m : ℕ) : (Fintype.card (Fin m → Fq) : ℝ) ≤ Real.exp (m * (16 : ℕ)) := by
  rw [card_zmod, Nat.cast_pow]
  exact pow_le_exp (Nat.cast_nonneg _) (by norm_num) m
theorem exists_tuples (m n k : ℕ) : ∃ K : Finset ((Fin m → Fin 256) × (Fin n → Fq) × (Fin k → Fq) × (Fin k → Fq)),
    (∀ x, x ∈ K ↔ x.2.1 ≠ 0) ∧ (K.card : ℝ) ≤ Real.exp (m * (6 : ℕ) + (n * (16 : ℕ) + (k * (16 : ℕ) + k * (16 : ℕ)))) := by
  refine ⟨univ.filter fun x => x.2.1 ≠ 0, fun x => by simp only [mem_filter, mem_univ, true_and], ?_⟩
  refine le_trans (Nat.cast_le.2 (card_filter_le _ _)) ?_
  simp only [card_univ, Fintype.card_prod, Nat.cast_mul, Real.exp_add]
  have z (x : ℝ) := (Real.exp_pos x).le
  exact mul_le_mul (card_bytes m) (mul_le_mul (card_field n) (mul_le_mul (card_field k) (card_field k)
    (Nat.cast_nonneg _) (z _)) (by positivity) (z _)) (by positivity) (z _)
abbrev Tuple := Dig × Vec 5 Fq × (Fin 21 → Fq) × (Fin 21 → Fq)
def tuples : Finset Tuple := (exists_tuples 64 (5 * 256) 21).choose
theorem mem_tuples (x : Tuple) : x ∈ tuples ↔ x.2.1 ≠ 0 := (exists_tuples 64 (5 * 256) 21).choose_spec.1 x
theorem card_tuples : (tuples.card : ℝ) ≤ Real.exp 21536 :=
  (exists_tuples 64 (5 * 256) 21).choose_spec.2.trans_eq (by norm_num)
theorem card_omega : (2 ^ 149 * 2 ^ 149 * 2 ^ 30 : ℝ) ≤ Fintype.card Omega :=
  le_of_le_of_eq (by norm_num [Moulin.P]) (congrArg Nat.cast (card_zmod 12 Moulin.P)).symm
def hit (x : Tuple) (w : Weights) : ℝ := if Meet x.2.1 x.2.2.1 x.2.2.2 w then 1 else 0
theorem hit_nonneg (x : Tuple) (w : Weights) : 0 ≤ hit x w := by unfold hit; split_ifs <;> norm_num
theorem hit_le (x : Tuple) (w : Weights) : hit x w ≤ 1 := by unfold hit; split_ifs <;> norm_num
theorem ofReal_hit (x : Tuple) (w : Weights) :
    ENNReal.ofReal (hit x w) = if Meet x.2.1 x.2.2.1 x.2.2.2 w then 1 else 0 := by unfold hit; split_ifs <;> simp
def point (x : Tuple) (w : Weights) : ℝ≥0∞ := xp (1 / 2 ^ 149 * hit x w)
def against : ℝ≥0∞ := xp (-(1 / 2 ^ 149 * (Fintype.card Omega * (3 / 2 ^ 148))))
theorem ofReal_frac (a b : ℕ) : ENNReal.ofReal (a / 2 ^ b) = a / 2 ^ b := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
theorem bad_cover {O : Table} (h : ¬ Good O) : 1 ≤ ∑ x ∈ tuples, against * ∏ ω : Omega, point x (O (.tie x.1 ω)) := by
  simp only [Good, not_forall] at h
  obtain ⟨r, φ, a, b, hφ, h⟩ := h
  refine (markov (f := fun ω => hit (r, φ, a, b) (O (.tie r ω))) (c := 3 / 2 ^ 148) (fun _ => hit_nonneg ..)
    (t := 1 / 2 ^ 149) (by norm_num) fun e => h ?_).trans (single_le_sum
      (f := fun x : Tuple => against * ∏ ω : Omega, point x (O (.tie x.1 ω))) (fun _ _ => zero_le)
      (a := (r, φ, a, b)) ((mem_tuples _).2 hφ))
  have z := ofReal_frac 3 148
  rw [Nat.cast_ofNat, Nat.cast_ofNat] at z
  simp only [ofReal_hit, z] at e
  refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) e
  split_ifs with x y y
  exacts [rfl, absurd x y, absurd y x, rfl]
theorem hit_mean {x : Tuple} (h : x.2.1 ≠ 0) : (∑ w, hit x w) / Fintype.card Weights ≤ 2 / 2 ^ 148 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num), ← avg_unif (hit_nonneg x)]
  simp only [ofReal_hit]
  refine (rows_point h _ _).trans (le_of_eq ?_)
  rw [show (2 / 2 ^ 148 : ℝ) = (((1 : ℕ) : ℝ) / 2 ^ 7) ^ 21 by norm_num, ENNReal.ofReal_pow (by positivity), ofReal_frac]
  norm_num
theorem bad_one {x : Tuple} (h : x.2.1 ≠ 0) : against * ∏ _ω : Omega, avg (unif Weights) (point x) ≤ xp (-2 ^ 30) := by
  have m := point_mean (t := 1 / 2 ^ 149) (hit_nonneg x) (hit_le x) (hit_mean h) (by norm_num) (by norm_num)
  have N := card_omega
  rw [prod_const, card_univ, against]
  refine (mul_le_mul_right (pow_le_pow_left' m _) _).trans ?_
  rw [xp_pow, ← xp_add]
  refine xp_mono ?_
  generalize (Fintype.card Omega : ℝ) = c at N ⊢
  have : -(1 / 2 ^ 149 * (c * (3 / 2 ^ 148))) + c * (1 / 2 ^ 149 * (2 / 2 ^ 148) + (1 / 2 ^ 149) ^ 2 * 1 ^ 2) =
      -(c / (2 ^ 149 * 2 ^ 149)) := by ring
  rw [this, neg_le_neg_iff, le_div_iff₀' (by positivity)]
  exact N
theorem bad_mean : ∑ x ∈ tuples, against * ∏ _ω : Omega, avg (unif Weights) (point x) ≤ 1 / 2 ^ 148 := by
  refine (sum_le_card_nsmul _ _ _ fun x hx => bad_one ((mem_tuples x).1 hx)).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal card_tuples) _).trans ((xp_add ..).symm.le.trans ?_)
  refine (xp_mono (y := -((148 : ℕ) * (1 : ℕ))) (by norm_num)).trans ?_
  rw [← Nat.cast_one (R := ℝ≥0∞), ← ofReal_frac]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_neg, Nat.cast_one (R := ℝ), one_div]
  exact inv_anti₀ (by positivity) (Nat.cast_one (R := ℝ) ▸ pow_le_exp (m := 1) (by norm_num) (by norm_num) 148)
end KeyReal
open MoulinUnaided.Box.KeyReal

theorem rarely : Rarely := fun p d h => by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have := lazy_power Ora.law p (pure true) d (θ := 1 / 2) (by norm_num) (by norm_num) tuples
    (fun x ω => .tie x.1 ω) (fun _ _ _ e => by cases e; rfl) (fun x _ => point x) against fun O => by
      rw [fixed_pure, PMF.pure_apply_self, ENNReal.one_rpow, mul_one]
      by_cases g : Good O
      · exact (h O g).trans le_add_self
      · exact (PMF.coe_le_one ..).trans ((bad_cover g).trans le_self_add)
  rw [show lazy Ora.law (pure true : X Bool) (fun _ => none) = PMF.pure true from rfl, PMF.pure_apply_self,
    ENNReal.one_rpow, mul_one, add_comm] at this
  exact this.trans (add_le_add_right bad_mean d)
end MoulinUnaided.Box
