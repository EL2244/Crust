import Common.Tools.GaussTail
import Graupel.Model.Proof.Decode
import Graupel.Turns.Whole.Proof.TokenTools
import Graupel.Turns.Whole.Statement.Signer
/-! # Graupel with tokens: a lock that opens gives the string back -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Finset Function Common Real
open Graupel.Turns (lockLength)
open scoped ENNReal

theorem halves (n : ℕ) : (1 / 2 ^ (n + 1) + 1 / 2 ^ (n + 1) : ℝ≥0∞) = 1 / 2 ^ n := by
  rw [pow_succ, one_div, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
/-- Both tails of a discrete Gaussian at any centre, from an integer distance on. -/
theorem tail {s : ℝ} (hs : 0 < s) (u : ℝ) (T : ℕ) (h : 80 * s ^ 2 ≤ T ^ 2) :
    mean (gauss s u) (fun x => ind ((T : ℝ) ≤ |x - u|)) ≤ 1 / 2 ^ 39 := by
  have one (e : ℤ) (he : (e : ℝ) ^ 2 = 1) : mean (gauss s u) (fun x => ind ((T : ℝ) ≤ e * (x - u))) ≤ 1 / 2 ^ 40 := by
    have m := Gauss.mgf_eq hs.ne' u (T / s ^ 2 * e)
    rw [show u + T / s ^ 2 * e * s ^ 2 = u + ((T * e : ℤ) : ℝ) by push_cast; field_simp, Gauss.theta_add_int,
      mul_div_cancel_right₀ _ (Gauss.theta_pos' hs.ne' u).ne'] at m
    simp only [mul_assoc] at m
    refine (Gauss.chernoff _ (fun x : ℤ => e * (x - u)) (by positivity) m.le).trans ?_
    have a : (T / s ^ 2 * e) ^ 2 * s ^ 2 / 2 - T / s ^ 2 * T ≤ -(40 : ℝ) := by
      rw [mul_pow, he, show ((T : ℝ) / s ^ 2) ^ 2 * 1 * s ^ 2 / 2 - T / s ^ 2 * T = -(T ^ 2 / (2 * s ^ 2)) by field_simp; ring,
        neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    have b : exp (-40) ≤ 1 / 2 ^ 40 := by
      rw [exp_neg, one_div]
      refine inv_anti₀ (by positivity) ?_
      rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
    refine (ENNReal.ofReal_le_ofReal ((exp_le_exp.2 a).trans b)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
  refine le_trans (mean_ind_mono _ fun x _ hx => ?_)
    ((mean_ind_or_le _ _ _).trans ((add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))).trans_eq (halves 39)))
  simpa using le_abs.1 hx
/-- The symbol reads as 1. -/
def Reads (y : Lock.Symbol) : Prop := 512 ≤ y.val ∧ y.val < 1536
theorem reads {z : ℤ} {b : ℕ} (hb : b < 2) (h : |(z : ℝ) - 1024 * b| < 488) : Reads z ↔ b = 1 := by
  have h' : |z - 1024 * b| < 488 := by exact_mod_cast h
  have v : ((z : Lock.Symbol).val : ℤ) = z % 2048 := ZMod.val_intCast z
  rw [abs_lt] at h'
  unfold Reads
  omega
theorem misread (N : ℕ) [NeZero N] {w : ℝ} (pos : 0 < w) (narrow : w ≤ 49) {b : ℕ} (hb : b < 2) :
    mean ((wrappedDraw N w (0 + b / 2)).map Int.cast) (fun y : Lock.Symbol => ind ¬ (Reads y ↔ b = 1)) ≤ 1 / 2 ^ 38 := by
  simp only [wrappedDraw, realError, wireDraw, mean_bind, mean_map]
  refine mean_le _ fun r _ => ?_
  refine (mean_mono _ (g' := fun k : ℤ => ind (((14 : ℕ) : ℝ) ≤ |k - -gridPoint r|) + 1 / 2 ^ 39) fun k _ => ?_).trans ?_
  · by_cases c : ((14 : ℕ) : ℝ) ≤ |k - -gridPoint r|
    · exact (mean_ind_le_one ..).trans ((ind_pos c).ge.trans le_self_add)
    refine le_add_left ((mean_ind_mono _ fun z _ hz => ?_).trans (tail pos _ 450 (by push_cast; nlinarith)))
    refine not_lt.1 fun lt => hz (reads hb ?_)
    rw [not_le, abs_lt] at c
    rw [abs_lt] at lt ⊢
    push_cast at c lt
    constructor <;> linarith
  · rw [mean_add_const]
    exact (add_le_add_left (tail (by norm_num) _ 14 (by norm_num)) _).trans_eq (halves 38)
/-- Eight of fifteen rare and independent events. -/
theorem majority {β : Type} (p : Fin 15 → PMF β) (W : β → Prop) [DecidablePred W] (h : ∀ r, mean (p r) (fun y => ind (W y)) ≤ 1 / 2 ^ 38) :
    mean (each 15 p) (fun y => ind (8 ≤ #{r | W (y r)})) ≤ 1 / 2 ^ 289 := by
  let g (y : β) : ℝ≥0∞ := if W y then 2 ^ 38 else 1
  have two (r) : mean (p r) g ≤ 2 := by
    refine (mean_mono _ (g' := fun y => 2 ^ 38 * ind (W y) + 1) fun y _ => ?_).trans ?_
    · by_cases c : W y <;> simp [g, c]
    rw [mean_add_const, mean_mul]
    refine (add_le_add_left (mul_le_mul_right (h r) _) _).trans_eq ?_
    rw [mul_one_div, ENNReal.div_self (by simp) (by simp), one_add_one_eq_two]
  refine (mean_mono _ (g' := fun y => 1 / 2 ^ 304 * ∏ r, g (y r)) fun y _ => ?_).trans ?_
  · by_cases c : 8 ≤ #{r | W (y r)}
    swap; · rw [ind_neg c]; exact zero_le
    rw [ind_pos c, prod_ite, prod_const, prod_const_one, mul_one, one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by omega)
  · rw [mean_mul, Gauss.mean_each_prod p fun _ => g]
    refine (mul_le_mul_right (prod_le_prod' fun r _ => two r) _).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin, mul_comm, mul_one_div, ENNReal.div_eq_div_iff, ← pow_add] <;> simp
theorem bit_lt (sd : Key) (t : ℕ) : bit sd t < 2 := Nat.mod_lt _ two_pos
theorem bit_eq (sd : Key) (i : Fin 32) {b : ℕ} (hb : b < 8) : bit sd (8 * i + b) = (sd i).val / 2 ^ b % 2 := by
  rw [← (Model.bytes_sum (fun i => (sd i).val) fun i => (sd i).2).2 i, bit, pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  generalize _ / (2 ^ 8) ^ i.val = x
  interval_cases b <;> omega
theorem decode_eq {sd : Key} {y : ℕ → Lock.Symbol}
    (h : ∀ t ∈ range 256, ¬ 8 ≤ #{r : Fin 15 | ¬ (Reads (y (15 * t + r)) ↔ bit sd t = 1)}) : decode y = sd := by
  have count (P : ℕ → Prop) [DecidablePred P] : #{r ∈ range 15 | P r} = #{r : Fin 15 | P r} := by
    rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range fun r => if P r then 1 else 0]
  have one (t) (ht : t < 256) : 8 ≤ #{r ∈ range 15 | 512 ≤ (y (15 * t + r)).val ∧ (y (15 * t + r)).val < 1536} ↔ bit sd t = 1 := by
    have := h t (mem_range.2 ht)
    have all := card_filter_add_card_filter_not (s := univ) fun r : Fin 15 => Reads (y (15 * t + r))
    rw [count, show #{r : Fin 15 | 512 ≤ (y (15 * t + r)).val ∧ (y (15 * t + r)).val < 1536} = #{r : Fin 15 | Reads (y (15 * t + r))}
      from congrArg _ (filter_congr_decidable ..).symm]
    rw [card_univ, Fintype.card_fin] at all
    by_cases c : bit sd t = 1 <;> simp only [c, iff_true, iff_false, not_not] at this ⊢ <;> omega
  funext i
  have : ∀ b ∈ range 8, (if 8 ≤ #{r ∈ range 15 | 512 ≤ (y (15 * (8 * i + b) + r)).val ∧ (y (15 * (8 * i + b) + r)).val < 1536}
      then 2 ^ b else 0) = (sd i).val / 2 ^ b % 2 * 2 ^ b := fun b hb => by
    have hb := mem_range.1 hb
    have := bit_lt sd (8 * i + b)
    simp only [one _ (show 8 * i.val + b < 256 by omega), ← bit_eq sd i hb]
    split_ifs with c
    · rw [c, one_mul]
    · rw [show bit sd (8 * i + b) = 0 by omega, zero_mul]
  rw [decode, sum_congr rfl this, Model.sum_mod_pow]
  exact Fin.ext ((Nat.mod_mod _ 256).trans (Nat.mod_eq_of_lt (sd i).2))
/-- The symbols on the further places. -/
def further (n : ℕ) (y : Fin (n + 3840) → Lock.Symbol) (t : ℕ) : Lock.Symbol := if h : n + t < n + 3840 then y ⟨_, h⟩ else 0
theorem missed (C : Caps) {Y : Type} (o : Entry Y) (x : Shut) (h : lockLength #o.A ≤ 10380) (sd : Key) :
    mean (placed C ((o.close x h).ask sd) 0) (fun y => ind (decode (further (lockLength #o.A) y) ≠ sd)) ≤ 1 / 2 ^ 250 := by
  refine (mean_ind_mono _ fun y _ hy => ?_).trans ((mean_ind_exists_le (range 256) _ fun t y =>
    8 ≤ #{r : Fin 15 | ¬ (Reads (further (lockLength #o.A) y (15 * t + r)) ↔ bit sd t = 1)}).trans ?_)
  · by_contra c
    exact hy (decode_eq fun t ht u => c ⟨t, ht, u⟩)
  refine (sum_le_card_nsmul _ _ (1 / 2 ^ 289) fun t ht => ?_).trans ?_
  · have ht := mem_range.1 ht
    let e (r : Fin 15) : Fin (lockLength #o.A + 3840) := ⟨lockLength #o.A + (15 * t + r), by omega⟩
    have he : Injective e := fun a b z => Fin.ext (by have := congrArg Fin.val z; simp only [e] at this; omega)
    have read (y) (r : Fin 15) : further (lockLength #o.A) y (15 * t + r) = y (e r) := dif_pos (e r).2
    simp only [read]
    refine (Tool.mean_each_part _ he fun y => ind (8 ≤ #{r | ¬ (Reads (y r) ↔ bit sd t = 1)})).trans_le
      (majority _ (fun y => ¬ (Reads y ↔ bit sd t = 1)) fun r => le_trans (le_of_eq ?_) (misread (2 ^ C.bits) x.pos x.narrow (bit_lt sd t)))
    have off : ((o.close x h).ask sd).offset (e r) = bit sd t / 2 := by
      refine (if_neg (by simp [e])).trans ?_
      rw [show ((e r).val - lockLength #o.A) / 15 = t by simp only [e]; omega]
    rw [off]; rfl
  · rw [card_range, nsmul_eq_mul, mul_one_div, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp), show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
end Graupel.Proof.Sign.Tokens
