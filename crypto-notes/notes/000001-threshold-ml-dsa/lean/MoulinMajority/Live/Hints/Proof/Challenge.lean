import MoulinMajority.Live.Hints.Plan
import Moulin.Live.Proof.Gap
import Common.Tools.ChallengePsd
/-! # Challenges under the filter

The maps c(X) to c(X^a), for odd a, permute the roots of X^256 + 1 and keep the filter. So the mean of |c(ζ)|² over the
challenges that pass is the same at each root, and it is 49. -/
noncomputable section
set_option linter.constructorNameAsVariable false
namespace MoulinMajority.Live.Hints
open Common Finset Classical Common.Challenge
open Moulin.Live (Chal49)
open scoped ENNReal
attribute [local irreducible] ball

namespace Chal
/-! ## The maps -/
def mv (j k : Fin 256) : Fin 256 := ⟨(2 * j + 1) * k % 256, Nat.mod_lt _ (by norm_num)⟩
def sg (j k : Fin 256) : ℤ := if (2 * j.val + 1) * k % 512 < 256 then 1 else -1
def turn (j : Fin 256) (c : Fin 256 → ℤ) (k : Fin 256) : ℤ := sg j k * c (mv j k)
theorem sg_cases (j k : Fin 256) : sg j k = 1 ∨ sg j k = -1 := by unfold sg; split_ifs <;> simp
theorem odd_cancel {n a x y : ℕ} (h : (2 * a + 1) * x % 2 ^ n = (2 * a + 1) * y % 2 ^ n) : x % 2 ^ n = y % 2 ^ n :=
  Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow_left n (Nat.coprime_two_left.2 ⟨a, rfl⟩)) h
theorem mv_bij (j : Fin 256) : Function.Bijective (mv j) := Finite.injective_iff_bijective.1 fun k k' h => by
  have := odd_cancel (n := 8) (congrArg Fin.val h)
  exact Fin.ext (by omega)
theorem pow_mv {ζ : ℂ} (h : ζ ^ 256 = -1) (j k : Fin 256) : ζ ^ ((2 * j.val + 1) * k) = sg j k * ζ ^ (mv j k).val := by
  have h2 : ζ ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, h]; norm_num
  rw [← Nat.div_add_mod ((2 * j.val + 1) * k) 512, pow_add, pow_mul, h2, one_pow, one_mul, sg, mv]
  dsimp only
  generalize (2 * j.val + 1) * k = x
  split_ifs with l
  · rw [show x % 512 = x % 256 by omega]; simp
  · rw [show x % 512 = 256 + x % 256 by omega, pow_add, h]; simp
theorem eval_turn {ζ : ℂ} (h : ζ ^ 256 = -1) (j : Fin 256) (c : Fin 256 → ℤ) : evalAt (turn j c) (ζ ^ (2 * j.val + 1)) = evalAt c ζ := by
  rw [evalAt, evalAt, ← (mv_bij j).sum_comp fun m => (c m : ℂ) * ζ ^ (m : ℕ)]
  refine sum_congr rfl fun k _ => ?_
  rw [← pow_mul, pow_mv h, turn]
  rcases sg_cases j k with e | e <;> rw [e] <;> push_cast <;> ring
theorem turn_mem {w : ℕ} (j : Fin 256) {c : Fin 256 → ℤ} (h : c ∈ ball w) : turn j c ∈ ball w := by
  rw [mem_ball] at h ⊢
  refine ⟨fun k => ?_, Eq.trans ?_ h.2⟩
  · rcases sg_cases j k with e | e <;> rcases h.1 (mv j k) with f | f | f <;> simp [turn, e, f]
  · refine card_bijective (mv j) (mv_bij j) fun k => ?_
    rcases sg_cases j k with e | e <;> simp [turn, e]
theorem turn_inj (j : Fin 256) : Function.Injective (turn j) := fun c c' h => funext fun m => by
  obtain ⟨k, rfl⟩ := (mv_bij j).2 m
  have := congrFun h k
  rcases sg_cases j k with e | e <;> simpa [turn, e] using this
def root (j l : Fin 256) : Fin 256 := ⟨(2 * j + 1) * (2 * l + 1) % 512 / 2, by omega⟩
theorem root_odd (j l : Fin 256) : 2 * (root j l).val + 1 = (2 * j.val + 1) * (2 * l + 1) % 512 := by
  have : (2 * j.val + 1) * (2 * l + 1) = 2 * (2 * j * l + j + l) + 1 := by ring
  simp only [root]; omega
theorem root_bij (j : Fin 256) : Function.Bijective (root j) := Finite.injective_iff_bijective.1 fun l l' h => by
  have := odd_cancel (n := 9) (((root_odd j l).symm.trans (by rw [h])).trans (root_odd j l'))
  exact Fin.ext (by omega)
theorem zeta_root (j l : Fin 256) : zeta (root j l) = zeta l ^ (2 * j.val + 1) := by
  rw [zeta, zeta, root_odd, ← pow_mul, mul_comm (2 * l.val + 1)]
  conv_rhs => rw [← Nat.div_add_mod ((2 * j.val + 1) * (2 * l + 1)) 512, pow_add, pow_mul, om_pow_512, one_pow, one_mul]

/-! ## The filter in the spectrum -/
def flip (v : Fin 256 → ℝ) (m : Fin 256) : ℝ := if m = 0 then v 0 else -v (-m)
theorem ev_flip (v : Fin 256 → ℝ) (j : Fin 256) : ev (flip v) j = (starRingEnd ℂ) (ev v j) := by
  rw [ev, ev, map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_ofReal, map_pow, Equiv.neg_apply, flip]
  by_cases h : k = 0
  · subst h; simp
  have one : (starRingEnd ℂ) (zeta j) * zeta j = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_root (zeta_pow_256 j)]; norm_num
  have z : zeta j ^ (k : ℕ) ≠ 0 := pow_ne_zero _ fun e => by rw [e] at one; simp at one
  have e : ((-k : Fin 256) : ℕ) + k = 256 := by
    have : k.val ≠ 0 := fun e => h (Fin.ext e)
    rw [Fin.val_neg']; omega
  rw [if_neg (neg_ne_zero.2 h), neg_neg]
  refine mul_right_cancel₀ z ?_
  rw [mul_assoc, mul_assoc, ← pow_add, e, zeta_pow_256, ← mul_pow, one]
  push_cast; ring
def auto (c : Fin 256 → ℤ) (k : Fin 256) : ℝ := (Moulin.Poly.mul c (Moulin.Poly.conj c) k : ℤ)
theorem ev_cast (c : Fin 256 → ℤ) (j : Fin 256) : ev (fun k => c k) j = evalAt c (zeta j) := by simp [ev, evalAt]
theorem ev_auto (c : Fin 256 → ℤ) (j : Fin 256) : ev (auto c) j = (spec c (zeta j) : ℝ) := by
  have : auto c = conv c (flip fun k => c k) := funext fun k => by
    simp only [auto, Moulin.Poly.mul, Moulin.Poly.conj, Challenge.conv, Chal.flip]
    push_cast; rfl
  rw [this, ev_conv, ev_flip, ev_cast, Complex.mul_conj, spec, Complex.normSq_eq_norm_sq]
theorem flip_auto (c : Fin 256 → ℤ) : flip (auto c) = auto c := by
  have h := parseval (flip (auto c) - auto c)
  have z (j : Fin 256) : ev (flip (auto c) - auto c) j = 0 := by
    have : ev (flip (auto c) - auto c) j = ev (flip (auto c)) j - ev (auto c) j := by
      simp only [ev, Pi.sub_apply, ← sum_sub_distrib]; push_cast; exact sum_congr rfl fun _ _ => by ring
    rw [this, ev_flip, ev_auto, Complex.conj_ofReal, sub_self]
  simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h
  have s : ∑ k, (flip (auto c) - auto c) k ^ 2 = 0 := by linarith
  funext k
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s k (mem_univ k)))
theorem auto_zero {c : Fin 256 → ℤ} (h : c ∈ ball 49) : auto c 0 = 49 := by
  have := sum_sq_coeff h
  rw [auto, Moulin.Live.mul_conj_eq, ← Equiv.sum_comp (Equiv.neg (Fin 256)), ← Nat.cast_ofNat (n := 49), ← this]
  refine sum_congr rfl fun k _ => ?_
  by_cases e : k = 0
  · subst e; simp
  · have : ¬ -k ≤ 0 := fun l => e (neg_eq_zero.1 (nonpos_iff_eq_zero.1 l))
    simp [e, this]
theorem sum_halves (f : Fin 256 → ℝ) (even : ∀ k, f (-k) = f k) (mid : f 128 = 0) :
    ∑ k, f k = f 0 + 2 * ∑ k : Fin 256 with 1 ≤ k.val ∧ k.val ≤ 127, f k := by
  have e (k : Fin 256) : f k = (if k = 0 then f k else 0) + (if 1 ≤ k.val ∧ k.val ≤ 127 then f k else 0) +
      (if 1 ≤ (-k).val ∧ (-k).val ≤ 127 then f (-k) else 0) := by
    have v := Fin.val_neg' k
    have z : k = 0 ↔ k.val = 0 := Fin.ext_iff
    by_cases m : k = 128
    · subst m; simp [mid, even]
    have : k.val ≠ 128 := fun e => m (Fin.ext e)
    rw [even]
    split_ifs <;> first | (simp; done) | omega
  have n := Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => if 1 ≤ k.val ∧ k.val ≤ 127 then f k else 0
  simp only [Equiv.neg_apply] at n
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), sum_filter, n]
  ring
def fourth (c : Fin 256 → ℤ) : ℝ := ∑ j, spec c (zeta j) ^ 2
theorem fourth_eq {c : Fin 256 → ℤ} (h : c ∈ ball 49) :
    fourth c = 256 * (49 ^ 2 + 2 * (Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 : ℤ)) := by
  have p := parseval (auto c)
  have odd (k : Fin 256) (hk : k ≠ 0) : auto c (-k) = -auto c k := by
    have := congrFun (flip_auto c) k
    rw [flip, if_neg hk] at this; linarith
  rw [sum_halves (fun k => auto c k ^ 2) (fun k => by by_cases e : k = 0 <;> simp [e, odd]) (by
    have := odd 128 (by decide)
    rw [show (-128 : Fin 256) = 128 by decide] at this
    exact pow_eq_zero_iff two_ne_zero |>.2 (by linarith)), auto_zero h] at p
  simp only [ev_auto, Complex.norm_real, Real.norm_eq_abs, sq_abs] at p
  rw [fourth, p, Moulin.sides]; push_cast; rfl
theorem fourth_turn (j : Fin 256) (c : Fin 256 → ℤ) : fourth (turn j c) = fourth c := by
  rw [fourth, fourth, ← (root_bij j).sum_comp fun m => spec (turn j c) (zeta m) ^ 2]
  exact sum_congr rfl fun l _ => by rw [zeta_root, spec, eval_turn (zeta_pow_256 l), spec]
def passing : Finset (Fin 256 → ℤ) := {c ∈ ball 49 | Moulin.Filter c}
theorem sum_map {g : (Fin 256 → ℤ) → Fin 256 → ℤ} (inj : Function.Injective g) (h : ∀ c ∈ passing, g c ∈ passing)
    (f : (Fin 256 → ℤ) → ℝ) : ∑ c ∈ passing, f (g c) = ∑ c ∈ passing, f c := by
  rw [← sum_image (f := f) fun _ _ _ _ e => inj e, eq_of_subset_of_card_le (image_subset_iff.2 h) (card_image_of_injective _ inj).ge]
theorem turn_passing (j : Fin 256) : ∀ c ∈ passing, turn j c ∈ passing := fun c h => by
  obtain ⟨b, f⟩ := mem_filter.1 h
  refine mem_filter.2 ⟨turn_mem j b, ?_⟩
  have := fourth_turn j c
  rw [fourth_eq b, fourth_eq (turn_mem j b)] at this
  have e : ((Moulin.sides fun k => Moulin.Poly.mul (turn j c) (Moulin.Poly.conj (turn j c)) k ^ 2 : ℤ) : ℝ) =
    (Moulin.sides fun k => Moulin.Poly.mul c (Moulin.Poly.conj c) k ^ 2 : ℤ) := by linarith
  exact (Int.cast_injective e).trans_le f
theorem neg_passing : ∀ c ∈ passing, -c ∈ passing := fun c h => by
  obtain ⟨b, f⟩ := mem_filter.1 h
  rw [mem_ball] at b
  refine mem_filter.2 ⟨mem_ball.2 ⟨fun k => ?_, Eq.trans ?_ b.2⟩, le_of_eq_of_le ?_ f⟩
  · rcases b.1 k with e | e | e <;> simp [e]
  · simp [Challenge.weight]
  · refine congrArg _ (funext fun k => congrArg (· ^ 2) (sum_congr rfl fun e _ => ?_))
    simp only [Moulin.Poly.conj, Pi.neg_apply]; split_ifs <;> ring
theorem spec_mean (j : Fin 256) : ∑ c ∈ passing, spec c (zeta j) = #passing * 49 := by
  have one (j : Fin 256) : ∑ c ∈ passing, spec c (zeta j) = ∑ c ∈ passing, spec c om := by
    rw [← sum_map (turn_inj j) (turn_passing j) fun c => spec c (zeta j)]
    exact sum_congr rfl fun c _ => by rw [spec, zeta, eval_turn om_pow_256, spec]
  have all : ∑ j, ∑ c ∈ passing, spec c (zeta j) = #passing * (256 * 49) := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun c h => ?_
    have := parseval fun k => c k
    simp only [ev_cast, sq (c _ : ℝ), sum_sq_coeff (mem_filter.1 h).1] at this
    exact this
  simp only [one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all ⊢
  push_cast at all; linarith

/-! ## Squared lengths -/
theorem conv_mean (v : Fin 256 → ℝ) : ∑ c ∈ passing, ∑ k, conv c v k ^ 2 = #passing * (49 * ∑ k, v k ^ 2) := by
  have e (c : Fin 256 → ℤ) : 256 * ∑ k, conv c v k ^ 2 = ∑ j, spec c (zeta j) * ‖ev v j‖ ^ 2 := by
    rw [← parseval]; exact sum_congr rfl fun j _ => by rw [ev_conv, norm_mul, mul_pow, spec]
  have : 256 * ∑ c ∈ passing, ∑ k, conv c v k ^ 2 = #passing * 49 * (256 * ∑ k, v k ^ 2) := by
    rw [mul_sum, sum_congr rfl fun c _ => e c, sum_comm, ← parseval, mul_sum]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, spec_mean]
  linarith
theorem scale_mean (t : Vec 6 ℤ) : ∑ c ∈ passing, ∑ i, ((scale c t i : ℤ) : ℝ) ^ 2 = #passing * (49 * ∑ i, (t i : ℝ) ^ 2) := by
  have rows (f : Fin (6 * 256) → ℝ) : ∑ i, f i = ∑ r : Fin 6, ∑ k : Fin 256, f (finProdFinEquiv (r, k)) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have e (c : Fin 256 → ℤ) (r : Fin 6) (k : Fin 256) : ((scale c t (finProdFinEquiv (r, k)) : ℤ) : ℝ) =
      conv c (fun e => t (finProdFinEquiv (r, e))) k := by
    have h := finProdFinEquiv.symm_apply_apply (r, k)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
    simp only [scale, ringMul, Challenge.conv, h.1, h.2]; push_cast; rfl
  simp only [rows fun i => ((scale _ t i : ℤ) : ℝ) ^ 2, rows fun i => (t i : ℝ) ^ 2, e]
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_congr rfl fun r _ => conv_mean _
theorem cross_zero (t : Vec 6 ℤ) (i) : ∑ c ∈ passing, ((scale c t i : ℤ) : ℝ) = 0 := by
  have h := sum_map neg_injective neg_passing fun c => ((scale c t i : ℤ) : ℝ)
  have e (c : Fin 256 → ℤ) : ((scale (-c) t i : ℤ) : ℝ) = -((scale c t i : ℤ) : ℝ) := by
    simp only [Moulin.Live.scale_eq_sum, Pi.neg_apply, neg_mul, sum_neg_distrib, Int.cast_neg]
  simp only [e, sum_neg_distrib] at h
  linarith
theorem mean_passing (f : (Fin 256 → ℤ) → ℝ) (f0 : ∀ c, 0 ≤ f c) :
    mean (unif Chal49) (fun c => ind (Moulin.Filter c.1) * .ofReal (f c.1)) = .ofReal (∑ c ∈ passing, f c) / #(ball 49) := by
  rw [mean_unif, Fintype.card_coe, sum_coe_sort (ball 49) fun c => ind (Moulin.Filter c) * .ofReal (f c), passing,
    ENNReal.ofReal_sum_of_nonneg fun c _ => f0 c, sum_filter]
  congr 1
  exact sum_congr rfl fun c _ => by unfold ind; split_ifs <;> simp
end Chal
open Chal

theorem filteredMean : FilteredMean := fun t m => by
  have s : share = (#passing : ℝ≥0∞) / #(ball 49) := by
    have := mean_passing (fun _ => 1) fun _ => zero_le_one
    simp only [ENNReal.ofReal_one, mul_one, sum_const, nsmul_eq_mul, ENNReal.ofReal_natCast] at this
    exact this
  refine (mean_passing (fun c => ∑ i, ((scale c t i : ℤ) + m i) ^ 2) fun c => sum_nonneg fun _ _ => sq_nonneg _).trans ?_
  have e : ∑ c ∈ passing, ∑ i, (((scale c t i : ℤ) : ℝ) + m i) ^ 2 = #passing * (49 * ∑ i, (t i : ℝ) ^ 2 + ∑ i, m i ^ 2) := by
    have x : ∑ c ∈ passing, ∑ i, 2 * ((scale c t i : ℤ) : ℝ) * m i = 0 := by
      rw [sum_comm]; exact sum_eq_zero fun i _ => by rw [← sum_mul, ← mul_sum, cross_zero, mul_zero, zero_mul]
    simp only [add_sq, sum_add_distrib, scale_mean, x, sum_const, nsmul_eq_mul]; ring
  rw [e, s, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

theorem capped : Capped := fun t ht => by
  have one (i : Fin (6 * 256)) : mean (unif Chal49) (fun c => ind (170000 < |scale c.1 t i|)) ≤
      .ofReal (2 * Real.exp (-170000 ^ 2 / (2 * (49 * 4096 ^ 2)))) := by
    refine le_trans (mean_ind_mono _ fun c _ h => ?_) (Moulin.Live.proxy_tail (Moulin.Live.challenge_proxy
      (fun m => (Moulin.Live.convCoef t i m : ℝ)) (Moulin.Live.convCoef_le t (M := 4096) (fun j => by exact_mod_cast ht j) i)) (by norm_num) (by norm_num))
    rw [Moulin.Live.scale_eq_sum] at h
    exact_mod_cast h.le
  have num : Real.exp (-170000 ^ 2 / (2 * (49 * 4096 ^ 2))) ≤ 0.000072 / 3072 := by
    have a : Real.exp (-170000 ^ 2 / (2 * (49 * 4096 ^ 2))) ≤ Real.exp (-17.575) := Real.exp_le_exp.2 (by norm_num)
    refine a.trans ?_
    have b : (1.7768 : ℝ) ≤ Real.exp 0.575 := le_trans (by norm_num [sum_range_succ, Nat.factorial]) (Real.sum_le_exp_of_nonneg (by norm_num) 6)
    have c : (2.7182818 : ℝ) ^ 17 ≤ Real.exp 17 := by
      rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    rw [Real.exp_neg, show (17.575 : ℝ) = 17 + 0.575 by norm_num, Real.exp_add, inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_trans (by norm_num) (mul_le_mul c b (by norm_num) (Real.exp_pos _).le)
  refine (mean_mono _ fun c _ => Moulin.Live.ind_exists_le_sum _).trans ((mean_sum ..).trans_le ((sum_le_sum fun i _ => one i).trans ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)

theorem share_ge : Share := by
  have h := mean_ind_add_not (unif Chal49) fun c => Moulin.Filter c.1
  have : ENNReal.ofReal 0.0636 + .ofReal (298704 / 319005) ≤ share + .ofReal (298704 / 319005) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact (ENNReal.ofReal_le_one.2 (by norm_num)).trans (h.ge.trans (add_le_add le_rfl Moulin.Live.fails_filter))
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
end MoulinMajority.Live.Hints
