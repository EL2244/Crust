import EarnedNearer.Proof.One
import EarnedNearer.Proof.Cond
/-! # The norm of a deficit given the sum, and the bound -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] {A : Matrix k ι Fq} {V : ι → ℝ} {κ : Choice} {h0 M : ℝ} {g t : ℕ}

theorem ratio_term_le {W c c' : ℝ} (W0 : 0 ≤ W) (c0 : 0 ≤ c) (c1 : 0 < c') (D : ℝ≥0∞) :
    (ENNReal.ofReal (c * W) * D) ^ 2 / .ofReal (c' * W) ≤ .ofReal (c ^ 2 / c') * (.ofReal W * D ^ 2) := by
  refine ENNReal.div_le_of_le_mul (le_of_eq ?_)
  have e : (c * W) ^ 2 = c ^ 2 / c' * (W * (c' * W)) := by field_simp
  rw [mul_pow, ← ENNReal.ofReal_pow (mul_nonneg c0 W0), e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul W0]
  ring
theorem mean_pi_one {T β : Type} [Fintype T] (Q : T → PMF β) (i : T) (f : β → ℝ≥0∞) : mean (pi Q) (fun y => f (y i)) = mean (Q i) f := by
  simpa only [mul_one, mean_const] using Subgaussian.mean_pi_apart Q i f (fun _ => 1) fun _ _ => rfl

variable (F : Fit κ h0 M g t) (hV : ∀ j, 0 < V j) (G : Good κ A V) (v : Fin t → ι → ℝ) (w : Fin t → k → Fq) (i : Fin t)
include F hV G
/-- The norm of the mean of θ⁺ given the sum. -/
theorem condSq_ramp : condSq (pi fun i => weighted (weight A V (v i) (w i))) (fun y => ∑ j, y j)
    (fun y => .ofReal (max (theta V M (v i) (y i)) 0)) ≤ .ofReal ((κ.e1 ^ (2 * t) * enHalf κ h0 * √(pairMean κ M t (len V (v i)))) ^ 2) := by
  obtain ⟨⟨a0, a1⟩, ⟨e0, -⟩, ⟨z0, z1⟩, -, g0⟩ := F.smoothing
  have h := F.half hV G
  have M0 := zero_lt_one.trans F.orders.1
  have ν0 : 0 ≤ len V (v i) := sqrt_nonneg _
  rcases ν0.eq_or_lt with c | c
  · have l := log_nonneg F.orders.1.le
    have e (y : ι → ℤ) : max (theta V M (v i) y) 0 = 0 :=
      max_eq_right (by rw [theta_eq hV M0, ← c, eq_zero_of_len hV c.symm]; simpa [ip] using l)
    refine condSq_le_mean.trans ?_
    simp [e]
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by have := F.holders.1; omega⟩
  have n1 : 1 ≤ n := by have := F.holders.1; omega
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have card : #(univ.erase i) = n := by simp
  have hs : (univ.erase i).Nonempty := card_pos.1 (by omega)
  have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  have E1 : 1 ≤ κ.e1 := F.e1_ge
  have En : 0 ≤ enHalf κ h0 := by linarith [F.e1_le_enHalf]
  have r0 : 0 < √(1 - κ.ζ') := sqrt_pos.2 (sub_pos.2 z1)
  have r1 : √(1 - κ.ζ') ≤ 1 := sqrt_le_one.2 (by linarith)
  set ν := len V (v i) with hν
  set b := ν * √(1 / (n + 1 : ℕ)) with hb
  set b' := ν * √(1 - 1 / (n + 1 : ℕ)) / √(1 - κ.ζ') with hb'
  have τ : (1 : ℝ) - 1 / (n + 1 : ℕ) = n / (n + 1) := by push_cast; field_simp; ring
  let D (Z : ι → ℤ) : ℝ≥0∞ := ∫⁻ x, .ofReal (max (ν ^ 2 / 2 - log M +
    b * -ip (((n : ℝ) + 1) • V) (fun j => Z j + (∑ i, v i) j) ((√(n + 1) / ν) • v i) + b' * x) 0) ∂gaussianReal 0 1
  have up (Z : ι → ℤ) : part (pi fun i => weighted (weight A V (v i) (w i))) (fun y => ∑ j, y j)
      (fun y => .ofReal (max (theta V M (v i) (y i)) 0)) Z ≤
      .ofReal (vol k * κ.e1 ^ n * enHalf κ h0 * weight A (((n : ℝ) + 1) • V) (∑ i, v i) (∑ i, w i) Z) * D Z := by
    have p := h.part_le v w hs (notMem_erase i univ) (by rw [cons_eq_insert, insert_erase (mem_univ i)])
      (fun y => .ofReal (max (theta V M (v i) y) 0)) Z
    rw [card] at p
    have key := ramp_theta (A := A) ramp_max hV F.orders.1 (τ := n / (n + 1)) (by positivity) (κ := { κ with ζ := 2 * κ.ζ, g0 := h0 })
      (by positivity) a1 z0 z1 g0 (G.above hV a0 fun j => by
        have := mul_le_mul_of_nonneg_left (h.share n1' j) a0.le
        linarith) (v i) (fun j => (Z j + (∑ i, v i) j) / (n + 1)) (w i)
    refine p.trans ((mul_le_mul' le_rfl key).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (weight_nonneg _ _ _ _ _))]
    congr 1
    · rw [enHalf, Choice.en, Choice.e1]; congr 1; field_simp
    · refine lintegral_congr fun x => ?_
      have e : ip V (fun j => (Z j + (∑ i, v i) j) / (n + 1)) (v i) = ip V (fun j => Z j + (∑ i, v i) j) (v i) / (n + 1) := by
        simp only [ip, sum_div]
        exact sum_congr rfl fun j _ => by ring
      have r : b * (√(n + 1) / ν / (n + 1)) = 1 / (n + 1) := by
        rw [hb, Nat.cast_succ, one_div, sqrt_inv]; field_simp
      rw [ip_scale, e, hb', τ]
      congr 3
      linear_combination ip V (fun j => Z j + (∑ i, v i) j) (v i) * r
  have down (Z : ι → ℤ) := h.le_sumLaw v w ⟨i, mem_univ i⟩ Z
  simp only [card_univ, Fintype.card_fin, Nat.cast_succ] at down
  have b2 : b ^ 2 = ν ^ 2 / (n + 1) := by rw [hb, mul_pow, sq_sqrt (by positivity), Nat.cast_succ, mul_one_div]
  have b2' : ν ^ 2 * n / (n + 1) ≤ b' ^ 2 := by
    rw [hb', τ, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by linarith), mul_div_assoc]
    exact le_div_self (by positivity) (by linarith) (by linarith)
  have sq := square_sum A (U := ((n : ℝ) + 1) • V) (fun j => mul_pos (by positivity) (hV j)) (ip_unit hV c (by positivity))
    (s := 1 / (2 * (n + 1))) (c := ν ^ 2 / 2 - log M) (b := b) (b' := b') (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    (h.above fun j => le_of_eq (by simp only [Pi.smul_apply, smul_eq_mul]; field_simp))
    (by rw [hb', τ]; positivity)
    (le_trans (by rw [b2]; gcongr; exact le_mul_of_one_le_right (sq_nonneg _) n1') b2')
    (le_trans (by
      rw [b2, one_sub_div (by positivity)]
      field_simp
      nlinarith) (mul_le_mul_of_nonneg_left b2' (sub_nonneg.2 (by rw [div_le_one (by positivity)]; linarith))))
    (H := fun x => .ofReal (max x 0)) (by fun_prop) (∑ i, v i) (∑ i, w i)
  refine (ENNReal.tsum_le_tsum fun Z => (ENNReal.div_le_div (pow_le_pow_left' (up Z) 2) (down Z)).trans
    (ratio_term_le (weight_nonneg _ _ _ _ _) (by positivity) (by positivity) _)).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (sq.trans (mul_le_mul' le_rfl (pairL_mono le_rfl (by positivity) (by positivity)
    (le_div_self (by positivity) r0 r1) le_rfl)))).trans ?_
  rw [← ofReal_pairMean, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have P0 := pairMean_nonneg κ M (n + 1) ν
  have k1 : 1 + 3 * κ.ε ≤ κ.e1 ^ 2 := by nlinarith [F.one_le_e1]
  rw [mul_pow _ √_, sq_sqrt P0, ← mul_assoc, show (1 + κ.ε) / (1 - κ.ε) = κ.e1 from rfl]
  refine mul_le_mul_of_nonneg_right ?_ P0
  calc _ = κ.e1 ^ (3 * n + 1) * (1 + 3 * κ.ε) * enHalf κ h0 ^ 2 := by field_simp; ring
    _ ≤ κ.e1 ^ (3 * n + 1) * κ.e1 ^ 2 * enHalf κ h0 ^ 2 := by gcongr
    _ ≤ _ := by
      rw [mul_pow, ← pow_add, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ E1 (by omega)) (sq_nonneg _)
/-- The norm of the deficit given the sum is at most 𝗇_t(ν). -/
theorem condSq_deficit {p : (ι → ℤ) → ℝ} (hp : ∀ y, InBand κ.d0 (theta V M (v i) y) (p y)) :
    condSq (pi fun i => weighted (weight A V (v i) (w i))) (fun y => ∑ j, y j)
      (fun y => .ofReal (1 - p (y i) * exp (-theta V M (v i) (y i)))) ≤ .ofReal (norm2 κ h0 M t (len V (v i)) ^ 2) := by
  have h := F.half hV G
  have M0 := zero_lt_one.trans F.orders.1
  have d0 := F.orders.2.2
  have E1 : 1 ≤ κ.e1 := F.e1_ge
  have En : 0 ≤ enHalf κ h0 := by linarith [F.e1_le_enHalf]
  have two : mean (weighted (weight A V (v i) (w i))) (fun y => ENNReal.ofReal (κ.d0 * exp (-theta V M (v i) y)) ^ 2) ≤
      .ofReal ((κ.e1 * κ.d0 * M * exp (len V (v i) ^ 2 / 2)) ^ 2) := by
    simp only [← ENNReal.ofReal_pow (mul_nonneg d0 (exp_pos _).le)]
    refine (h.mean_moved (c := κ.d0 ^ 2 * (M ^ 2 * exp (len V (v i) ^ 2))) (by positivity) (v i) (-v i) (w i) fun y => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · rw [mul_pow, mul_left_comm, weight_mul_exp_sq hV M0]; ring
    · have e : exp (len V (v i) ^ 2 / 2) ^ 2 = exp (len V (v i) ^ 2) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, mul_pow, e, mul_assoc, mul_assoc, show (1 + κ.ε) / (1 - κ.ε) = κ.e1 from rfl]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ E1 two_ne_zero) (by positivity)
  rw [← mean_pi_one (fun i => weighted (weight A V (v i) (w i))) i] at two
  have x0 : 0 ≤ κ.e1 ^ (2 * t) * enHalf κ h0 * √(pairMean κ M t (len V (v i))) := by positivity
  have y0 : 0 ≤ κ.e1 * κ.d0 * M * exp (len V (v i) ^ 2 / 2) := by positivity
  have sum := condSq_add_le x0 y0 (condSq_ramp F hV G v w i) (condSq_le_mean.trans two)
  rw [norm2]
  refine le_trans (condSq_mono fun y => ?_) sum
  exact (ENNReal.ofReal_le_ofReal (band_bounds (hp (y i))).2.2).trans ENNReal.ofReal_add_le
omit F hV G

theorem maskedSum : MaskedSum := by
  intro k ι _ _ _ A V κ h0 M g t F hV G w v p hc hp
  let second (i : Fin t) : ℝ := t * κ.a ^ 2 / 2 * exp (1 / 2 ^ 10) * norm2 κ h0 M t (len V (v i)) ^ 2
  let S : Finset (Fin t) := {i | g * first κ M (len V (v i)) ≤ 1 / 2 ^ 10 ∧ second i ≤ first κ M (len V (v i))}
  have g0 : (0 : ℝ) < g := by have := F.holders; exact_mod_cast (by omega : 0 < g)
  have key := renyi_masked (fun i => weighted fun y : ι → ℤ => if A *ᵥ red y = w i then phi V (fun j => y j) * p i y else 0)
    (fun i => weighted (weight A V (v i) (w i))) (fun i y => p i y * exp (-theta V M (v i) y))
    (fun i => (∑' y, weight A V (v i) (w i) y * (p i y * exp (-theta V M (v i) y))) / ∑' y, weight A V (v i) (w i) y)
    (fun i => first κ M (len V (v i))) (fun i => norm2 κ h0 M t (len V (v i))) S (ξ := 1 / 2 ^ 10) F.orders.2.1
    (fun i y => (band_bounds (hp i y)).1) (fun i y => (band_bounds (hp i y)).2.1)
    (fun i => div_pos (kept_pos F hV G (w i) (hc i) (hp i)) ((F.half hV G).mass_pos _ _))
    (fun i => real_apply F hV G (w i) (hc i) (hp i))
    (fun i => mul_le_mul_of_nonpos_left (log_le_log (by linarith [hc i]) (le_rate F hV G (w i) (hp i))) (by linarith [F.orders.2.1]))
    (by
      have c : (#S : ℝ) ≤ g := by exact_mod_cast (card_le_univ S).trans ((Fintype.card_fin t).trans_le F.holders.2)
      refine (sum_le_card_nsmul S _ (1 / 2 ^ 10 / (g : ℝ)) fun i hi => (le_div_iff₀' g0).2 (mem_filter.1 hi).2.1).trans ?_
      rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀' g0]
      gcongr)
    fun i _ => condSq_deficit F hV G v w i (hp i)
  simp only [Subgaussian.pi_eq_each, Fintype.card_fin] at key
  refine key.trans_eq (congrArg (fun x => ENNReal.ofReal (exp x)) ?_)
  rw [← sum_compl_add_sum S]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · have := fun c => mem_compl.1 hi (mem_filter.2 ⟨mem_univ i, c⟩)
    unfold gamma
    split_ifs with c
    exacts [(min_eq_left (not_le.1 fun c' => this ⟨c, c'⟩).le).symm, rfl]
  · rw [gamma, if_pos (mem_filter.1 hi).2.1, min_eq_right (mem_filter.1 hi).2.2]

theorem masses : Masses := by
  intro k ι _ _ _ A V κ h0 M g t F hV G w v p hc hp
  have M0 := zero_lt_one.trans F.orders.1
  have one {f : (ι → ℤ) → ℝ} (h0 : ∀ x, 0 ≤ f x) (hs : Summable f) (hp : 0 < ∑' x, f x) :
      ∑' x, ENNReal.ofReal (f x) ≠ 0 ∧ ∑' x, ENNReal.ofReal (f x) ≠ ⊤ :=
    ENNReal.ofReal_tsum_of_nonneg h0 hs ▸ ⟨(ENNReal.ofReal_pos.2 hp).ne', ENNReal.ofReal_ne_top⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, one (weight_nonneg A V v w) (summable_weight hV v w) ((F.half hV G).mass_pos v w)⟩
  simp only [real_eq F hV w (v := v)]
  exact one (fun y => div_nonneg (mul_nonneg (weight_nonneg _ _ _ _ _) (band_bounds (hp y)).1) M0.le)
    ((summable_kept hV w hp).div_const _) (by rw [tsum_div_const]; exact div_pos (kept_pos F hV G w hc hp) M0)
end EarnedNearer
