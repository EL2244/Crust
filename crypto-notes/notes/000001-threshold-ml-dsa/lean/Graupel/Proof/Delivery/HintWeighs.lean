import Graupel.Proof.Delivery.HintWeighsNear
/-! # Graupel: the chance that the score is small and one coefficient takes a hint

The other places are sums of two nearly uniform terms, so the score is small with a chance that the distribution function
bounds. The least signer's value at the coefficient then crosses the edge of a bucket with a chance that grows with the
second part less c t0 and less the errors of rounding of the other terms. The mean over the key lies below a parabola, and
the errors are symmetric and at most 256. -/
noncomputable section
namespace Graupel.Luck.Hint.Weighs
open Classical Finset Function Common
open scoped BigOperators

/-! ## The errors of rounding -/
theorem err_eq (x : Fq) : err x = x.val - (8380417 : ℝ) / 16384 * digit x.val := by
  rw [err, digit]; norm_num [q]
theorem err_abs (x : Fq) : |err x| ≤ 256 := by
  have a : 16760834 * digit x.val ≤ 32768 * x.val + 8380417 ∧ 32768 * x.val + 8380417 ≤ 16760834 * digit x.val + 16760834 := by
    simp only [digit, q]; omega
  have a₁ : (16760834 : ℝ) * digit x.val ≤ 32768 * x.val + 8380417 := by exact_mod_cast a.1
  have a₂ : (32768 : ℝ) * x.val + 8380417 ≤ 16760834 * digit x.val + 16760834 := by exact_mod_cast a.2
  rw [err_eq, abs_le]
  constructor <;> linarith
theorem err_neg (x : Fq) : err (-x) = -err x := by
  have hx : x.val < 8380417 := ZMod.val_lt x
  rw [err_eq, err_eq, ZMod.neg_val]
  split_ifs with h
  · subst h; simp [digit, q]
  · have a : digit (q - x.val) + digit x.val = 16384 := by simp only [digit, q]; omega
    have b : (digit (q - x.val) : ℝ) + digit x.val = 16384 := by exact_mod_cast a
    rw [Nat.cast_sub hx.le, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
    linarith
theorem rot_neg (g : ZMod 512) (v : Point) : rot g (-v) = -rot g v := by
  funext i
  simp [rot, scale, ringMul]
/-- The errors of the other terms at one coefficient add at most their squares. -/
theorem errors (S : Finset Party) (g : ZMod 512) (i : Place) (x : ℝ) :
    𝔼 z : (Party → Point) × Point × Fq, (x - (err z.2.2 + (∑ j ∈ S, err (z.1 j i) + err (rot g z.2.1 i)))) ^ 2 ≤
      x ^ 2 + (#S + 2) * 65536 := by
  have many (S : Finset Party) : 𝔼 z : (Party → Point) × Point × Fq, (x - ∑ j ∈ S, err (z.1 j i)) ^ 2 ≤ x ^ 2 + #S * 65536 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      simp only [sum_insert hj, add_comm (err _), ← sub_sub]
      let σ (r : Party → Point) : Party → Point := update r j (-r j)
      have inv : Involutive σ := fun r => by simp [σ]
      refine (mean_sq_sub (inv.toPerm.prodCongr (.refl _)) (X := fun z => x - ∑ j ∈ S, err (z.1 j i))
        (Y := fun z => err (z.1 j i)) (fun z => ?_) (fun z => ?_) fun z => err_abs _).trans ?_
      · refine congrArg (x - ·) (sum_congr rfl fun l hl => ?_)
        show err (update z.1 j (-z.1 j) l i) = _
        rw [update_of_ne (ne_of_mem_of_not_mem hl hj)]
      · show err (update z.1 j (-z.1 j) j i) = _
        rw [update_self, Pi.neg_apply, err_neg]
      · rw [card_insert_of_notMem hj]; push_cast; linarith
  have one := mean_sq_sub (α := (Party → Point) × Point × Fq) ((Equiv.refl _).prodCongr ((Equiv.neg _).prodCongr (.refl _)))
    (X := fun z => x - ∑ j ∈ S, err (z.1 j i)) (Y := fun z => err (rot g z.2.1 i)) (fun z => rfl)
    (fun z => by show err (rot g (-z.2.1) i) = _; rw [rot_neg, Pi.neg_apply, err_neg]) fun z => err_abs _
  have two := mean_sq_sub (α := (Party → Point) × Point × Fq) ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (.neg _)))
    (X := fun z => x - ∑ j ∈ S, err (z.1 j i) - err (rot g z.2.1 i)) (Y := fun z => err z.2.2) (fun z => rfl)
    (fun z => err_neg _) fun z => err_abs _
  refine le_trans (le_of_eq (expect_congr rfl fun z _ => by ring)) (two.trans ?_)
  linarith [many S]

/-! ## One coefficient -/
theorem slope_nonneg (T d : ℕ) : 0 ≤ slope T d := expect_nonneg fun _ _ => ind_nonneg _
theorem slope_mono (T : ℕ) : Monotone (slope T) := fun d d' h => mean_mono fun w => by
  have : T - ((122 - d) ^ 2 + 3) / 4 ≤ T - ((122 - d') ^ 2 + 3) / 4 :=
    Nat.sub_le_sub_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) 2) 3)) T
  unfold ind
  split_ifs with a b
  · exact le_rfl
  · exact absurd (a.trans this) b
  all_goals norm_num
theorem mean_zip {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] (F : (ι → Ω) → (ι → Ω) → ℝ) :
    𝔼 v, 𝔼 a, F v a = 𝔼 w : ι → Ω × Ω, F (fun j => (w j).1) fun j => (w j).2 := by
  rw [← mean_pair fun z : (ι → Ω) × (ι → Ω) => F z.1 z.2]
  exact (Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Ω) fun _ => Ω) _ _ fun _ => rfl).symm
theorem one_out' {Ω P : Type} [Fintype Ω] [Fintype P] {N n : ℕ} (hN : N = n + 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin N)
    (g : Fin N → Ω → P) (hg : ∀ j p, 𝔼 x, ind (g j x = p) ≤ ρ / Fintype.card P) (f : P → ℕ) (T : ℕ) (H : Ω → Prop) :
    𝔼 w : Fin N → Ω, ind (∑ j, f (g j (w j)) ≤ T ∧ H (w i)) ≤ ρ ^ n * 𝔼 x, cdf f n (T - f (g i x)) * ind (H x) := by
  subst hN; exact one_out hρ i g hg f T H
theorem slope_place (T : ℕ) (p : Fin 1024) : cdf up 1535 (T - up p) = slope T (min p.val (1024 - p.val)) := by
  rw [slope, up, pen]
section
variable (S : Finset Party) (V : Vec 6 ℤ) (c : Challenge) (i : Place) (r : Party → Point) (b t : Point)
/-- The digits of the other signers and of the second column. -/
def others (j : Place) : ZMod (2 ^ 14) := ∑ l ∈ S, round1 (r l j) + round1 (b j)
/-- The coefficient takes a hint, for the values z of the least signer's point and of the first column. -/
def Crosses (z : Fq × Fq) : Prop :=
  useHint false (z.1 + (z.2 + (∑ l ∈ S, r l i + b i)) - ((V - scale c (low t)) i : ℤ)) ≠
    (((round1 z.1 + round1 z.2 + others S r b i + 512).val / 1024 : ℕ) : ZMod 16)
theorem digits_eq (k : Fin 8192) (v a0 a1 : Point) (j : Place) : digits S (v, r, a0, a1, t) k j =
    round1 (v j) + round1 (rot (k.val : ZMod 512) a0 j) + others S r (rot (k.val / 512 : ℕ) a1) j := by
  have e (w : Point) : round14 w j = round1 (w j) := rfl
  simp only [digits, Pi.add_apply, Finset.sum_apply, e, others]
  abel
theorem hints_iff (k : Fin 8192) (v a0 a1 : Point) : hints S V c (v, r, a0, a1, t) k i ↔
    Crosses S V c i r (rot (k.val / 512 : ℕ) a1) t (v i, rot (k.val : ZMod 512) a0 i) := by
  have p : point S V c (v, r, a0, a1, t) k i = v i + (rot (k.val : ZMod 512) a0 i +
      (∑ l ∈ S, r l i + rot (k.val / 512 : ℕ) a1 i)) - ((V - scale c (low t)) i : ℤ) := by
    have e (w : Vec 6 ℤ) : modq w i = w i := rfl
    simp only [point, Pi.add_apply, Finset.sum_apply, Pi.sub_apply (_ : Point), e]
    abel
  rw [hints, decide_eq_true_iff, p, roundedHigh, digits_eq, Crosses]
theorem crossing (geo : Geometry) (T : ℕ) (a : Fq) :
    𝔼 v : Fq, cdf up 1535 (T - up (place (round1 v + round1 a + others S r b i))) * ind (Crosses S V c i r b t (v, a)) ≤
      16 / q * climb (slope T) (|V i - (err a + (∑ j ∈ S, err (r j i) + err (b i))) - scale c (low t) i| + 260) := by
  have key := geo (digit a.val + (∑ l ∈ S, digit (r l i).val + digit (b i).val) : ℕ)
    (a.val + (∑ l ∈ S, (r l i).val + (b i).val) : ℕ) ((V - scale c (low t)) i)
    (fun p => slope T (min p.val (1024 - p.val))) (slope T) (slope_mono T) (slope_nonneg T) fun _ => le_rfl
  have x (v : Fq) : (((2 ^ 15 * v.val + q) / (2 * q) : ℕ) : ZMod (2 ^ 14)) +
      (((digit a.val + (∑ l ∈ S, digit (r l i).val + digit (b i).val) : ℕ) : ℤ) : ZMod (2 ^ 14)) =
      round1 v + round1 a + others S r b i := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_sum, add_assoc]
    simp only [others, round1, digit]
  have y : (((a.val + (∑ l ∈ S, (r l i).val + (b i).val) : ℕ) : ℤ) : Fq) = a + (∑ l ∈ S, r l i + b i) := by
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    simp only [ZMod.natCast_zmod_val]
  simp only [x, y] at key
  simp only [slope_place, Crosses]
  refine key.trans (le_of_eq (congrArg (fun u : ℝ => 16 / q * climb (slope T) (|u| + 260)) ?_))
  simp only [err_eq, Pi.sub_apply, sum_sub_distrib, ← mul_sum, show ((q : ℕ) : ℝ) = 8380417 by norm_num [q]]
  push_cast
  ring
end
theorem inner (geo : Geometry) (T : ℕ) (S : Finset Party) (V : Vec 6 ℤ) (c : Challenge) (k : Fin 8192) (i : Place)
    (r : Party → Point) (a1 t : Point) :
    𝔼 v : Point, 𝔼 a0 : Point, ind (coarse (digits S (v, r, a0, a1, t) k) ≤ T ∧ hints S V c (v, r, a0, a1, t) k i) ≤
      (1 + 1 / 10 ^ 8) ^ 1535 * 𝔼 a : Fq, 16 / q * climb (slope T)
        (|V i - (err a + (∑ j ∈ S, err (r j i) + err (rot (k.val / 512 : ℕ) a1 i))) - scale c (low t) i| + 260) := by
  simp only [coarse, digits_eq, hints_iff]
  generalize rot (k.val / 512 : ℕ) a1 = b
  have turn (F : Point → ℝ) : 𝔼 a0 : Point, F (rot (k.val : ZMod 512) a0) = 𝔼 a, F a :=
    Fintype.expect_bijective (rot (k.val : ZMod 512)) (bijective_iff_has_inverse.2
      ⟨rot (-(k.val : ZMod 512)), rot_neg_rot _, rot_rot_neg _⟩) _ _ fun _ => rfl
  let F (v a : Point) : ℝ :=
    ind (∑ j, up (place (round1 (v j) + round1 (a j) + others S r b j)) ≤ T ∧ Crosses S V c i r b t (v i, a i))
  refine (expect_congr rfl fun v _ => turn (F v)).trans_le ((mean_zip F).trans_le ?_)
  refine (one_out' (Ω := Fq × Fq) (n := 1535) (ρ := 1 + 1 / 10 ^ 8) (by norm_num) (by norm_num) i
    (fun j z => place (round1 z.1 + round1 z.2 + others S r b j)) (fun j p => near (others S r b j) p) up T
    (Crosses S V c i r b t)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mean_pair, mean_swap]
  exact mean_mono fun a => crossing S V c i r b t geo T a

/-! ## The whole -/
theorem small_power : ((1 : ℝ) + 1 / 10 ^ 8) ^ 1535 ≤ 1.0001 := by
  have a : ((1 : ℝ) + 1 / 10 ^ 8) ^ 1535 ≤ Real.exp (1535 * (1 / 10 ^ 8)) := by
    rw [show (1535 : ℝ) = (1535 : ℕ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 10 ^ 8 : ℝ)]) _
  exact a.trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
theorem weighted (geo : Geometry) {T : ℕ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (smooth : Smooth T α β) : Weighted T α β :=
  fun S V c k i good => by
  let η (r : Party → Point) (a1 : Point) (a : Fq) : ℝ :=
    err a + (∑ j ∈ S, err (r j i) + err (rot (k.val / 512 : ℕ) a1 i))
  have order (F : Model → ℝ) : 𝔼 m, F m = 𝔼 r, 𝔼 a1, 𝔼 t, 𝔼 v, 𝔼 a0, F (v, r, a0, a1, t) := by
    simp only [mean_pair]
    rw [mean_swap]
    refine expect_congr rfl fun r _ => ?_
    calc _ = 𝔼 v, 𝔼 a1, 𝔼 t, 𝔼 a0, F (v, r, a0, a1, t) :=
          expect_congr rfl fun v _ => (mean_swap _).trans (expect_congr rfl fun a1 _ => mean_swap _)
      _ = _ := (mean_swap _).trans (expect_congr rfl fun a1 _ => mean_swap _)
  rw [order]
  calc _ ≤ 𝔼 r, 𝔼 a1, (1 + 1 / 10 ^ 8) ^ 1535 * 𝔼 a, (α + β * (V i - η r a1 a) ^ 2) :=
        mean_mono fun r => mean_mono fun a1 => by
          refine (mean_mono fun t => inner geo T S V c k i r a1 t).trans ?_
          rw [← mul_expect, mean_swap]
          exact mul_le_mul_of_nonneg_left (mean_mono fun a => smooth c i _ good) (by positivity)
    _ = (1 + 1 / 10 ^ 8) ^ 1535 * (α + β * 𝔼 z : (Party → Point) × Point × Fq, (V i - η z.1 z.2.1 z.2.2) ^ 2) := by
        simp only [mean_pair, expect_add_distrib, Fintype.expect_const, ← mul_expect]
    _ ≤ _ := mul_le_mul small_power (add_le_add le_rfl (mul_le_mul_of_nonneg_left (errors S _ i _) hβ))
        (add_nonneg hα (mul_nonneg hβ (expect_nonneg fun _ _ => sq_nonneg _))) (by norm_num)
theorem weighs : Weighs := fun geo smooth => weighted geo (by norm_num [alpha]) (by norm_num [beta]) smooth
end Graupel.Luck.Hint.Weighs
