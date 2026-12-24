import Graupel.Proof.Delivery.HintPlan
/-! # Graupel: the low part of a uniform key lies below a law on 17 points, in convex order

For a convex f, the mean of f (x + t0) over a uniform coefficient of t, moved by at most 1/2, is at most the mean of f
over the points x + 512 j with j from -8 to 8, where the two ends have half the weight. Sums of independent coefficients
repeat the step. -/
noncomputable section
namespace Graupel.Luck.Hint.Order
open Classical Finset Function Common
open scoped BigOperators

/-- f is convex. -/
def Cvx (f : ℝ → ℝ) : Prop := ∀ x y l, 0 ≤ l → l ≤ 1 → f ((1 - l) * x + l * y) ≤ (1 - l) * f x + l * f y
/-- The mean of f over the 17 points. -/
def spread (f : ℝ → ℝ) (x : ℝ) : ℝ := (∑ j ∈ range 16, (f (x + 512 * (j - 8)) + f (x + 512 * (j - 7)))) / 32
/-- The low part of a coefficient, less 1/2 unless the coefficient is 0. -/
def half (t : Fq) : ℝ := if t = 0 then 0 else modpm t.val 8192 - 1 / 2
variable {f : ℝ → ℝ}

theorem Cvx.spread (h : Cvx f) : Cvx (Order.spread f) := fun x y l h0 h1 => by
  unfold Order.spread
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (by norm_num)
  have a := h (x + 512 * (j - 8)) (y + 512 * (j - 8)) l h0 h1
  have b := h (x + 512 * (j - 7)) (y + 512 * (j - 7)) l h0 h1
  rw [show (1 - l) * (x + 512 * (j - 8)) + l * (y + 512 * (j - 8)) = (1 - l) * x + l * y + 512 * ((j : ℝ) - 8) by ring] at a
  rw [show (1 - l) * (x + 512 * (j - 7)) + l * (y + 512 * (j - 7)) = (1 - l) * x + l * y + 512 * ((j : ℝ) - 7) by ring] at b
  linarith
theorem Cvx.iterate (h : Cvx f) (n : ℕ) : Cvx (Order.spread^[n] f) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact ih.spread
theorem Cvx.flip (h : Cvx f) : Cvx fun x => f (-x) := fun x y l h0 h1 => by
  have := h (-x) (-y) l h0 h1
  rwa [show (1 - l) * -x + l * -y = -((1 - l) * x + l * y) by ring] at this
theorem spread_flip (f : ℝ → ℝ) (x : ℝ) : spread (fun x => f (-x)) (-x) = spread f x := by
  unfold spread
  rw [← sum_range_reflect]
  refine congrArg (· / 32) (sum_congr rfl fun j hj => ?_)
  rw [Nat.cast_sub (by have := mem_range.1 hj; omega), add_comm]
  congr 2 <;> (push_cast; ring)
theorem Cvx.le_spread (h : Cvx f) (x : ℝ) : f x ≤ Order.spread f x := by
  have two : 2 * Order.spread f x = Order.spread f x + Order.spread (fun x => f (-x)) (-x) := by rw [spread_flip]; ring
  have : ∑ _j ∈ range 16, 4 * f x ≤ ∑ j ∈ range 16, ((f (x + 512 * (j - 8)) + f (x + 512 * (j - 7))) +
      (f (-(-x + 512 * (j - 8))) + f (-(-x + 512 * (j - 7))))) := sum_le_sum fun j _ => by
    have a := h (x + 512 * (j - 8)) (-(-x + 512 * (j - 8))) (1 / 2) (by norm_num) (by norm_num)
    have b := h (x + 512 * (j - 7)) (-(-x + 512 * (j - 7))) (1 / 2) (by norm_num) (by norm_num)
    rw [show (1 - 1 / 2) * (x + 512 * ((j : ℝ) - 8)) + 1 / 2 * (-(-x + 512 * (j - 8))) = x by ring] at a
    rw [show (1 - 1 / 2) * (x + 512 * ((j : ℝ) - 7)) + 1 / 2 * (-(-x + 512 * (j - 7))) = x by ring] at b
    linarith
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
  unfold Order.spread at two ⊢
  push_cast at this
  linarith

/-- The 512 midpoints of one cell. -/
theorem Cvx.cell (h : Cvx f) (a : ℝ) : ∑ i ∈ range 512, f (a + (i + 1 / 2)) ≤ 256 * (f a + f (a + 512)) := by
  have one (i : ℕ) (hi : i ∈ range 512) :
      f (a + (i + 1 / 2)) ≤ f a + (i + 1 / 2) / 512 * (f (a + 512) - f a) := by
    have lt : (i : ℝ) ≤ 511 := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
    have := h a (a + 512) ((i + 1 / 2) / 512) (by positivity) (by linarith)
    rw [show (1 - ((i : ℝ) + 1 / 2) / 512) * a + (i + 1 / 2) / 512 * (a + 512) = a + (i + 1 / 2) by ring] at this
    linarith
  refine (sum_le_sum one).trans (le_of_eq ?_)
  have tri (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1 / 2) = n ^ 2 / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_add_distrib, ← sum_mul, ← sum_div, tri, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

theorem sum_blocks (g : ℕ → ℝ) (a b : ℕ) : ∑ n ∈ range (a * b), g n = ∑ j ∈ range a, ∑ i ∈ range b, g (j * b + i) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
theorem sum_val (g : ℕ → ℝ) : ∑ t : Fq, g t.val = ∑ n ∈ range q, g n :=
  sum_bij (fun t _ => t.val) (fun t _ => mem_range.2 (ZMod.val_lt t)) (fun _ _ _ _ h => ZMod.val_injective q h)
    (fun n hn => ⟨n, mem_univ _, ZMod.val_cast_of_lt (mem_range.1 hn)⟩) fun _ _ => rfl

/-- One coefficient. -/
theorem Cvx.one (h : Cvx f) (x : ℝ) : 𝔼 t : Fq, f (x + half t) ≤ Order.spread f x := by
  let g (n : ℕ) : ℝ := f (x + if n = 0 then (0 : ℝ) else (modpm n 8192 : ℝ) - 1 / 2)
  have e (t : Fq) : f (x + half t) = g t.val := by simp only [g, half, ZMod.val_eq_zero]
  let κ (j : ℕ) : ℝ := if j < 8 then j else j - 16
  have cell (b j : ℕ) (hj : j < 16) : ∑ i ∈ range 512, g ((b * 16 + j) * 512 + i + 1) ≤
      256 * (f (x + 512 * κ j) + f (x + 512 * κ j + 512)) := by
    refine le_trans (le_of_eq (sum_congr rfl fun i hi => ?_)) (h.cell _)
    have hi := mem_range.1 hi
    have m : modpm (((b * 16 + j) * 512 + i + 1 : ℕ) : ℤ) 8192 = 512 * (if j < 8 then (j : ℤ) else j - 16) + i + 1 := by
      unfold modpm; split_ifs <;> omega
    simp only [g, κ, Nat.succ_ne_zero, if_false, m]
    congr 1
    split_ifs <;> (push_cast; ring)
  have turn : ∑ j ∈ range 16, (f (x + 512 * κ j) + f (x + 512 * κ j + 512)) = 32 * Order.spread f x := by
    unfold Order.spread
    rw [mul_div_cancel₀ _ (by norm_num), show 16 = 8 + 8 from rfl, sum_range_add, sum_range_add, add_comm]
    congr 1 <;> refine sum_congr rfl fun j hj => ?_
    · simp only [κ, if_neg (show ¬ 8 + j < 8 by omega)]
      congr 2 <;> (push_cast; ring)
    · simp only [κ, if_pos (mem_range.1 hj)]
      congr 2 <;> (push_cast; ring)
  have rest : ∑ n ∈ range (1023 * 16 * 512), g (n + 1) ≤ 1023 * (8192 * Order.spread f x) := by
    rw [sum_blocks, sum_blocks]
    refine (sum_le_sum (g := fun _ => 8192 * Order.spread f x) fun b _ => ?_).trans (by simp)
    refine (sum_le_sum fun j hj => cell b j (mem_range.1 hj)).trans (le_of_eq ?_)
    rw [← mul_sum, turn]; ring
  simp only [e]
  rw [Fintype.expect_eq_sum_div_card, sum_val, ZMod.card, show q = 1023 * 16 * 512 + 1 from rfl, sum_range_succ',
    div_le_iff₀ (by positivity)]
  have : g 0 = f x := by simp [g]
  have := h.le_spread x
  push_cast
  linarith
theorem Cvx.signed (h : Cvx f) {a : ℝ} (ha : a = 1 ∨ a = -1) (x : ℝ) : 𝔼 t : Fq, f (x + a * half t) ≤ Order.spread f x := by
  rcases ha with rfl | rfl
  · simpa using h.one x
  · have := h.flip.one (-x)
    rw [spread_flip] at this
    refine le_trans (le_of_eq (expect_congr rfl fun t _ => ?_)) this
    congr 1; ring

/-- A uniform function may have one value drawn again. -/
theorem expect_update {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (p : ι) (g : (ι → β) → ℝ) :
    𝔼 t, g t = 𝔼 t, 𝔼 v, g (update t p v) := by
  have inv : Involutive fun z : (ι → β) × β => (update z.1 p z.2, z.1 p) := fun z => by simp
  rw [← expect_product' univ univ fun t v => g (update t p v), univ_product_univ,
    Fintype.expect_equiv inv.toPerm (fun z => g (update z.1 p z.2)) (fun z => g z.1) fun _ => rfl, ← univ_product_univ,
    expect_product' univ univ fun t _ => g t]
  exact expect_congr rfl fun t _ => (Fintype.expect_const _).symm
/-- A signed sum of coefficients at distinct places. -/
theorem Cvx.sum {ι κ : Type} [Fintype κ] [DecidableEq κ] (π : ι → κ) (hπ : Injective π) (a : ι → ℝ) (s : Finset ι) (ha : ∀ e ∈ s, a e = 1 ∨ a e = -1) :
    ∀ {f : ℝ → ℝ}, Cvx f → ∀ x, 𝔼 t : κ → Fq, f (x + ∑ e ∈ s, a e * half (t (π e))) ≤ Order.spread^[#s] f x := by
  induction s using Finset.induction_on with
  | empty => intro f _ x; simp
  | insert e s he ih =>
    intro f h x
    rw [expect_update (π e), card_insert_of_notMem he, iterate_succ_apply]
    refine le_trans (expect_le_expect fun t _ => ?_) (ih (fun e' h' => ha e' (mem_insert_of_mem h')) h.spread x)
    refine le_trans (le_of_eq (expect_congr rfl fun v _ => ?_)) (h.signed (ha e (mem_insert_self ..)) _)
    have same : ∑ e' ∈ s, a e' * half (update t (π e) v (π e')) = ∑ e' ∈ s, a e' * half (t (π e')) :=
      sum_congr rfl fun e' h' => by rw [update_of_ne (hπ.ne (ne_of_mem_of_not_mem h' he))]
    refine congrArg f ?_
    rw [sum_insert he, update_self, same]
    ring

theorem half_near (t : Fq) : |(modpm t.val 8192 : ℝ) - half t| ≤ 1 / 2 := by
  unfold half
  split_ifs with h
  · subst h; simp [modpm]
  · rw [sub_sub_cancel]; norm_num
/-- A coefficient of c t0 is a signed sum of 49 coefficients of t0. -/
theorem scale_low {c : Challenge} (hc : GoodChallenge c) (i : Place) : ∃ (a : Fin 256 → ℝ) (s : Finset (Fin 256)), #s = 49 ∧
    (∀ e ∈ s, a e = 1 ∨ a e = -1) ∧ ∀ t : Point,
      -((scale c (low t) i : ℤ) : ℝ) = ∑ e ∈ s, a e * (modpm (t (finProdFinEquiv (i.divNat, e))).val 8192 : ℝ) := by
  obtain ⟨⟨o, rfl⟩, -, -, -, card⟩ := hc
  refine ⟨fun e => if e ≤ i.modNat then -sampleInBall o (i.modNat - e) else sampleInBall o (i.modNat - e),
    univ.filter fun e => sampleInBall o (i.modNat - e) ≠ 0, ?_, fun e he => ?_, fun t => ?_⟩
  · rw [← card]
    exact card_equiv (Equiv.subLeft i.modNat) fun e => by simp
  · have := (mem_filter.1 he).2
    dsimp only
    rcases sampleInBall_trit o (i.modNat - e) with h | h | h
    · rw [h]; split_ifs <;> simp
    · exact absurd h this
    · rw [h]; split_ifs <;> simp
  · rw [sum_filter]
    simp only [scale, ringMul, low_form, Int.cast_sum, Int.cast_mul, Int.cast_id, ← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : sampleInBall o (i.modNat - e) = 0
    · simp [h]
    · rw [if_pos h]; split_ifs <;> (push_cast; ring)
/-- For a convex f that rises with the distance, the mean over t lies below 49 steps. -/
theorem below {g : ℝ → ℝ} (h : Cvx f) (hg : ∀ u w, |w - u| ≤ 49 / 2 → g w ≤ f u) {c : Challenge} (hc : GoodChallenge c)
    (i : Place) (x : ℝ) : 𝔼 t : Point, g (x - scale c (low t) i) ≤ spread^[49] f x := by
  obtain ⟨a, s, card, ha, e⟩ := scale_low hc i
  have inj : Injective fun e : Fin 256 => (finProdFinEquiv (i.divNat, e) : Place) := fun _ _ h =>
    (Prod.mk.inj (finProdFinEquiv.injective h)).2
  refine le_trans (expect_le_expect fun t _ => hg _ _ ?_) (card ▸ Cvx.sum _ inj a s ha h x)
  rw [sub_eq_add_neg x, e, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ => 1 / 2) fun e he => ?_).trans (by rw [sum_const, card]; norm_num))
  rw [← mul_sub, abs_mul, show |a e| = 1 by rcases ha e he with h | h <;> simp [h], one_mul]
  exact half_near _
end Graupel.Luck.Hint.Order
