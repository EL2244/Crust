import LowerBounds.Exact.Proof.Law
/-! # The draw that decides whether a simulated attempt calls the signer

A simulated view passes with some chance `a`. The draw calls the signer with a chance `c` for which
`c · Σ_{i ≤ L} (1 - a)^i` lies in `[1 - 2^-300, 1]`. Then the real attempt and the simulation that calls a signer of
`L + 1` passes differ by at most the gap of one view and `2^-299`; the last lemma is the inequality between the parts. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common
open scoped BigOperators ENNReal

variable {α β γ : Type}

/-- The chance of `x`, as a real number. -/
def pr (p : Plain α) (x : α) : ℝ := (law p x).toReal
/-- The chance that a program gives true, as a real number. -/
def Pr' (p : Plain Bool) : ℝ := (prob p).toReal

theorem pr_nonneg (p : Plain α) (x : α) : 0 ≤ pr p x := ENNReal.toReal_nonneg
theorem pr_le_one (p : Plain α) (x : α) : pr p x ≤ 1 := by
  rw [pr, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
theorem Pr'_range (p : Plain Bool) : 0 ≤ Pr' p ∧ Pr' p ≤ 1 := ⟨pr_nonneg p true, pr_le_one p true⟩

theorem tsum_option (f : Option γ → ℝ≥0∞) : ∑' o, f o = f none + ∑' x, f (some x) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  rw [← (Option.some_injective γ).tsum_eq]
  · simp
  · intro o ho; cases o <;> simp_all

theorem tsum_map (μ : PMF β) (o : β → α) (X : α → ℝ≥0∞) : ∑' b, μ b * X (o b) = ∑' a, μ.map o a * X a := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [tsum_eq_single (o b)] <;> simp +contextual

theorem law_bind_apply (p : Plain α) (f : α → Plain β) (x : β) : law (p >>= f) x = ∑' a, law p a * law (f a) x := by
  rw [law_bind, PMF.bind_apply]

theorem pr_bind [Fintype β] (p : Plain β) (f : β → Plain α) (x : α) : pr (p >>= f) x = ∑ b, pr p b * pr (f b) x := by
  rw [pr, law_bind_apply, tsum_fintype, ENNReal.toReal_sum fun b _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_mul, pr]

theorem pr_sum [Fintype α] (p : Plain α) : ∑ x, pr p x = 1 := by
  have h := (law p).tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_one, ← h, ENNReal.toReal_sum fun x _ => PMF.apply_ne_top _ _]
  rfl

theorem pr_pure [DecidableEq α] (a x : α) : pr (pure a : Plain α) x = if x = a then 1 else 0 := by
  rw [pr, law_pure, PMF.pure_apply]
  split_ifs <;> simp

theorem pr_unif_bind [Fintype β] [Nonempty β] (f : β → Plain α) (x : α) :
    pr (sample (unif β) >>= f) x = ∑ b, pr (f b) x / Fintype.card β := by
  rw [pr_bind]
  refine sum_congr rfl fun b _ => ?_
  rw [pr, law_sample, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

theorem pr_map [Fintype β] [DecidableEq α] (g : β → α) (p : Plain β) (x : α) :
    pr (g <$> p) x = ∑ b, if g b = x then pr p b else 0 := by
  rw [prog_map_eq, pr_bind]
  refine sum_congr rfl fun b _ => ?_
  rw [pr_pure]
  split_ifs with h1 h2 h2 <;> simp_all

theorem firstSome_succ_apply (p : Plain (Option α)) (n : ℕ) (x : Option α) :
    law (firstSome p (n + 1)) x = law p none * law (firstSome p n) x +
      ∑' a, law p (some a) * law (pure (some a) : Plain (Option α)) x := by
  show law (p >>= fun o => o.elim (firstSome p n) fun a => pure (some a)) x = _
  rw [law_bind_apply, tsum_option]
  rfl

theorem first_none (p : Plain (Option α)) (n : ℕ) : law (firstSome p n) none = law p none ^ n := by
  induction n with
  | zero => simp [firstSome]
  | succ n ih =>
    rw [firstSome_succ_apply, pow_succ', ← ih]
    simp

/-- One more run gives an answer at once, or gives none and leaves the answer to the other runs. -/
theorem first_some_eq (p : Plain (Option α)) (n : ℕ) (x : α) :
    law (firstSome p n) (some x) = (∑ j ∈ range n, law p none ^ j) * law p (some x) := by
  induction n with
  | zero => simp [firstSome]
  | succ n ih =>
    rw [firstSome_succ_apply, ih, sum_range_succ', pow_zero, add_mul, one_mul, ← mul_assoc, mul_sum]
    simp only [← pow_succ', law_pure, PMF.pure_apply, Option.some.injEq]
    congr 1
    rw [tsum_eq_single x fun b hb => by simp [Ne.symm hb]]
    simp

theorem pr_first_some (p : Plain (Option α)) (n : ℕ) (x : α) :
    pr (firstSome p n) (some x) = (∑ j ∈ range n, pr p none ^ j) * pr p (some x) := by
  rw [pr, first_some_eq, ENNReal.toReal_mul, ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_pow, pr]

theorem pr_first_none (p : Plain (Option α)) (n : ℕ) : pr (firstSome p n) none = pr p none ^ n := by
  rw [pr, first_none, ENNReal.toReal_pow, pr]

theorem pr_false (p : Plain Bool) : pr p false = 1 - pr p true := by
  have := pr_sum p
  rw [Fintype.sum_bool] at this
  linarith

theorem pr_isNone (p : Plain (Option Unit)) : pr (Option.isNone <$> p) true = pr p none := by
  rw [pr_map, Fintype.sum_option]
  simp

/-- One round of the draw, from a program that tells whether `n` runs all fail. -/
def roundOf (run : ℕ → Plain Bool) (L : ℕ) : Plain (Option Bool) := do
  if ← sample (unif Bool) then
    if ← run 1 then (fun b => if b then none else some false) <$> run L else pure (some true)
  else
    let i ← sample (unif (Fin (L + 1)))
    (fun b => if b then some (decide (i = 0)) else none) <$> run i

variable {run : ℕ → Plain Bool} {b : ℝ} {L : ℕ}

theorem round_true (h : ∀ n, pr (run n) true = b ^ n) :
    pr (roundOf run L) (some true) = (1 - b + 1 / (L + 1)) / 2 := by
  simp only [roundOf, pr_unif_bind, pr_bind (run 1), Fintype.sum_bool, pr_map, pr_pure, pr_false, h, if_true,
    Bool.false_eq_true, if_false, Fin.sum_univ_succ, Fintype.card_bool, Fintype.card_fin]
  simp [Fin.succ_ne_zero]
  ring

theorem round_none (h : ∀ n, pr (run n) true = b ^ n) :
    pr (roundOf run L) none = (b ^ (L + 1) + 1 - (∑ i ∈ range (L + 1), b ^ i) / (L + 1)) / 2 := by
  have hL : (L : ℝ) + 1 ≠ 0 := by positivity
  have e : ∑ i : Fin (L + 1), (1 - b ^ (i : ℕ)) / ((L : ℝ) + 1) = 1 - (∑ i ∈ range (L + 1), b ^ i) / (L + 1) := by
    rw [← sum_div, sum_sub_distrib, Fin.sum_univ_eq_sum_range (b ^ ·), sum_const, card_univ, Fintype.card_fin, sub_div]
    simp [hL]
  simp only [roundOf, pr_unif_bind, pr_bind (run 1), Fintype.sum_bool, pr_map, pr_pure, pr_false, h,
    Fintype.card_bool, Fintype.card_fin, if_true, Bool.false_eq_true, if_false, reduceCtorEq, add_zero, zero_add,
    mul_zero, Nat.cast_add, Nat.cast_one, e, Nat.cast_ofNat]
  ring

/-- The draw calls with a chance `c` for which `c` times the sum of `b^i` lies in `[1 - 2^-n, 1]`. -/
theorem draw_law (h : ∀ n, pr (run n) true = b ^ n) (n : ℕ) : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 / 2 ^ n ∧
    pr (firstSome (roundOf run L) n) (some true) * ∑ i ∈ range (L + 1), b ^ i = 1 - τ := by
  have b0 : 0 ≤ b := by simpa [h] using pr_nonneg (run 1) true
  have b1 : b ≤ 1 := by simpa [h] using pr_le_one (run 1) true
  have hL : (0 : ℝ) < L + 1 := by positivity
  have low : b ^ (L + 1) ≤ (∑ i ∈ range (L + 1), b ^ i) / (L + 1) := by
    rw [le_div_iff₀ hL]
    have := card_nsmul_le_sum (range (L + 1)) (b ^ ·) (b ^ (L + 1)) fun i hi =>
      pow_le_pow_of_le_one b0 b1 (mem_range.1 hi).le
    simpa [mul_comm] using this
  have half : pr (roundOf run L) none ≤ 1 / 2 := by rw [round_none h]; linarith
  refine ⟨pr (roundOf run L) none ^ n, pow_nonneg (pr_nonneg _ _) _, ?_, ?_⟩
  · rw [← one_div_pow]; exact pow_le_pow_left₀ (pr_nonneg _ _) half n
  · have key : pr (roundOf run L) (some true) * ∑ i ∈ range (L + 1), b ^ i = 1 - pr (roundOf run L) none := by
      rw [round_true h, round_none h]
      linear_combination (1 / 2 : ℝ) * mul_neg_geom_sum b (L + 1)
    rw [pr_first_some, mul_assoc, key, geom_sum_mul_neg]

/-! ## How the chances split -/

theorem prob_pure_bool (b : Bool) : prob (pure b) = if b then 1 else 0 := by
  rw [prob, law_pure, PMF.pure_apply]; cases b <;> simp

theorem Pr'_add {p p' p'' : Plain Bool} (h : prob p = prob p' + prob p'') : Pr' p = Pr' p' + Pr' p'' := by
  rw [Pr', Pr', Pr', h, ENNReal.toReal_add (prob_ne_top _) (prob_ne_top _)]

theorem Pr'_bind_add {d : Plain β} {f g k : β → Plain Bool} (h : ∀ b, prob (f b) = prob (g b) + prob (k b)) :
    Pr' (d >>= f) = Pr' (d >>= g) + Pr' (d >>= k) := Pr'_add <| by
  simp only [prob_bind, h, mul_add, ENNReal.tsum_add]

theorem prob_false : prob (pure false) = 0 := by rw [prob_pure_bool]; rfl
theorem Pr'_true (d : Plain β) : Pr' (d >>= fun _ => pure true) = 1 := by
  rw [Pr', prob_bind]
  simp only [prob_pure_bool, if_true, mul_one, PMF.tsum_coe, ENNReal.toReal_one]

/-- The chance that `d` gives a value with the property `q`. -/
def chanceOf (d : Plain β) (q : β → Prop) : ℝ := Pr' (d >>= fun b => pure (decide (q b)))

theorem pr_none {d : Plain β} {o : β → Option γ} {q : β → Prop} (h : ∀ b, o b = none ↔ q b) :
    pr (o <$> d) none = chanceOf d q := by
  rw [pr, chanceOf, Pr', prob_bind, prog_map_eq, law_bind_apply]
  refine congrArg _ (tsum_congr fun b => congrArg _ ?_)
  rw [prob_pure_bool, law_pure, PMF.pure_apply]
  by_cases c : q b
  · rw [if_pos ((h b).2 c).symm, decide_eq_true c]; rfl
  · rw [if_neg fun e => c ((h b).1 e.symm), decide_eq_false c]; rfl

theorem chanceOf_not (d : Plain β) (q : β → Prop) : chanceOf d (¬ q ·) = 1 - chanceOf d q := by
  rw [eq_sub_iff_add_eq, ← Pr'_true d, chanceOf, chanceOf]
  refine (Pr'_bind_add fun b => ?_).symm
  by_cases h : q b <;> simp [prob_pure_bool, h]

theorem Pr'_ite_true (d : Plain β) (q : β → Prop) (U : β → Plain Bool) :
    Pr' (d >>= fun b => if q b then pure true else U b) =
      chanceOf d q + Pr' (d >>= fun b => if q b then pure false else U b) := by
  refine Pr'_bind_add fun b => ?_
  by_cases h : q b <;> simp [prob_pure_bool, h]

theorem elim_le (p : Plain (Option α)) (G : α → Plain Bool) :
    Pr' (p >>= fun a => a.elim (pure false) G) ≤ 1 - pr p none := by
  have h := (law p).tsum_coe
  rw [tsum_option] at h
  have fin : ∑' x, law p (some x) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  rw [le_sub_iff_add_le', ← ENNReal.toReal_one, ← h, ENNReal.toReal_add (PMF.apply_ne_top _ _) fin, Pr',
    prob_bind, tsum_option, Option.elim_none, prob_false, mul_zero, zero_add]
  exact add_le_add le_rfl (ENNReal.toReal_mono fin
    (ENNReal.tsum_le_tsum fun x => mul_le_of_le_one_right' (prob_le_one _)))

theorem first_elim (p : Plain (Option α)) (n : ℕ) (F : Plain Bool) (G : α → Plain Bool) :
    Pr' (firstSome p n >>= fun a => a.elim F G) = pr p none ^ n * Pr' F +
      (∑ j ∈ range n, pr p none ^ j) * Pr' (p >>= fun a => a.elim (pure false) G) := by
  have fin : ∑ j ∈ range n, law p none ^ j ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)
  have e : prob (firstSome p n >>= fun a => a.elim F G) = law p none ^ n * prob F +
      (∑ j ∈ range n, law p none ^ j) * prob (p >>= fun a => a.elim (pure false) G) := by
    rw [prob_bind, prob_bind, tsum_option, tsum_option, first_none]
    simp only [first_some_eq, Option.elim_none, Option.elim_some, prob_false, mul_zero, zero_add, mul_assoc,
      ENNReal.tsum_mul_left]
  rw [Pr', e, ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.pow_ne_top (PMF.apply_ne_top _ _)) (prob_ne_top _))
    (ENNReal.mul_ne_top fin (prob_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_sum fun j _ => ENNReal.pow_ne_top (PMF.apply_ne_top _ _)]
  simp only [ENNReal.toReal_pow]
  rfl

theorem Pr'_choose (d : Plain (Option Bool)) (U V : Plain Bool) :
    Pr' (d >>= fun z => if z = some true then U else V) =
      pr d (some true) * Pr' U + (1 - pr d (some true)) * Pr' V := by
  have h := pr_sum d
  have e := pr_bind d (fun z => if z = some true then U else V) true
  simp only [Fintype.sum_option, Fintype.sum_bool, reduceCtorEq, if_false, if_true, Option.some.injEq,
    Bool.false_eq_true] at h e
  show pr _ true = _ * pr U true + _ * pr V true
  rw [e, ← h]
  ring

/-- With `S(x)` the sum of `x^i` for `i` below `n`, the value `p S(1 - p)/S(1 - a)` lies between `p` and `a`. -/
theorem between {p a : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1) (n : ℕ) {ρ : ℝ}
    (h : ρ * ∑ i ∈ range (n + 1), (1 - a) ^ i = ∑ i ∈ range (n + 1), (1 - p) ^ i) :
    (1 ≤ ρ ∧ ρ * p ≤ a) ∨ (ρ ≤ 1 ∧ a ≤ ρ * p) := by
  have pos : 0 < ∑ i ∈ range (n + 1), (1 - a) ^ i :=
    sum_pos' (fun i _ => pow_nonneg (by linarith) _) ⟨0, mem_range.2 n.succ_pos, by simp⟩
  have ea := mul_neg_geom_sum (1 - a) (n + 1)
  have ep := mul_neg_geom_sum (1 - p) (n + 1)
  rw [sub_sub_cancel] at ea ep
  rcases le_total p a with c | c
  · have h1 : ∑ i ∈ range (n + 1), (1 - a) ^ i ≤ ∑ i ∈ range (n + 1), (1 - p) ^ i :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (by linarith) i
    have h2 : (1 - a) ^ (n + 1) ≤ (1 - p) ^ (n + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    refine .inl ⟨le_of_mul_le_mul_right (by linarith) pos, le_of_mul_le_mul_right ?_ pos⟩
    rw [mul_right_comm, h, mul_comm _ p]
    linarith
  · have h1 : ∑ i ∈ range (n + 1), (1 - p) ^ i ≤ ∑ i ∈ range (n + 1), (1 - a) ^ i :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (by linarith) i
    have h2 : (1 - p) ^ (n + 1) ≤ (1 - a) ^ (n + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    refine .inr ⟨le_of_mul_le_mul_right (by linarith) pos, le_of_mul_le_mul_right ?_ pos⟩
    rw [mul_right_comm, h, mul_comm _ p]
    linarith

/-- The attempt gives `S + X`. The simulation calls with chance `c`, gets an answer with weight `S(1 - p)`, and else
gives `F`. -/
theorem parts_le {p a S X Y e c τ σ F : ℝ} {n : ℕ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a0 : 0 ≤ a) (a1 : a < 1) (S0 : 0 ≤ S)
    (hS : S ≤ p) (Y0 : 0 ≤ Y) (hY : a + Y ≤ 1) (h0 : X ≤ Y + e) (h1 : p + X ≤ a + Y + e) (τ0 : 0 ≤ τ) (σ0 : 0 ≤ σ)
    (hc : c * ∑ i ∈ range (n + 1), (1 - a) ^ i = 1 - τ) (F0 : 0 ≤ F) (hF : (1 - σ) * Y ≤ (1 - a) * F) :
    S + X ≤ c * ((1 - p) ^ (n + 1) * F + (∑ i ∈ range (n + 1), (1 - p) ^ i) * S) + (1 - c) * F + (e + (τ + σ)) := by
  have pos : 0 < ∑ i ∈ range (n + 1), (1 - a) ^ i :=
    sum_pos' (fun i _ => pow_nonneg (by linarith) _) ⟨0, mem_range.2 n.succ_pos, by simp⟩
  have ep := mul_neg_geom_sum (1 - p) (n + 1)
  have sp : 0 ≤ ∑ i ∈ range (n + 1), (1 - p) ^ i := sum_nonneg fun i _ => pow_nonneg (by linarith) _
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ * ∑ i ∈ range (n + 1), (1 - a) ^ i = ∑ i ∈ range (n + 1), (1 - p) ^ i :=
    ⟨_, div_mul_cancel₀ _ pos.ne'⟩
  obtain ⟨R, rfl⟩ : ∃ R, Y = (1 - a) * R := ⟨Y / (1 - a), (mul_div_cancel₀ _ (sub_pos.2 a1).ne').symm⟩
  have btw := between p0 p1 a0 a1.le n hρ
  have ρ0 : 0 ≤ ρ := le_of_mul_le_mul_right (by linarith) pos
  have k : c * ∑ i ∈ range (n + 1), (1 - p) ^ i = (1 - τ) * ρ := by rw [← hρ, ← hc]; ring
  have R0 : 0 ≤ R := le_of_mul_le_mul_left (by linarith) (sub_pos.2 a1)
  have R1 : R ≤ 1 := le_of_mul_le_mul_left (by linarith) (sub_pos.2 a1)
  have RF : (1 - σ) * R ≤ F := le_of_mul_le_mul_left (by linarith) (sub_pos.2 a1)
  have ρp : ρ * p ≤ 1 := by rcases btw with h | h <;> nlinarith [h.1, h.2]
  have core : S + X ≤ ρ * S + (1 - ρ * p) * R + e := by
    rcases btw with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h.1 S0, mul_le_mul_of_nonneg_right h.2 R0]
    · nlinarith [mul_le_mul_of_nonneg_left hS (sub_nonneg.2 h.1), mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 R1)]
  have e1 : c * ((1 - p) ^ (n + 1) * F + (∑ i ∈ range (n + 1), (1 - p) ^ i) * S) + (1 - c) * F =
      (1 - τ) * ρ * S + (1 - (1 - τ) * ρ * p) * F := by
    rw [← k]; linear_combination (c * F) * ep
  have ρS : ρ * S ≤ 1 := (mul_le_mul_of_nonneg_left hS ρ0).trans ρp
  have ρp0 : 0 ≤ ρ * p := mul_nonneg ρ0 p0
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_left ρS τ0, mul_nonneg (mul_nonneg τ0 ρp0) F0,
    mul_le_mul_of_nonneg_left RF (sub_nonneg.2 ρp), mul_nonneg σ0 (mul_nonneg ρp0 R0),
    mul_le_mul_of_nonneg_left R1 σ0]

end LowerBounds.Exact
