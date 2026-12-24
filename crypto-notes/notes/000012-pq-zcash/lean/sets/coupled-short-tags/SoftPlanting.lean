import Mathlib
/-! Soft planting: finite core. Laws are real weight functions on finite types. -/
open Finset
namespace SoftPlant
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- a probability weight -/
structure IsLaw (P : Ω → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ P y
  sum_one : ∑ y, P y = 1

/-- probability of keeping the fresh value y0 : min(1, P(y0)/u(y0)) -/
noncomputable def keep (u P : Ω → ℝ) (y0 : Ω) : ℝ := min 1 (P y0 / u y0)
/-- total mass of (P-u)+ -/
noncomputable def tv (u P : Ω → ℝ) : ℝ := ∑ y, max (P y - u y) 0
/-- The sampler, given the fresh value y0: probability of output (y, kept?).
kept: y = y0 w.p. keep; planted: draw y from (P-u)+ normalised. -/
noncomputable def K (u P : Ω → ℝ) (y0 y : Ω) (k : Bool) : ℝ :=
  if k then (if y = y0 then keep u P y0 else 0)
  else (1 - keep u P y0) * (max (P y - u y) 0 / tv u P)
/-- posterior keep probability min(1,u/P) -/
noncomputable def kap (u P : Ω → ℝ) (y : Ω) : ℝ := min 1 (u y / P y)

variable {u P : Ω → ℝ}

omit [Fintype Ω] [DecidableEq Ω] in
lemma u_mul_keep_pos {y : Ω} (hy : 0 < u y) : u y * keep u P y = min (P y) (u y) := by
  unfold keep
  rw [mul_min_of_nonneg _ _ hy.le, mul_one, mul_div_cancel₀ _ hy.ne', min_comm]

omit [Fintype Ω] [DecidableEq Ω] in
lemma u_mul_keep (hu : ∀ y, 0 ≤ u y) (hac : ∀ y, u y = 0 → P y = 0) (y : Ω) :
    u y * keep u P y = min (P y) (u y) := by
  rcases (hu y).eq_or_lt with h | h
  · rw [← h, hac y h.symm, zero_mul, min_self]
  · exact u_mul_keep_pos h

omit [Fintype Ω] [DecidableEq Ω] in
lemma P_mul_kap (hu : ∀ y, 0 ≤ u y) (hP : ∀ y, 0 ≤ P y) (y : Ω) :
    P y * kap u P y = min (P y) (u y) := by
  unfold kap
  rcases (hP y).eq_or_lt with h | h
  · rw [← h]; simp [hu y]
  · rw [mul_min_of_nonneg _ _ h.le, mul_one, mul_div_cancel₀ _ h.ne']

omit [DecidableEq Ω] in
lemma tv_eq (hP : IsLaw P) : tv u P = 1 - ∑ y, min (P y) (u y) := by
  unfold tv
  rw [← hP.sum_one, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases le_total (P y) (u y) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]

omit [DecidableEq Ω] in
lemma plant_mass (hU : IsLaw u) (hac : ∀ y, u y = 0 → P y = 0) (hP : IsLaw P) :
    ∑ y0, u y0 * (1 - keep u P y0) = tv u P := by
  rw [tv_eq hP]
  simp_rw [mul_sub, mul_one, u_mul_keep hU.nonneg hac, sum_sub_distrib, hU.sum_one]

omit [DecidableEq Ω] in
lemma pos_part_zero (h : tv u P = 0) (y : Ω) : max (P y - u y) 0 = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).1 h y (mem_univ y)

omit [DecidableEq Ω] in
lemma keep_one_of_tv_zero (hU : IsLaw u) (hac : ∀ y, u y = 0 → P y = 0) (hP : IsLaw P)
    (h : tv u P = 0) (y0 : Ω) (hy0 : 0 < u y0) : keep u P y0 = 1 := by
  have h1 := plant_mass hU hac hP
  rw [h] at h1
  have := (sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hU.nonneg y)
    (sub_nonneg.2 (min_le_left _ _ : keep u P y ≤ 1)))).1 h1 y0 (mem_univ _)
  rcases mul_eq_zero.1 this with h2 | h2
  · exact absurd h2 hy0.ne'
  · unfold keep; linarith

theorem K_nonneg (hu : ∀ y, 0 ≤ u y) (hP : IsLaw P) (y0 y : Ω) (k : Bool) : 0 ≤ K u P y0 y k := by
  have h0 : 0 ≤ keep u P y0 := le_min zero_le_one (div_nonneg (hP.nonneg _) (hu _))
  have h1 : keep u P y0 ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ tv u P := sum_nonneg fun _ _ => le_max_right _ _
  unfold K
  split_ifs
  · exact h0
  · exact le_rfl
  · exact mul_nonneg (by linarith) (div_nonneg (le_max_right _ _) h2)

/-- the sampler is a Markov kernel at every fresh value in the support of u (also when tv = 0) -/
theorem K_sum_one (hU : IsLaw u) (hac : ∀ y, u y = 0 → P y = 0) (hP : IsLaw P) (y0 : Ω)
    (hy0 : 0 < u y0) :
    ∑ yk : Ω × Bool, K u P y0 yk.1 yk.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, K, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib,
    sum_ite_eq', mem_univ, ← mul_sum, ← sum_div]
  by_cases h : tv u P = 0
  · rw [keep_one_of_tv_zero hU hac hP h y0 hy0]; simp
  · have : (∑ y, max (P y - u y) 0) / tv u P = 1 := div_self h
    rw [this]; ring

/-- joint law of (output, flag) under a fresh value y0 ~ u -/
theorem joint (hU : IsLaw u) (hac : ∀ y, u y = 0 → P y = 0) (hP : IsLaw P) (y : Ω) (k : Bool) :
    ∑ y0, u y0 * K u P y0 y k = P y * (if k then kap u P y else 1 - kap u P y) := by
  cases k
  · simp only [K, Bool.false_eq_true, ite_false]
    simp_rw [← mul_assoc]
    rw [← sum_mul, plant_mass hU hac hP, mul_sub, mul_one, P_mul_kap hU.nonneg hP.nonneg]
    have e : max (P y - u y) 0 = P y - min (P y) (u y) := by
      rcases le_total (P y) (u y) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left (by linarith)]
    by_cases h : tv u P = 0
    · rw [h, ← e, pos_part_zero h]; simp
    · rw [mul_div_cancel₀ _ h, e]
  · simp only [K, ite_true, mul_ite, mul_zero, sum_ite_eq, mem_univ]
    rw [u_mul_keep hU.nonneg hac, P_mul_kap hU.nonneg hP.nonneg]

/-- Marginal: the output is distributed as P -/
theorem marginal (hU : IsLaw u) (hac : ∀ y, u y = 0 → P y = 0) (hP : IsLaw P) (y : Ω) :
    ∑ y0, ∑ k, u y0 * K u P y0 y k = P y := by
  rw [sum_comm]; simp only [joint hU hac hP, Fintype.sum_bool]; simp; ring

/-- Keep probability: Pr[kept | y] = min(1,u/P) -/
theorem keep_given_output (hU : IsLaw u) (hac : ∀ y, u y = 0 → P y = 0) (hP : IsLaw P) (y : Ω)
    (hy : 0 < P y) : (∑ y0, u y0 * K u P y0 y true) / P y = min 1 (u y / P y) := by
  rw [joint hU hac hP]; simp only [ite_true]; rw [mul_div_cancel_left₀ _ hy.ne']; rfl

omit [Fintype Ω] [DecidableEq Ω] in
/-- min(1,u/P) = 2^(-iota+), iota = log2 (P/u) -/
theorem kap_eq_two_pow (hu : ∀ y, 0 ≤ u y) (hac : ∀ y, u y = 0 → P y = 0) (y : Ω)
    (hy : 0 < P y) : kap u P y = (2:ℝ) ^ (-(max (Real.logb 2 (P y / u y)) 0)) := by
  have huy : 0 < u y := lt_of_le_of_ne (hu y) fun h => hy.ne' (hac y h.symm)
  have hx : 0 < P y / u y := div_pos hy huy
  unfold kap
  rcases le_total (P y) (u y) with h | h
  · rw [min_eq_left ((one_le_div hy).2 h),
      max_eq_right (Real.logb_nonpos one_lt_two hx.le ((div_le_one huy).2 h))]
    simp
  · rw [min_eq_right ((div_le_one hy).2 h),
      max_eq_left (Real.logb_nonneg one_lt_two ((one_le_div huy).2 h)),
      Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx, inv_div]

/-- kept means the output equals the fresh value -/
theorem kept_eq (y0 y : Ω) (h : K u P y0 y true ≠ 0) : y = y0 := by
  by_contra hne; simp [K, hne] at h

/-- maximality: every coupling J of (u,P) has agreement mass at y at most min(P y,u y), which K attains -/
theorem maximal (J : Ω → Ω → ℝ) (hJ : ∀ a b, 0 ≤ J a b)
    (h1 : ∀ a, ∑ b, J a b = u a) (h2 : ∀ b, ∑ a, J a b = P b) (y : Ω) :
    J y y ≤ u y * K u P y y true := by
  have hJP : J y y ≤ P y := by
    rw [← h2]; exact single_le_sum (f := fun a => J a y) (fun a _ => hJ a y) (mem_univ y)
  have hJu : J y y ≤ u y := by
    rw [← h1]; exact single_le_sum (f := fun b => J y b) (fun b _ => hJ y b) (mem_univ y)
  simp only [K, ite_true]
  rcases (le_trans (hJ y y) hJu).eq_or_lt with h | h
  · rw [← h, zero_mul]; rw [← h] at hJu; exact hJu
  · rw [u_mul_keep_pos h]; exact le_min hJP hJu

/-! ### Sequential form -/

/-- the history before step i -/
def hist {α : Type*} {n : ℕ} (y : Fin n → α) (i : Fin n) : Fin i → α :=
  fun j => y ⟨j, j.2.trans i.2⟩

lemma adapted_sum {α : Type*} [Fintype α] : ∀ {n : ℕ} (F : (i : Fin n) → (Fin i → α) → α → ℝ)
    (_ : ∀ i h, ∑ a, F i h a = 1), ∑ y : Fin n → α, ∏ i, F i (hist y i) (y i) = 1
  | 0, F, _ => by simp
  | n+1, F, hF => by
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => α)).sum_comp, Fintype.sum_prod_type, sum_comm]
    have ih := adapted_sum (n := n) (fun i h a => F i.castSucc h a) (fun i h => hF _ _)
    rw [← ih]
    refine sum_congr rfl fun y _ => ?_
    have e1 : ∀ (a : α) (i : Fin n), hist (Fin.snoc y a : Fin (n+1) → α) i.castSucc = hist y i := by
      intro a i; funext j
      have : (⟨j, j.2.trans i.castSucc.2⟩ : Fin (n+1)) = Fin.castSucc ⟨j, j.2.trans i.2⟩ := rfl
      simp only [hist]; rw [this, Fin.snoc_castSucc]
    have e2 : ∀ (a : α), hist (Fin.snoc y a : Fin (n+1) → α) (Fin.last n) = y := by
      intro a; funext j
      have : (⟨j, j.2.trans (Fin.last n).2⟩ : Fin (n+1)) = Fin.castSucc ⟨j, j.2⟩ := rfl
      simp only [hist]; rw [this, Fin.snoc_castSucc]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have : ∀ a : α, (∏ i : Fin n, F i.castSucc (hist (fun i => (Fin.snoc y a : Fin (n+1) → α) i) i.castSucc) (y i)) *
        F (Fin.last n) (hist (fun i => (Fin.snoc y a : Fin (n+1) → α) i) (Fin.last n)) a
        = (∏ i : Fin n, F i.castSucc (hist y i) (y i)) * F (Fin.last n) y a := by
      intro a
      congr 1
      · exact prod_congr rfl fun i _ => congrArg (fun h => F i.castSucc h (y i)) (e1 a i)
      · exact congrArg (fun h => F (Fin.last n) h a) (e2 a)
    refine (sum_congr rfl fun a _ => this a).trans ?_
    rw [← mul_sum, hF, mul_one]

section Table
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

lemma table_sum (u : X → Ω → ℝ) (q : Fin n → X) (hq : Function.Injective q)
    (G : Fin n → Ω → ℝ) (H : X → Ω) :
    ∑ H0 : X → Ω, (if ∀ x, x ∉ univ.image q → H0 x = H x then
        (∏ x, u x (H0 x)) * ∏ i, G i (H0 (q i)) else 0)
      = (∏ x with x ∉ univ.image q, u x (H x)) * ∏ i, ∑ v, u (q i) v * G i v := by
  let g : X → Ω → ℝ := fun x v =>
    (if x ∉ univ.image q → v = H x then 1 else 0) * (u x v * ∏ i with q i = x, G i v)
  have h1 : ∀ H0 : X → Ω, (if ∀ x, x ∉ univ.image q → H0 x = H x then
        (∏ x, u x (H0 x)) * ∏ i, G i (H0 (q i)) else 0) = ∏ x, g x (H0 x) := by
    intro H0
    simp only [g]
    rw [prod_mul_distrib, prod_mul_distrib, prod_boole]
    have : ∏ x, ∏ i with q i = x, G i (H0 x) = ∏ i, G i (H0 (q i)) := by
      rw [← prod_fiberwise (s := univ) (g := q) (f := fun i => G i (H0 (q i)))]
      refine prod_congr rfl fun x _ => prod_congr rfl fun i hi => ?_
      rw [(mem_filter.1 hi).2]
    rw [this]; simp
  rw [sum_congr rfl fun H0 _ => h1 H0, ← Fintype.piFinset_univ, ← prod_univ_sum,
    ← prod_filter_not_mul_prod_filter univ (fun x => x ∈ univ.image q)]
  congr 1
  · refine prod_congr rfl fun x hx => ?_
    have hx' : x ∉ univ.image q := (mem_filter.1 hx).2
    have : (univ.filter fun i => q i = x) = ∅ := by
      rw [filter_eq_empty_iff]; intro i _ h; exact hx' (mem_image.2 ⟨i, mem_univ _, h⟩)
    simp only [g, this, hx']; simp
  · rw [filter_univ_mem, prod_image (fun a _ b _ h => hq h)]
    refine prod_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
    have : (univ.filter fun j => q j = q i) = {i} := by
      ext j; simp [hq.eq_iff]
    have h2 : q i ∈ univ.image q := mem_image_of_mem _ (mem_univ i)
    simp only [g, this, h2]; simp

variable (u : X → Ω → ℝ) (Ps : (i : Fin n) → (Fin i → Ω) → Ω → ℝ) (ad : (i : Fin n) → (Fin i → Ω) → X)

/-- address of step i along the answer path y (adapted: reads y_<i only) -/
def pt (y : Fin n → Ω) (i : Fin n) : X := ad i (hist y i)
/-- probability that the planter, reading table H0, produces answers y and flags k -/
noncomputable def run (H0 : X → Ω) (y : Fin n → Ω) (k : Fin n → Bool) : ℝ :=
  ∏ i, K (u (pt ad y i)) (Ps i (hist y i)) (H0 (pt ad y i)) (y i) (k i)
/-- H'': the table H0 overwritten by the answers y at their addresses -/
noncomputable def ovr (H0 : X → Ω) (y : Fin n → Ω) : X → Ω :=
  fun x => if h : ∃ i, pt ad y i = x then y h.choose else H0 x
/-- nominal law of (run, table): answers y_i ~ P_i, table consistent, u-product off the addresses of y -/
noncomputable def nominal (y : Fin n → Ω) (H : X → Ω) : ℝ :=
  if ∀ i, H (pt ad y i) = y i then
    (∏ i, Ps i (hist y i) (y i)) * ∏ x with x ∉ univ.image (pt ad y), u x (H x) else 0
/-- independent flags, kept w.p. min(1,u/P_i(y_i)) -/
noncomputable def flags (y : Fin n → Ω) (k : Fin n → Bool) : ℝ :=
  ∏ i, if k i then kap (u (pt ad y i)) (Ps i (hist y i)) (y i)
    else 1 - kap (u (pt ad y i)) (Ps i (hist y i)) (y i)

variable {u Ps ad}

omit [Fintype X] [DecidableEq X] in
/-- for every table H0 in the support of u (0 < u x (H0 x) at every x) the planter is a probability law on (answers, flags) -/
theorem run_sum_one (hU : ∀ x, IsLaw (u x)) (hac : ∀ i h v, u (ad i h) v = 0 → Ps i h v = 0)
    (hP : ∀ i h, IsLaw (Ps i h)) (H0 : X → Ω) (hH0 : ∀ x, 0 < u x (H0 x)) :
    ∑ z : Fin n → Ω × Bool, run u Ps ad H0 (fun i => (z i).1) (fun i => (z i).2) = 1 :=
  adapted_sum (α := Ω × Bool)
    (fun i h a => K (u (ad i (fun j => (h j).1))) (Ps i (fun j => (h j).1))
      (H0 (ad i (fun j => (h j).1))) a.1 a.2)
    (fun i _ => K_sum_one (hU _) (hac i _) (hP i _) _ (hH0 _))

omit [Fintype Ω] [DecidableEq Ω] [Fintype X] in
lemma over_eq_iff {y : Fin n → Ω} (hq : Function.Injective (pt ad y)) (H0 H : X → Ω) :
    ovr ad H0 y = H ↔
      (∀ i, H (pt ad y i) = y i) ∧ ∀ x, x ∉ univ.image (pt ad y) → H0 x = H x := by
  have hin : ∀ i, ovr ad H0 y (pt ad y i) = y i := by
    intro i
    have h : ∃ j, pt ad y j = pt ad y i := ⟨i, rfl⟩
    simp only [ovr, dif_pos h]; rw [hq h.choose_spec]
  have hout : ∀ x, x ∉ univ.image (pt ad y) → ovr ad H0 y x = H0 x := by
    intro x hx
    have h : ¬ ∃ j, pt ad y j = x := by simpa using hx
    simp only [ovr, dif_neg h]
  constructor
  · rintro rfl; exact ⟨hin, fun x hx => (hout x hx).symm⟩
  · rintro ⟨h1, h2⟩; funext x
    by_cases hx : x ∈ univ.image (pt ad y)
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hx; rw [hin, h1]
    · rw [hout x hx, h2 x hx]

/-- **Soft planting, sequential form.** H0 ~ ∏_x u x, P_i ≪ u at its address; along a path with distinct addresses the joint law of
(answers y, H'', flags k) is nominal(y,H) times independent flags. -/
theorem path_joint (hU : ∀ x, IsLaw (u x)) (hac : ∀ i h v, u (ad i h) v = 0 → Ps i h v = 0)
    (hP : ∀ i h, IsLaw (Ps i h))
    (y : Fin n → Ω) (hq : Function.Injective (pt ad y)) (H : X → Ω) (k : Fin n → Bool) :
    ∑ H0 : X → Ω, (if ovr ad H0 y = H then (∏ x, u x (H0 x)) * run u Ps ad H0 y k else 0)
      = nominal u Ps ad y H * flags u Ps ad y k := by
  simp only [over_eq_iff hq, nominal]
  by_cases h : ∀ i, H (pt ad y i) = y i
  · simp only [h, implies_true, true_and, ite_true, run]
    rw [table_sum u (pt ad y) hq
      (fun i v => K (u (pt ad y i)) (Ps i (hist y i)) v (y i) (k i)) H]
    have hj : ∀ i, ∑ v, u (pt ad y i) v * K (u (pt ad y i)) (Ps i (hist y i)) v (y i) (k i)
        = Ps i (hist y i) (y i) * (if k i then kap (u (pt ad y i)) (Ps i (hist y i)) (y i)
          else 1 - kap (u (pt ad y i)) (Ps i (hist y i)) (y i)) :=
      fun i => joint (hU _) (hac i (hist y i)) (hP _ _) (y i) (k i)
    simp only [hj, prod_mul_distrib, flags]; ring
  · simp [h]

omit [Fintype Ω] [DecidableEq Ω] in
/-- product form: all steps of R are unplanted with probability prod_{i in R} min(1,u/P_i);
R = ∅ says the flags are a law -/
theorem flags_all_kept (y : Fin n → Ω) (R : Finset (Fin n)) :
    ∑ k : Fin n → Bool, (if ∀ i ∈ R, k i = true then flags u Ps ad y k else 0)
      = ∏ i ∈ R, kap (u (pt ad y i)) (Ps i (hist y i)) (y i) := by
  have h1 : ∀ k : Fin n → Bool, (if ∀ i ∈ R, k i = true then flags u Ps ad y k else 0) =
      ∏ i, ((if i ∈ R → k i = true then 1 else 0) *
        if k i then kap (u (pt ad y i)) (Ps i (hist y i)) (y i)
        else 1 - kap (u (pt ad y i)) (Ps i (hist y i)) (y i)) := by
    intro k; rw [prod_mul_distrib, prod_boole]; simp [flags]
  rw [sum_congr rfl fun k _ => h1 k, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) (fun i (b : Bool) => (if i ∈ R → b = true then (1:ℝ) else 0) *
        if b then kap (u (pt ad y i)) (Ps i (hist y i)) (y i)
        else 1 - kap (u (pt ad y i)) (Ps i (hist y i)) (y i))]
  rw [← prod_ite_mem_eq R]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ R <;> simp [hi]

/-- (y,H'') has the nominal law; and with R depending on (y,H) only, the mass of
"R unplanted" is nominal times prod_{R} min(1,u/P_i). -/
theorem path_unplanted (hU : ∀ x, IsLaw (u x)) (hac : ∀ i h v, u (ad i h) v = 0 → Ps i h v = 0)
    (hP : ∀ i h, IsLaw (Ps i h))
    (y : Fin n → Ω) (hq : Function.Injective (pt ad y)) (H : X → Ω) (R : Finset (Fin n)) :
    ∑ k : Fin n → Bool, ∑ H0 : X → Ω,
      (if ovr ad H0 y = H ∧ ∀ i ∈ R, k i = true then (∏ x, u x (H0 x)) * run u Ps ad H0 y k else 0)
      = nominal u Ps ad y H * ∏ i ∈ R, kap (u (pt ad y i)) (Ps i (hist y i)) (y i) := by
  rw [← flags_all_kept (u := u) (Ps := Ps) (ad := ad) y R, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : ∀ i ∈ R, k i = true
  · rw [if_pos h, ← path_joint hU hac hP y hq H k]
    refine sum_congr rfl fun H0 _ => ?_
    simp only [and_iff_left h]
  · simp [h]

theorem path_marginal (hU : ∀ x, IsLaw (u x)) (hac : ∀ i h v, u (ad i h) v = 0 → Ps i h v = 0)
    (hP : ∀ i h, IsLaw (Ps i h))
    (y : Fin n → Ω) (hq : Function.Injective (pt ad y)) (H : X → Ω) :
    ∑ k : Fin n → Bool, ∑ H0 : X → Ω,
      (if ovr ad H0 y = H then (∏ x, u x (H0 x)) * run u Ps ad H0 y k else 0)
      = nominal u Ps ad y H := by
  simpa using path_unplanted hU hac hP y hq H ∅

omit [Fintype X] in
/-- H'' = H0 off planted points -/
theorem over_eq_off_planted (H0 : X → Ω) (y : Fin n → Ω) (k : Fin n → Bool)
    (h : run u Ps ad H0 y k ≠ 0) (x : X) (hx : ∀ i, pt ad y i = x → k i = true) :
    ovr ad H0 y x = H0 x := by
  unfold ovr
  split_ifs with he
  · have hs := he.choose_spec
    have := prod_ne_zero_iff.1 h he.choose (mem_univ _)
    rw [hx _ hs, hs] at this
    exact kept_eq _ _ this
  · rfl

/-- refresh step: if (y,H) is nominal and H0 = H refreshed at the addresses of y by fresh u-values r, then H0 ~ ∏_x u x
independently of y -/
theorem refresh_indep (y : Fin n → Ω) (hq : Function.Injective (pt ad y)) (H0 : X → Ω) :
    ∑ H : X → Ω, ∑ r : Fin n → Ω,
      (if (∀ i, H0 (pt ad y i) = r i) ∧ ∀ x, x ∉ univ.image (pt ad y) → H0 x = H x
        then nominal u Ps ad y H * ∏ i, u (pt ad y i) (r i) else 0)
      = (∏ i, Ps i (hist y i) (y i)) * ∏ x, u x (H0 x) := by
  have ho := (over_eq_iff hq H0 (ovr ad H0 y)).1 rfl
  rw [sum_eq_single (ovr ad H0 y) _ (by simp), sum_eq_single (fun i => H0 (pt ad y i)) _ (by simp)]
  · rw [if_pos ⟨fun _ => rfl, ho.2⟩, nominal, if_pos ho.1, mul_assoc]
    congr 1
    rw [← prod_filter_not_mul_prod_filter univ (fun x => x ∈ univ.image (pt ad y)) (fun x => u x (H0 x)),
      filter_univ_mem, prod_image (fun a _ b _ h => hq h)]
    congr 1
    exact prod_congr rfl fun x hx => by rw [ho.2 x (mem_filter.1 hx).2]
  · intro r _ hr
    exact if_neg fun h => hr (funext fun i => (h.1 i).symm)
  · intro H _ hH
    refine sum_eq_zero fun r _ => ?_
    split_ifs with h
    · rw [nominal, if_neg fun h1 => hH ((over_eq_iff hq H0 H).2 ⟨h1, h.2⟩).symm, zero_mul]
    · rfl

/-- **Glued form.** Real run y (kernels Ps, ad) with nominal table H, refreshed to H0; fake run y'
(kernels Ps', ad') planted on H0. The joint law of (y; y', H'', flags) is a product: (y',H'',flags) is
independent of y, (y',H'') is nominal, flags independent. The address sets of y and y' may meet. -/
theorem glued_indep (hU : ∀ x, IsLaw (u x)) (y : Fin n → Ω)
    (hq : Function.Injective (pt ad y)) {n' : ℕ}
    (Ps' : (i : Fin n') → (Fin i → Ω) → Ω → ℝ) (ad' : (i : Fin n') → (Fin i → Ω) → X)
    (hP' : ∀ i h, IsLaw (Ps' i h)) (hac' : ∀ i h v, u (ad' i h) v = 0 → Ps' i h v = 0)
    (y' : Fin n' → Ω) (hq' : Function.Injective (pt ad' y'))
    (H'' : X → Ω) (k : Fin n' → Bool) :
    ∑ H0 : X → Ω, ∑ H : X → Ω, ∑ r : Fin n → Ω,
      (if (∀ i, H0 (pt ad y i) = r i) ∧ ∀ x, x ∉ univ.image (pt ad y) → H0 x = H x
        then nominal u Ps ad y H * ∏ i, u (pt ad y i) (r i) else 0) *
      (if ovr ad' H0 y' = H'' then run u Ps' ad' H0 y' k else 0)
      = (∏ i, Ps i (hist y i) (y i)) * (nominal u Ps' ad' y' H'' * flags u Ps' ad' y' k) := by
  rw [← path_joint hU hac' hP' y' hq' H'' k, mul_sum]
  refine sum_congr rfl fun H0 _ => ?_
  simp only [← sum_mul]
  rw [refresh_indep y hq H0]
  split_ifs <;> ring
omit [Fintype X] [DecidableEq X] in
/-- a learned address, where u x is the point mass at y0 and Q ≪ u x, is kept with probability 1 -/
theorem learned_kept {Q : Ω → ℝ} (x : X) (y0 : Ω) (hv : ∀ y, u x y = if y = y0 then 1 else 0)
    (hQ : IsLaw Q) (hac : ∀ y, u x y = 0 → Q y = 0) : kap (u x) Q y0 = 1 := by
  have hQ0 : Q y0 = 1 := by
    have := hQ.sum_one
    rwa [sum_eq_single y0 (fun y _ hy => hac y (by rw [hv, if_neg hy])) (by simp)] at this
  unfold kap
  rw [hv, if_pos rfl, hQ0]
  norm_num
end Table
omit [DecidableEq Ω] in
/-- The uniform weights form a law. -/
theorem isLaw_uniform [Nonempty Ω] : IsLaw (fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) := by
  refine ⟨fun _ => inv_nonneg.2 (Nat.cast_nonneg _), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- A point mass is a law. -/
theorem isLaw_point (y0 : Ω) : IsLaw (fun y : Ω => if y = y0 then (1 : ℝ) else 0) := by
  refine ⟨fun y => ?_, ?_⟩
  · split_ifs <;> norm_num
  · simp

/-- A fair bit planted to a fixed value meets the hypotheses of `joint`, and is kept half the time. -/
theorem plant_instance :
    let u : Bool → ℝ := fun _ => (Fintype.card Bool : ℝ)⁻¹
    let P : Bool → ℝ := fun y => if y = true then 1 else 0
    IsLaw u ∧ IsLaw P ∧ (∀ y, u y = 0 → P y = 0) ∧ tv u P = 1 / 2 ∧ kap u P true = 1 / 2 := by
  intro u P
  refine ⟨isLaw_uniform, isLaw_point true, ?_, ?_, ?_⟩
  · intro y h
    simp [u] at h
  · unfold tv
    rw [Fintype.sum_bool]
    show max ((if true = true then (1:ℝ) else 0) - (Fintype.card Bool : ℝ)⁻¹) 0 + max ((if false = true then (1:ℝ) else 0) - (Fintype.card Bool : ℝ)⁻¹) 0 = 1/2
    rw [max_eq_left, max_eq_right]
    all_goals norm_num
  · unfold kap
    show min 1 ((Fintype.card Bool : ℝ)⁻¹ / (if true = true then (1:ℝ) else 0)) = 1/2
    rw [min_eq_right] <;> norm_num

end SoftPlant
#print axioms SoftPlant.K_nonneg
#print axioms SoftPlant.K_sum_one
#print axioms SoftPlant.joint
#print axioms SoftPlant.marginal
#print axioms SoftPlant.keep_given_output
#print axioms SoftPlant.kap_eq_two_pow
#print axioms SoftPlant.kept_eq
#print axioms SoftPlant.maximal
#print axioms SoftPlant.run_sum_one
#print axioms SoftPlant.path_joint
#print axioms SoftPlant.flags_all_kept
#print axioms SoftPlant.path_unplanted
#print axioms SoftPlant.path_marginal
#print axioms SoftPlant.over_eq_off_planted
#print axioms SoftPlant.refresh_indep
#print axioms SoftPlant.glued_indep
#print axioms SoftPlant.learned_kept
#print axioms SoftPlant.plant_instance
