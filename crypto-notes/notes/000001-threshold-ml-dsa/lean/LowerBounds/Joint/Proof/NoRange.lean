import LowerBounds.Joint.Proof.NoRangeBox
import LowerBounds.Joint.Proof.Helpers
import LowerBounds.Joint.Proof.Transfer

/-! # Heavy and light runs

On each cell, remove balls that hold much of the mass of the second share. Runs in these balls are caught by the first side,
and the others pass seldom, since far translates of the box overlap little. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var

section Abstract
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Few balls, outside which no ball holds much. -/
theorem exists_centres (b : G → ℝ) (b0 : ∀ y, 0 ≤ b y) (D : Finset G) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ S : Finset G, (S.card : ℝ) ≤ 1 / ε ∧ ∀ y, ∑ y' ∈ univ.filter (fun y' => (∀ c ∈ S, y' - c ∉ D) ∧ y' - y ∈ D), b y' ≤
      ε * ∑ y, b y := by
  rcases (sum_nonneg fun y (_ : y ∈ univ) => b0 y).eq_or_lt with z | z
  · refine ⟨∅, by simp; positivity, fun y => ?_⟩
    rw [← z, mul_zero]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => b0 _).trans z.ge
  let m : Finset G → ℝ := fun S => ∑ y ∈ univ.filter (fun y => ∃ c ∈ S, y - c ∈ D), b y
  obtain ⟨S, hS, mx⟩ := exists_max_image (univ.filter fun S : Finset G => S.card * (ε * ∑ y, b y) ≤ m S) card
    ⟨∅, by simp [m]⟩
  have hS := (mem_filter.1 hS).2
  refine ⟨S, ?_, fun y => le_of_not_gt fun c => ?_⟩
  · have : m S ≤ ∑ y, b y := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => b0 _
    rw [le_div_iff₀ ε0]
    exact le_of_mul_le_mul_right (by nlinarith) z
  · have hy : y ∉ S := fun h => by
      rw [filter_false_of_mem fun y' _ hy' => hy'.1 y h hy'.2, sum_empty] at c
      nlinarith
    have e : m (insert y S) = m S + ∑ y' ∈ univ.filter (fun y' => (∀ c ∈ S, y' - c ∉ D) ∧ y' - y ∈ D), b y' := by
      simp only [m, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      by_cases a : ∃ c ∈ S, u - c ∈ D
      · rw [if_pos a, if_pos (by obtain ⟨c, h1, h2⟩ := a; exact ⟨c, mem_insert_of_mem h1, h2⟩),
          if_neg (by obtain ⟨c, h1, h2⟩ := a; exact fun x => x.1 c h1 h2), add_zero]
      · rw [if_neg a, zero_add]
        exact if_congr (by push_neg at a; simpa using ⟨fun h => ⟨a, h.elim id fun ⟨c, h1, h2⟩ => absurd h2 (a c h1)⟩,
          fun h => .inl h.2⟩) rfl rfl
    have := mx (insert y S) (mem_filter.2 ⟨mem_univ _, by rw [e, card_insert_of_notMem hy]; push_cast; linarith⟩)
    rw [card_insert_of_notMem hy] at this; omega

/-- Light runs on one cell. -/
theorem light_le (N : G → G → ℝ) (a b : G → ℝ) {P k V ε δ : ℝ} (L B D : Finset G) (v : G) (a0 : ∀ x, 0 ≤ a x)
    (b0 : ∀ y, 0 ≤ b y) (ha : ∑ x, a x = P) (hb : ∑ y, b y = P) (k0 : 0 ≤ k) (V0 : 0 ≤ V) (ε0 : 0 ≤ ε) (δ0 : 0 ≤ δ)
    (N0 : ∀ x y, 0 ≤ N x y) (h1 : ∀ x y, N x y ≤ k * b y) (h2 : ∀ x y, N x y * P ≤ a x * b y)
    (h3 : ∀ x y, N x y ≠ 0 → x + y + v ∈ B) (hL : ∀ y, ∑ y' ∈ L.filter (fun y' => y' - y ∈ D), b y' ≤ ε * P)
    (hB : (B.card : ℝ) ≤ V) (hD : ∀ d ∉ D, ((B.filter fun u => u + d ∈ B).card : ℝ) ≤ δ * V) :
    ∑ x, ∑ y ∈ L, N x y ≤ P * √(k * V * (ε + δ)) := by
  have P0 : 0 ≤ P := ha ▸ sum_nonneg fun x _ => a0 x
  rcases P0.eq_or_lt with z | z
  · have : ∀ y, b y = 0 := fun y => (sum_eq_zero_iff_of_nonneg fun y _ => b0 y).1 (hb.trans z.symm) y (mem_univ y)
    rw [← z, zero_mul]
    exact sum_nonpos fun x _ => sum_nonpos fun y _ => by simpa [this] using h1 x y
  let φ : G → ℝ := fun x => ∑ y ∈ L, if x + y + v ∈ B then b y else 0
  have pt : ∀ x, ∑ y ∈ L, N x y ≤ √(a x * k / P) * φ x := fun x => by
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    split_ifs with c
    · rw [← Real.sqrt_sq (b0 y), ← Real.sqrt_mul (by have := a0 x; positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ z]
      nlinarith [mul_le_mul (h1 x y) (h2 x y) (mul_nonneg (N0 x y) P0) (mul_nonneg k0 (b0 y))]
    · rw [mul_zero]; exact le_of_eq (by by_contra e; exact c (h3 x y e))
  have ov : ∀ y y', ∑ x, (if x + y + v ∈ B then b y else 0) * (if x + y' + v ∈ B then b y' else 0) ≤
      b y * (V * (if y' - y ∈ D then b y' else 0) + δ * V * b y') := fun y y' => by
    have e : ∑ x, (if x + y + v ∈ B then b y else 0) * (if x + y' + v ∈ B then b y' else 0) =
        (B.filter fun u => u + (y' - y) ∈ B).card * (b y * b y') := by
      rw [← Equiv.sum_comp (Equiv.subRight (y + v)), ← nsmul_eq_mul, ← sum_const, sum_filter,
        ← Fintype.sum_ite_mem B]
      refine sum_congr rfl fun u _ => ?_
      simp only [Equiv.subRight_apply, show u - (y + v) + y + v = u by abel,
        show u - (y + v) + y' + v = u + (y' - y) by abel]
      split_ifs <;> simp
    have bb := mul_nonneg (b0 y) (b0 y')
    rw [e]
    split_ifs with c
    · have : ((B.filter fun u => u + (y' - y) ∈ B).card : ℝ) ≤ V := (Nat.cast_le.2 (card_filter_le _ _)).trans hB
      nlinarith [mul_nonneg (mul_nonneg δ0 V0) bb]
    · nlinarith [hD _ c]
  have sub : ∑ y ∈ L, b y ≤ P := (sum_le_sum_of_subset_of_nonneg (subset_univ L) fun _ _ _ => b0 _).trans hb.le
  have sq : ∑ x, φ x ^ 2 ≤ P * (V * (ε * P) + δ * V * P) := by
    simp only [φ, sq, sum_mul_sum]
    rw [sum_comm]
    refine (sum_le_sum (g := fun y => b y * (V * (ε * P) + δ * V * P)) fun y _ => ?_).trans ?_
    · rw [sum_comm]
      refine (sum_le_sum fun y' _ => ov y y').trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hL y) V0)
        (mul_le_mul_of_nonneg_left sub (mul_nonneg δ0 V0))) (b0 y)
    · rw [← sum_mul]; exact mul_le_mul_of_nonneg_right sub (by positivity)
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => √(a x * k / P)) φ
  rw [sum_congr rfl fun x _ => Real.sq_sqrt (show 0 ≤ a x * k / P by have := a0 x; positivity), ← sum_div, ← sum_mul, ha,
    mul_div_cancel_left₀ _ z.ne'] at cs
  refine (sum_le_sum fun x _ => pt x).trans ?_
  refine (abs_le_of_sq_le_sq' (cs.trans ((mul_le_mul_of_nonneg_left sq k0).trans (le_of_eq ?_))) (by positivity)).2
  rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

variable {Ω T₁ T₂ Tg : Type} [Fintype Ω] {w : Ω → ℝ} {tag : Ω → Tg}

theorem pr_nonneg (hw : ∀ ω, 0 ≤ w ω) (E : Ω → Prop) : 0 ≤ pr w E :=
  sum_nonneg fun ω _ => by split_ifs; exacts [hw ω, le_rfl]

theorem pr_mono (hw : ∀ ω, 0 ≤ w ω) {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : pr w E ≤ pr w E' :=
  sum_le_sum fun ω _ => by have := hw ω; have := h ω; split_ifs <;> first | linarith | tauto

theorem pr_split {β : Type*} (S : Finset β) (f : Ω → β) (E : Ω → Prop) :
    ∑ x ∈ S, pr w (fun ω => E ω ∧ f ω = x) = pr w fun ω => E ω ∧ f ω ∈ S := by
  classical
  unfold pr
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases e : E ω <;> simp [e]

/-- On a cell, an event of the first side and an event of the second are independent. -/
theorem pr_indep (mx : Ω → Ω → Ω) (inv : ∀ ω ω', mx (mx ω ω') (mx ω' ω) = ω)
    (wt : ∀ ω ω', tag ω = tag ω' → w (mx ω ω') * w (mx ω' ω) = w ω * w ω') {E₁ E₂ : Ω → Prop}
    (h : ∀ ω ω', tag ω = tag ω' → tag (mx ω ω') = tag ω ∧ (E₁ (mx ω ω') ↔ E₁ ω) ∧ (E₂ (mx ω ω') ↔ E₂ ω')) (t : Tg) :
    pr w (fun ω => (tag ω = t ∧ E₂ ω) ∧ E₁ ω) * pr w (fun ω => tag ω = t) =
      pr w (fun ω => tag ω = t ∧ E₁ ω) * pr w fun ω => tag ω = t ∧ E₂ ω := by
  classical
  have i : Involutive fun p : Ω × Ω => (mx p.1 p.2, mx p.2 p.1) := fun p => Prod.ext (inv ..) (inv ..)
  unfold pr
  rw [sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp i.toPerm]
  refine sum_congr rfl fun p _ => ?_
  simp only [Involutive.coe_toPerm]
  by_cases c : tag p.1 = t ∧ tag p.2 = t
  · have e := c.1.trans c.2.symm
    have u := h _ _ e; have u' := h _ _ e.symm
    have := wt _ _ e
    simp only [u.1, u'.1, u.2.1, u.2.2, c.1, c.2, true_and, if_true]
    by_cases a1 : E₁ p.1 <;> by_cases a2 : E₂ p.2 <;> simp [a1, a2, this]
  · have c' : ¬ (tag (mx p.1 p.2) = t ∧ tag (mx p.2 p.1) = t) := fun d => c (by
      have e := d.1.trans d.2.symm
      have u := (h _ _ e).1; have u' := (h _ _ e.symm).1
      rw [inv] at u u'
      exact ⟨u.trans d.1, u'.trans d.2⟩)
    rcases not_and_or.1 c with x | x <;> rcases not_and_or.1 c' with x' | x' <;> simp [x, x']

theorem heavy_light (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) {g₁ : Ω → T₁} {g₂ : Ω → T₂} (y₁ : T₁ → G) (y₂ : T₂ → G)
    (v : Tg → G) (mx : Ω → Ω → Ω) (inv : ∀ ω ω', mx (mx ω ω') (mx ω' ω) = ω)
    (wt : ∀ ω ω', tag ω = tag ω' → w (mx ω ω') * w (mx ω' ω) = w ω * w ω')
    (hmx : ∀ ω ω', tag ω = tag ω' → tag (mx ω ω') = tag ω ∧ y₁ (g₁ (mx ω ω')) = y₁ (g₁ ω) ∧ y₂ (g₂ (mx ω ω')) = y₂ (g₂ ω'))
    {N : ℕ} (hN : ∀ t, ∃ S : Finset Tg, (∀ ω, g₁ ω = t → tag ω ∈ S) ∧ S.card ≤ N)
    (h₂ : ∀ ω ω', g₂ ω = g₂ ω' → tag ω = tag ω') {pass : Ω → Prop} {z : Ω → G}
    (hz : ∀ ω, z ω = y₁ (g₁ ω) + y₂ (g₂ ω) + v (tag ω)) (B D : Finset G) (hp : ∀ ω, pass ω → z ω ∈ B) {C V ε δ : ℝ}
    (C0 : 0 ≤ C) (V0 : 0 < V) (ε0 : 0 < ε) (δ0 : 0 ≤ δ) (d₁ : DominatedIn w g₁ pass z C V)
    (d₂ : DominatedIn w g₂ pass z C V) (hB : (B.card : ℝ) ≤ V)
    (hD : ∀ d ∉ D, ((B.filter fun u => u + d ∈ B).card : ℝ) ≤ δ * V) :
    pr w pass ≤ C * (N * (1 / ε * D.card)) / V + √(C * (ε + δ)) := by
  classical
  let b : Tg → G → ℝ := fun t y => pr w fun ω => tag ω = t ∧ y₂ (g₂ ω) = y
  have tot : ∀ (t) (f : Ω → G), ∑ y, pr w (fun ω => tag ω = t ∧ f ω = y) = pr w fun ω => tag ω = t := fun t f => by
    rw [pr_split]; simp
  choose S S1 S2 using fun t => exists_centres (b t) (fun _ => pr_nonneg hw _) D ε0
  choose F F1 F2 using hN
  let L : Tg → Finset G := fun t => univ.filter fun y => ∀ c ∈ S t, y - c ∉ D
  let E₁ : T₁ → Finset G := fun x => (F x).biUnion fun t => (S t).biUnion fun c => D.image fun d => y₁ x + (c + d) + v t
  refine (pr_union_le (E₁ := fun ω => pass ω ∧ z ω ∈ E₁ (g₁ ω)) (E₂ := fun ω => pass ω ∧ y₂ (g₂ ω) ∈ L (tag ω)) hw
    fun ω h => ?_).trans (add_le_add ((d₁ E₁).trans ?_) ?_)
  · by_cases c : y₂ (g₂ ω) ∈ L (tag ω)
    · exact .inr ⟨h, c⟩
    · simp only [L, mem_filter, mem_univ, true_and, not_forall, not_not] at c
      obtain ⟨c, h1, h2⟩ := c
      exact .inl ⟨h, mem_biUnion.2 ⟨_, F1 _ ω rfl, mem_biUnion.2 ⟨c, h1, mem_image.2 ⟨_, h2, by rw [hz]; abel⟩⟩⟩⟩
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (?_ : ((E₁ (g₁ ω)).card : ℝ) ≤ N * (1 / ε * D.card)) (hw ω)).trans (by rw [← sum_mul, h1, one_mul])) C0) V0.le
    refine (Nat.cast_le.2 card_biUnion_le).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_card_nsmul _ _ (1 / ε * D.card) fun t _ => ?_).trans ?_
    · refine (Nat.cast_le.2 (card_biUnion_le.trans (sum_le_card_nsmul _ _ D.card fun _ _ => card_image_le))).trans ?_
      rw [smul_eq_mul, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (S1 t) (Nat.cast_nonneg _)
    · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (F2 _)) (by positivity)
  have cells : ∀ E : Ω → Prop, pr w E = ∑ t ∈ univ.image tag, pr w fun ω => E ω ∧ tag ω = t := fun E => by
    rw [pr_split]; simp
  have one : ∑ t ∈ univ.image tag, pr w (fun ω => tag ω = t) = 1 := by
    have := cells fun _ => True
    simp only [true_and] at this
    rw [← this]; simpa [pr] using h1
  rw [cells, ← one_mul (√_), ← one, sum_mul]
  refine sum_le_sum fun t _ => ?_
  have := light_le (fun x y => pr w fun ω => ((pass ω ∧ tag ω = t) ∧ y₁ (g₁ ω) = x) ∧ y₂ (g₂ ω) = y)
    (fun x => pr w fun ω => tag ω = t ∧ y₁ (g₁ ω) = x) (b t) (L t) B D (v t) (fun _ => pr_nonneg hw _)
    (fun _ => pr_nonneg hw _) (tot t _) (tot t _) (div_nonneg C0 V0.le) V0.le ε0.le δ0 (fun _ _ => pr_nonneg hw _)
    (fun x y => ?_) (fun x y => ?_) (fun x y c => ?_) (fun y => ?_) hB hD
  · rw [div_mul_cancel₀ _ V0.ne', sum_comm] at this
    refine le_trans (le_of_eq ?_) this
    rw [sum_comm, sum_congr rfl fun x _ => pr_split (L t) _ _]
    rw [sum_congr rfl fun x _ => pr_congr w
      (E := fun ω => ((pass ω ∧ tag ω = t) ∧ y₁ (g₁ ω) = x) ∧ y₂ (g₂ ω) ∈ L t)
      (E' := fun ω => ((pass ω ∧ y₂ (g₂ ω) ∈ L (tag ω)) ∧ tag ω = t) ∧ y₁ (g₁ ω) = x)
      fun ω => ⟨fun h => ⟨⟨⟨h.1.1.1, h.1.1.2 ▸ h.2⟩, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, h.1.2 ▸ h.1.1.2⟩⟩,
      pr_split]
    simp
  · have ev : ∀ ω, (∃ ω', g₂ ω' = g₂ ω ∧ tag ω' = t ∧ y₂ (g₂ ω) = y) ↔ tag ω = t ∧ y₂ (g₂ ω) = y := fun ω =>
      ⟨fun ⟨ω', e1, e2, e3⟩ => ⟨(h₂ _ _ e1).symm.trans e2, e3⟩, fun h => ⟨ω, rfl, h⟩⟩
    have := d₂ fun u => if ∃ ω', g₂ ω' = u ∧ tag ω' = t ∧ y₂ u = y then {x + y + v t} else ∅
    simp only [ev] at this
    refine (pr_mono hw fun ω h => ?_).trans (this.trans (le_of_eq ?_))
    · exact ⟨h.1.1.1, by rw [if_pos ⟨h.1.1.2, h.2⟩, hz, h.1.2, h.2, h.1.1.2]; exact mem_singleton_self _⟩
    · rw [mul_div_right_comm]
      exact congrArg _ (sum_congr rfl fun ω _ => by split_ifs <;> simp)
  · rw [← pr_indep mx inv wt (E₁ := fun ω => y₁ (g₁ ω) = x) (E₂ := fun ω => y₂ (g₂ ω) = y)
      (fun ω ω' e => ⟨(hmx _ _ e).1, by rw [(hmx _ _ e).2.1], by rw [(hmx _ _ e).2.2]⟩) t]
    exact mul_le_mul_of_nonneg_right (pr_mono hw fun ω h => ⟨⟨h.1.1.2, h.2⟩, h.1.2⟩) (pr_nonneg hw _)
  · by_contra n
    refine c (sum_eq_zero fun ω _ => if_neg fun h => n ?_)
    have := hp ω h.1.1.1
    rwa [hz, h.1.2, h.2, h.1.1.2] at this
  · have := S2 t y
    rw [tot] at this
    simpa only [L, filter_filter] using this
end Abstract

theorem noRangeBound_of {P C : ℝ} {N n s q : ℕ} [NeZero q] (hn : 0 < n) (s0 : 0 < s) (C0 : 0 ≤ C)
    (h : ∀ ε R : ℝ, 0 < ε → 0 < R → P ≤ C * (N * (1 / ε * (ball q n R).card)) / s ^ n + √(C * (ε + Real.exp (-R / s)))) :
    NoRangeBound P C N n s := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have sp : (0 : ℝ) < s := by exact_mod_cast s0
  have first : ∀ ε R : ℝ, 0 < ε → 0 < R →
      P ≤ C * N * (2 * Real.exp 1 * (R + n) / (n * s)) ^ n / ε + √(C * (ε + Real.exp (-R / s))) := fun ε R ε0 R0 => by
    refine (h ε R ε0 R0).trans (add_le_add ?_ le_rfl)
    rw [← div_div (2 * Real.exp 1 * (R + n)), div_pow _ (s : ℝ)]
    calc _ ≤ C * (N * (1 / ε * (2 * Real.exp 1 * (R + n) / n) ^ n)) / s ^ n := by
          gcongr; exact card_ball hn R0
      _ = _ := by ring
  refine ⟨first, fun p p0 hp hC => ?_⟩
  have Cp : 0 < C := by nlinarith
  have x0 : 0 < Real.log (8 * C / p ^ 2) := Real.log_pos ((one_lt_div (by positivity)).2 hC)
  have := first (p ^ 2 / (8 * C)) (Real.log (8 * C / p ^ 2) * s) (by positivity) (by positivity)
  rw [neg_div, mul_div_cancel_right₀ _ sp.ne', Real.exp_neg, Real.exp_log (by positivity), inv_div,
    show C * (p ^ 2 / (8 * C) + p ^ 2 / (8 * C)) = (p / 2) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity),
    show 2 * Real.exp 1 * (Real.log (8 * C / p ^ 2) * s + n) / (n * s) =
      2 * Real.exp 1 * (Real.log (8 * C / p ^ 2) + n / s) / n by field_simp, mul_assoc C] at this
  generalize (N : ℝ) * _ = Z at this ⊢
  rw [div_le_iff₀ (by positivity)]
  have e : C * Z / (p ^ 2 / (8 * C)) * (2 * p ^ 2) = Z * (16 * C ^ 2) := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right (show p / 2 ≤ C * Z / (p ^ 2 / (8 * C)) by linarith) (show 0 ≤ 2 * p ^ 2 by positivity)]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K] {M A B : Type}

theorem wt_piecewise (π : Protocol ι X K M A B) (S : Finset ι) (z z' : K × ∀ i, X i) (e : z.1 = z'.1) :
    π.wt (z.1, S.piecewise z'.2 z.2) * π.wt (z'.1, S.piecewise z.2 z'.2) = π.wt z * π.wt z' := by
  simp only [Protocol.wt, e, Inputs.wt]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (π.key _) (∏ i, _), ← prod_mul_distrib, ← prod_mul_distrib]
  exact congrArg _ (prod_congr rfl fun i _ => by by_cases c : i ∈ S <;> simp [Finset.piecewise, c, mul_comm])

omit [Fintype ι] [∀ i, Fintype (X i)] [Fintype K] in
theorem piecewise_back (S : Finset ι) (z z' : K × ∀ i, X i) :
    (z.1, S.piecewise (S.piecewise z.2 z'.2) (S.piecewise z'.2 z.2)) = z :=
  Prod.ext rfl (funext fun i => by by_cases c : i ∈ S <;> simp [Finset.piecewise, c])
end

theorem claimNoRangeHelpers : ClaimNoRangeHelpers := by
  intro ι _ _ X _ K _ M A B _ π S₁ S₂ n N q s _ y₁ y₂ shift lo pass C hn s0 hs hp hN C0 z hz d₁ d₂
  refine noRangeBound_of (q := q) hn s0 C0 fun ε R ε0 _ => heavy_light (tag := π.cutTag S₁ S₂)
    (Protocol.wt_nonneg (π := π)) Protocol.wt_sum y₁ y₂ (fun t => shift t.2.1)
    (fun z z' => (z.1, (S₂ \ S₁).piecewise z'.2 z.2)) (piecewise_back _)
    (fun z z' e => wt_piecewise π _ z z' (congrArg (·.2.1) e))
    (fun z z' e => ⟨(Protocol.helper_mix hp z z' e).1, congrArg _ (Protocol.helper_mix hp z z' e).2.1,
      congrArg _ (Protocol.helper_mix hp z z' e).2.2⟩) (fun t => ?_) Protocol.helper_known (fun _ => rfl) (boxSet lo s) _
    (fun ω h => mem_boxSet.2 (hz ω h)) C0 (by positivity) ε0 (Real.exp_pos _).le d₁ d₂ (card_boxSet hs lo)
    fun d hd => overlap_le s0 hs lo hd
  by_cases e : ∃ z₀, π.view S₁ z₀ = t
  · obtain ⟨z₀, rfl⟩ := e
    obtain ⟨S, h1, h2⟩ := Protocol.helper_advice (π := π) (S₁ := S₁) (S₂ := S₂) z₀
    exact ⟨S, h1, h2.trans (hN _)⟩
  · exact ⟨∅, fun z c => absurd ⟨z, c⟩ e, by simp⟩

theorem claimNoRangeCalls : ClaimNoRangeCalls := by
  intro ι _ _ X _ K _ M A B _ _ _ π LA LB n N q s _ y shift lo pass i j χ C hn s0 hs hij hL h0 hN C0 z hz di dj
  refine noRangeBound_of (q := q) hn s0 C0 fun ε R ε0 _ => heavy_light (tag := fun z => (z.1, π.tag {i, j} χ z))
    (g₁ := π.others j) (g₂ := π.others i) (Protocol.wt_nonneg (π := π)) Protocol.wt_sum
    (fun t => ∑ l : {l // l ≠ j}, y l (t.2 l)) (fun t => y j (t.2 ⟨j, hij.symm⟩)) (fun t => shift t.1)
    (fun z z' => (z.1, ({j} : Finset ι).piecewise z'.2 z.2)) (piecewise_back _)
    (fun z z' e => wt_piecewise π _ z z' (congrArg (·.1) e)) (fun ⟨κ, ω⟩ ⟨κ', ω'⟩ e => ?_) (pair_few hL hN)
    (pair_known hL h0) (fun ω => ?_) (boxSet lo s) _ (fun ω h => mem_boxSet.2 (hz ω h)) C0 (by positivity) ε0
    (Real.exp_pos _).le dj di (card_boxSet hs lo) fun d hd => overlap_le s0 hs lo hd
  · obtain ⟨rfl, e⟩ := Prod.mk.inj e
    have m := Protocol.mem_cell (π := π) (U := {i, j}) (χ := χ) (κ := κ) (ω := ω).2 rfl
    have m' := Protocol.mem_cell (π := π) (U := {i, j}) (χ := χ) (κ := κ) (ω := ω').2 e.symm
    have mν := Protocol.rect_cell κ _ ω m ω' m' j
    simp only [piecewise_singleton]
    exact ⟨Prod.ext rfl (Protocol.mem_cell.1 mν),
      sum_congr rfl fun l _ => congrArg (y l) (Protocol.see_cell mν m (update_of_ne l.2 _ _)),
      congrArg (y j) (Protocol.see_cell mν m' (update_self ..))⟩
  · simp only [z]
    rw [← add_sum_erase _ _ (mem_univ j), add_comm (y j _), sum_subtype (p := (· ≠ j)) (univ.erase j) (by simp)]
    rfl

end LowerBounds.Joint
