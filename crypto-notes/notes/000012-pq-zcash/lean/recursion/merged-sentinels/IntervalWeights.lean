import Mathlib
/-! Interval weights; mass rule, rounding of light slots, 'order' cheater. -/
open Finset MeasureTheory
namespace IntervalWeights
open Classical

/-- exactly one slot is on. -/
theorem one_on (a : ℕ → ℝ) (f : ℕ) (th : ℝ) (h0 : a 0 = 0) (h1 : a f = 1)
    (mono : ∀ c < f, a c ≤ a (c+1)) (t0 : 0 ≤ th) (t1 : th < 1) :
    ∃ k < f, (∀ c ≤ k, a c ≤ th) ∧ ∀ c, k < c → c ≤ f → th < a c := by
  have ex : ∃ c, th < a c := ⟨f, by linarith⟩
  have hk : Nat.find ex ≤ f := Nat.find_min' ex (by linarith)
  have p : Nat.find ex ≠ 0 := fun z => by have := Nat.find_spec ex; rw [z] at this; linarith
  refine ⟨Nat.find ex - 1, by omega, fun c hc => not_lt.1 (Nat.find_min ex (by omega)), ?_⟩
  intro c hc hf
  have : Nat.find ex ≤ c := by omega
  induction c, this using Nat.le_induction with
  | base => exact Nat.find_spec ex
  | succ n hn ih => exact (ih (by omega) (by omega)).trans_le (mono n (by omega))

/-- a dual planted with message [th<a] msg(l') reads the on slot from the telescoped carrier. -/
theorem reads_on {V C U : Type*} [AddCommGroup C] [AddCommGroup U] (w : C →+ U)
    (K : ℕ → ℝ → V → C) (msg : ℕ → V → U) (e : ℕ → ℝ → V → U) (th : ℝ)
    (pl : ∀ l a v, w (K l a v) = (if th < a then msg l v else 0) + e l a v)
    (a : ℕ → ℝ) (f : ℕ) (h0 : a 0 = 0) (h1 : a f = 1) (mono : ∀ c < f, a c ≤ a (c+1))
    (t0 : 0 ≤ th) (t1 : th < 1) (l : ℕ → ℕ) (v : ℕ → V) :
    ∃ k < f, a k ≤ th ∧ th < a (k+1) ∧ (∀ c < f, a c ≤ th → th < a (c+1) → c = k) ∧
      w (∑ c ∈ range f, (K (l c) (a (c+1)) (v c) - K (l c) (a c) (v c)))
      = msg (l k) (v k) + ∑ c ∈ range f, (e (l c) (a (c+1)) (v c) - e (l c) (a c) (v c)) := by
  obtain ⟨k, hk, lo, hi⟩ := one_on a f th h0 h1 mono t0 t1
  refine ⟨k, hk, lo k le_rfl, hi _ (by omega) (by omega), fun c hc x y => ?_, ?_⟩
  · by_contra n
    rcases lt_or_gt_of_ne n with n | n
    · linarith [lo (c+1) (by omega)]
    · linarith [hi c n (by omega)]
  · have : msg (l k) (v k) = ∑ c ∈ range f, if c = k then msg (l c) (v c) else 0 := by simp [hk]
    rw [this, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    have hc := mem_range.1 hc
    rw [map_sub, pl, pl]
    rcases lt_trichotomy c k with n | n | n
    · simp [n.ne, not_lt.2 (lo (c+1) (by omega)), not_lt.2 (lo c (by omega))]
    · subst n; simp [hi (c+1) (by omega) (by omega), not_lt.2 (lo c le_rfl)]; abel
    · simp [n.ne', hi (c+1) (by omega) (by omega), hi c n (by omega)]

/-- order cheater: a = 0, 1/2, 0, 1, slot 2 repeats slot 1: the carrier forgets the live child. -/
theorem order_cheat {V C : Type*} [AddCommGroup C] (K : ℕ → ℝ → V → C) (l l3 : ℕ) (v v3 : V) :
    (K l (1/2) v - K l 0 v) + (K l 0 v - K l (1/2) v) + (K l3 1 v3 - K l3 0 v3)
      = K l3 1 v3 - K l3 0 v3 := by abel

/-! Mass rule. th_l matters only through its grid cell θ (law p); on v θ = live child in the on slot. -/
section MassRule
variable {N Θ : Type*} [Fintype Θ] (lev : N → ℕ) (on : N → Θ → Option N) (x : N) (p : Θ → ℝ)
def reach : (D : ℕ) → (Fin D → Θ) → N → Prop
  | 0, _, v => v = x
  | D+1, th, v => if lev v = D+1 then ∃ c, on v (th 0) = some c ∧ reach D (Fin.tail th) c
      else reach D (Fin.tail th) v
theorem mass_rule (p1 : ∑ θ, p θ = 1) (hlev : ∀ v θ c, on v θ = some c → lev c < lev v)
    (mass : N → ℝ) (m0 : ∀ v, lev v = 0 → mass v = if v = x then 1 else 0)
    (m1 : ∀ v, lev v ≠ 0 → mass v = ∑ θ, p θ * (on v θ).elim 0 mass) (D : ℕ) :
    ∀ v, lev v ≤ D →
      ∑ th : Fin D → Θ, (if reach lev on x D th v then ∏ l, p (th l) else 0) = mass v := by
  induction D with
  | zero => intro v h; simp [reach, m0 v (by omega)]
  | succ D ih =>
    intro v h
    rw [← (Fin.consEquiv fun _ : Fin (D+1) => Θ).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, reach]
    by_cases c : lev v = D + 1
    · rw [m1 v (by omega)]
      refine sum_congr rfl fun θ _ => ?_
      cases hc : on v θ with
      | none => simp [c, hc, Fin.consEquiv]
      | some u =>
        have := hlev v θ u hc
        rw [Option.elim, ← ih u (by omega), mul_sum]
        refine sum_congr rfl fun th _ => ?_
        simp [c, hc, Fin.consEquiv]
    · rw [← one_mul (mass v), ← p1, sum_mul]
      refine sum_congr rfl fun θ _ => ?_
      rw [← ih v (by omega), mul_sum]
      refine sum_congr rfl fun th _ => ?_
      simp [c, Fin.consEquiv]
end MassRule

/-! Rounding light slots up -/
/-- Merge with m+1 children, the last one heaviest: the slots are ordered, and each has width at least w c / S.
up rounds up to the grid, at a factor of at most 1+τ on [lo,1]. -/
theorem width_rounding (up : ℝ → ℝ) (τ lo g : ℝ) (τ0 : 0 ≤ τ) (u1 : ∀ x, x ≤ up x)
    (u2 : ∀ x, lo ≤ x → x ≤ 1 → up x ≤ (1+τ) * x) (m : ℕ) (hg : (1+τ)^m ≤ g) (w : ℕ → ℝ) (wp : ∀ c, 0 < w c) (S : ℝ)
    (hS : S = w m + g * ∑ c ∈ range m, w c) (hlo : ∀ c < m, lo ≤ w c / S) (a : ℕ → ℝ) (a0 : a 0 = 0)
    (as : ∀ c < m, a (c+1) = up (a c + w c / S)) (al : a (m+1) = 1) :
    ∀ c ≤ m, a c < a (c+1) ∧ w c / (a (c+1) - a c) ≤ S := by
  have sn (k) : 0 ≤ ∑ c ∈ range k, w c := sum_nonneg fun c _ => (wp c).le
  have g0 : 0 ≤ g := le_trans (by positivity) hg
  have S0 : 0 < S := by rw [hS]; have := wp m; have := sn m; positivity
  have top (k) (hk : k ≤ m) : (1+τ)^k * (∑ c ∈ range k, w c) / S ≤ 1 - w m / S := by
    have : (1+τ)^k * (∑ c ∈ range k, w c) ≤ g * ∑ c ∈ range m, w c :=
      mul_le_mul ((pow_le_pow_right₀ (by linarith) hk).trans hg)
        (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun c _ _ => (wp c).le) (sn k) g0
    rw [le_sub_iff_add_le, ← add_div, div_le_one S0]; linarith
  have b : ∀ k ≤ m, 0 ≤ a k ∧ a k ≤ (1+τ)^k * (∑ c ∈ range k, w c) / S := by
    intro k
    induction k with
    | zero => simp [a0]
    | succ k ih =>
      intro hk
      obtain ⟨p, q⟩ := ih (by omega)
      have r : 0 < w k / S := div_pos (wp k) S0
      have z : 0 < a k + w k / S := by linarith
      rw [as k (by omega)]
      have g1 : 1 ≤ (1+τ)^k := one_le_pow₀ (by linarith)
      have : a k + w k / S ≤ (1+τ)^k * (∑ c ∈ range (k+1), w c) / S := by
        rw [sum_range_succ, mul_add, add_div, mul_div_assoc _ (w k)]; nlinarith
      have le : (1+τ)^k * (∑ c ∈ range (k+1), w c) / S ≤ (1+τ)^(k+1) * (∑ c ∈ range (k+1), w c) / S := by
        have := sn (k+1); gcongr <;> [linarith; omega]
      refine ⟨z.le.trans (u1 _), (u2 _ (by linarith [hlo k (by omega)])
        (by linarith [top (k+1) hk, div_pos (wp m) S0])).trans ?_⟩
      rw [pow_succ', mul_assoc, mul_div_assoc]; gcongr
  have key : ∀ c ≤ m, w c / S ≤ a (c+1) - a c := by
    intro c hc
    rcases hc.lt_or_eq with h | h
    · rw [as c h]; linarith [u1 (a c + w c / S)]
    · subst h
      linarith [(b c le_rfl).2, top c le_rfl]
  intro c hc
  have k := key c hc
  have r : 0 < w c / S := div_pos (wp c) S0
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ S0] at k; linarith

/-- honest trees: (weight bound, leaves with multiplicity); slot h has the largest weight. -/
inductive Good (γ : ℝ) : ℝ → ℕ → Prop
  | leaf : Good γ 1 1
  | node (f : ℕ) (w : Fin f → ℝ) (N : Fin f → ℕ) (h : Fin f) (w' : ℝ) (ch : ∀ c, Good γ (w c) (N c))
      (hv : ∀ c, w c ≤ w h) (hw : w' ≤ w h + γ * ∑ c ∈ univ.erase h, w c) : Good γ w' (∑ c, N c)
theorem width_growth_bound (γ : ℝ) (hγ : 1 ≤ γ) (w : ℝ) (N : ℕ) (h : Good γ w N) :
    w ≤ N * γ ^ Nat.log 2 N := by
  induction h with
  | leaf => simp
  | node f w N h w' ch hv hw ih =>
    obtain ⟨j, -, hj⟩ := exists_max_image univ N ⟨h, mem_univ _⟩
    have e1 := add_sum_erase univ w (mem_univ h)
    have e2 := add_sum_erase univ w (mem_univ j)
    have eN := add_sum_erase univ N (mem_univ j)
    set T := ∑ c, N c
    have sw : w' ≤ w j + γ * ∑ c ∈ univ.erase j, w c := by
      nlinarith [mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 (hv j))]
    have a : w j ≤ N j * γ ^ Nat.log 2 T :=
      (ih j).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hγ (Nat.log_mono_right (by omega))) (by positivity))
    have b : γ * ∑ c ∈ univ.erase j, w c ≤ ∑ c ∈ univ.erase j, (N c : ℝ) * γ ^ Nat.log 2 T := by
      rw [mul_sum]
      refine sum_le_sum fun c hc => ?_
      have i := mul_le_mul_of_nonneg_left (ih c) (show 0 ≤ γ by linarith)
      by_cases z : N c = 0
      · simpa [z] using i
      have : N c ≤ ∑ c ∈ univ.erase j, N c := single_le_sum (fun _ _ => Nat.zero_le _) hc
      have := hj c (mem_univ _)
      have l : Nat.log 2 (N c) + 1 ≤ Nat.log 2 T := by
        rw [← Nat.log_mul_base (by norm_num) z]; exact Nat.log_mono_right (by omega)
      have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hγ l) (show (0:ℝ) ≤ N c by positivity)
      rw [pow_succ] at this; linarith
    rw [← sum_mul] at b
    have : (T : ℝ) = N j + ∑ c ∈ univ.erase j, (N c : ℝ) := by rw [← eN]; push_cast; rfl
    rw [this]; linarith
end IntervalWeights
#print axioms IntervalWeights.one_on
#print axioms IntervalWeights.reads_on
#print axioms IntervalWeights.order_cheat
#print axioms IntervalWeights.mass_rule
#print axioms IntervalWeights.width_rounding
#print axioms IntervalWeights.width_growth_bound
