import ListRejection

/-! The list trial with its weight test, over a finite group: Lemma 1, Proposition 2 and Lemma 4. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking
variable {L : ℕ}

/-- A list trial. Lists l have the law μ, independently of the nonce y ~ P. T0 is the reference, T l a the target
of entry a, v l a its shift, and u the numbers of the pick. -/
structure ListTrial (Λ N : Type*) (L : ℕ) where
  μ : Λ → ℝ
  P : N → ℝ
  T0 : N → ℝ
  v : Λ → Fin L → N
  T : Λ → Fin L → N → ℝ
  u : Λ → N → Fin L → ℝ
  M0 : ℝ
  M : ℝ

namespace ListTrial
variable {Λ N : Type*} [Fintype Λ] [Fintype N] [DecidableEq N] [AddCommGroup N] (t : ListTrial Λ N L)

noncomputable def ratio (l : Λ) (y : N) (a : Fin L) : ℝ := t.T l a (y + t.v l a) / t.T0 y
/-- step 1: the weight test -/
noncomputable def keep (y : N) : ℝ := min 1 (t.T0 y / (t.M0 * t.P y))
/-- steps 2 and 3: a is picked, and passes the ratio test -/
noncomputable def ker (l : Λ) (y : N) (a : Fin L) : ℝ :=
  pick (t.u l y) (t.M * L) a * min 1 (t.ratio l y a / t.u l y a)
/-- Pr[output (l, a, z)] when index a is accepted with probability q l y a -/
noncomputable def out (q : Λ → N → Fin L → ℝ) (x : Λ × Fin L × N) : ℝ :=
  ∑ y, t.μ x.1 * t.P y * q x.1 y x.2.1 * ind (y + t.v x.1 x.2.1) x.2.2
/-- the acceptance probabilities of the exact trial -/
noncomputable def exact (l : Λ) (y : N) (a : Fin L) : ℝ := t.keep y * t.ker l y a
noncomputable def mass : Λ × Fin L × N → ℝ := t.out t.exact
/-- the ideal weight G -/
noncomputable def G : Λ × Fin L × N → ℝ := Trial.ideal t.μ t.T
/-- the missing mass: the trial accepts with probability (|G| - δ) / (M0 M) -/
noncomputable def δ : ℝ := ∑ x, t.G x - t.M0 * t.M * ∑ x, t.mass x
noncomputable def δ0 : ℝ := (∑ l, t.μ l * ∑ y, ∑ a, max (t.T0 y - t.M0 * t.P y) 0 * t.ratio l y a) / L
noncomputable def δ1 : ℝ := (∑ l, t.μ l * ∑ y, t.T0 y *
  (max (∑ a, t.u l y a - t.M * L) 0 + ∑ a, max (t.ratio l y a - t.u l y a) 0)) / L
noncomputable def δ2 : ℝ := (∑ l, t.μ l * ∑ y, ∑ a, if t.T0 y = 0 then t.T l a (y + t.v l a) else 0) / L

structure OK : Prop where
  μ : IsLaw t.μ
  P : IsLaw t.P
  T0 : ∀ y, 0 ≤ t.T0 y
  T : ∀ l a z, 0 ≤ t.T l a z
  u : ∀ l y a, 0 ≤ t.u l y a
  M0 : 0 < t.M0
  M : 0 < t.M
  L : 0 < L

variable {t}
theorem OK.ML (h : t.OK) : 0 < t.M * (L : ℝ) := by have := h.L; have := h.M; positivity

theorem out_eq (q l a y) : t.out q (l, a, y + t.v l a) = t.μ l * (t.P y * q l y a) := by
  simp [out, ind, mul_assoc]

theorem sum_shift (F : Λ × Fin L × N → ℝ) : ∑ x, F x = ∑ l, ∑ y, ∑ a, F (l, a, y + t.v l a) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => Setup.shift_sum _ _

theorem OK.P_keep (h : t.OK) (y) : t.P y * t.keep y = min (t.P y) (t.T0 y / t.M0) := by
  have := h.M0
  rcases (h.P.nonneg y).eq_or_lt with e | e
  · rw [← e, zero_mul, min_eq_left (div_nonneg (h.T0 y) this.le)]
  · rw [keep, mul_min_of_nonneg _ _ e.le, mul_one]; congr 1; field_simp

theorem OK.ratio0 (h : t.OK) (l y a) : 0 ≤ t.ratio l y a := div_nonneg (h.T _ _ _) (h.T0 _)

theorem OK.ker0 (h : t.OK) (l y a) : 0 ≤ t.ker l y a :=
  mul_nonneg (pick_nonneg (h.u l y) h.ML a) (le_min zero_le_one (div_nonneg (h.ratio0 _ _ _) (h.u _ _ _)))

theorem acc_bounds {r u k m : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (k0 : 0 ≤ k) (hk : k ≤ u / m) (hm : 0 < m) :
    k * min 1 (r / u) ≤ r / m ∧ r / m - k * min 1 (r / u) ≤ max (r - u) 0 / m + (u / m - k) := by
  rcases hu.eq_or_lt with e | e
  · subst e
    have : k = 0 := le_antisymm (by simpa using hk) k0
    subst this
    simp [max_eq_left hr, div_nonneg hr hm.le]
  · have a : r / m = u / m * (r / u) := by field_simp
    rcases le_total r u with c | c
    · have c1 : r / u ≤ 1 := (div_le_one e).mpr c
      have c0 : 0 ≤ r / u := div_nonneg hr hu
      rw [min_eq_right c1, max_eq_right (sub_nonpos.mpr c), a]
      rw [zero_div]
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr c1), mul_nonneg (sub_nonneg.mpr hk) c0]
    · rw [min_eq_left ((one_le_div e).mpr c), max_eq_left (sub_nonneg.mpr c), sub_div]
      exact ⟨by rw [mul_one]; exact hk.trans (by gcongr), by linarith⟩

theorem OK.ker_bounds (h : t.OK) (l y a) : t.ker l y a ≤ t.ratio l y a / (t.M * L) ∧
    t.ratio l y a / (t.M * L) - t.ker l y a ≤ max (t.ratio l y a - t.u l y a) 0 / (t.M * L)
      + (t.u l y a / (t.M * L) - pick (t.u l y) (t.M * L) a) :=
  acc_bounds (h.ratio0 _ _ _) (h.u _ _ _) (pick_nonneg (h.u l y) h.ML a) (pick_le (h.u l y) h.ML a) h.ML

/-- the gap at one point, scaled by M0 M L -/
theorem OK.gap (h : t.OK) (l y a) :
    0 ≤ t.T l a (y + t.v l a) - t.M0 * (t.M * L) * (t.P y * t.exact l y a) ∧
    t.T l a (y + t.v l a) - t.M0 * (t.M * L) * (t.P y * t.exact l y a) ≤
      max (t.T0 y - t.M0 * t.P y) 0 * t.ratio l y a
      + t.T0 y * (t.M * L * (t.u l y a / (t.M * L) - pick (t.u l y) (t.M * L) a) + max (t.ratio l y a - t.u l y a) 0)
      + if t.T0 y = 0 then t.T l a (y + t.v l a) else 0 := by
  have hM := h.ML
  have h0 := h.M0
  have e : t.M0 * (t.M * L) * (t.P y * t.exact l y a)
      = (t.T0 y - max (t.T0 y - t.M0 * t.P y) 0) * (t.M * L * t.ker l y a) := by
    have : t.M0 * min (t.P y) (t.T0 y / t.M0) = t.T0 y - max (t.T0 y - t.M0 * t.P y) 0 := by
      rw [mul_min_of_nonneg _ _ h0.le, mul_div_cancel₀ _ h0.ne']
      simp only [min_def, max_def]; split_ifs <;> linarith
    rw [exact, ← mul_assoc (t.P y), h.P_keep, ← this]; ring
  obtain ⟨k1, k2⟩ := h.ker_bounds l y a
  have k0 := mul_nonneg hM.le (h.ker0 l y a)
  rw [le_div_iff₀' hM] at k1
  have k3 : t.ratio l y a - t.M * L * t.ker l y a ≤
      t.M * L * (t.u l y a / (t.M * L) - pick (t.u l y) (t.M * L) a) + max (t.ratio l y a - t.u l y a) 0 := by
    have := mul_le_mul_of_nonneg_left k2 hM.le
    rw [mul_sub, mul_add, mul_div_cancel₀ _ hM.ne', mul_div_cancel₀ _ hM.ne'] at this
    linarith
  have m0 : 0 ≤ max (t.T0 y - t.M0 * t.P y) 0 := le_max_right _ _
  rw [e]
  split_ifs with z
  · have : max (t.T0 y - t.M0 * t.P y) 0 = 0 :=
      max_eq_right (by rw [z, zero_sub, neg_nonpos]; exact mul_nonneg h0.le (h.P.nonneg y))
    rw [this, z]; simp [h.T]
  · have a : t.T l a (y + t.v l a) = t.T0 y * t.ratio l y a := by rw [ratio]; field_simp
    have b := mul_le_mul_of_nonneg_left k1 (h.T0 y)
    have c := mul_le_mul_of_nonneg_left k1 m0
    have d := mul_le_mul_of_nonneg_left k3 (h.T0 y)
    have f := mul_nonneg m0 k0
    rw [a]; constructor <;> nlinarith

theorem OK.diff (h : t.OK) (q l y a) : t.G (l, a, y + t.v l a) - t.M0 * t.M * t.out q (l, a, y + t.v l a)
    = t.μ l * (t.T l a (y + t.v l a) - t.M0 * (t.M * L) * (t.P y * q l y a)) / L := by
  have hL : (L : ℝ) ≠ 0 := by have := h.L; positivity
  rw [out_eq, G, Trial.ideal]; field_simp

theorem OK.mass0 (h : t.OK) (x) : 0 ≤ t.mass x := sum_nonneg fun y _ =>
  mul_nonneg (mul_nonneg (mul_nonneg (h.μ.nonneg _) (h.P.nonneg _)) (mul_nonneg (le_min zero_le_one
    (div_nonneg (h.T0 y) (mul_nonneg h.M0.le (h.P.nonneg y)))) (h.ker0 _ _ _))) (ind_nonneg _ _)

theorem OK.scaled_le (h : t.OK) (x) : t.M0 * t.M * t.mass x ≤ t.G x := by
  obtain ⟨l, a, z⟩ := x
  obtain ⟨y, rfl⟩ : ∃ y, z = y + t.v l a := ⟨z - t.v l a, by simp⟩
  rw [← sub_nonneg, mass, h.diff]
  exact div_nonneg (mul_nonneg (h.μ.nonneg l) (h.gap l y a).1) (Nat.cast_nonneg _)

/-- **Lemma 1(a), pointwise bound.** -/
theorem mass_le (h : t.OK) (x) : t.mass x ≤ t.G x / (t.M0 * t.M) := by
  rw [le_div_iff₀' (mul_pos h.M0 h.M)]; exact h.scaled_le x

/-- **Lemma 1(a), acceptance rate and missing mass.** -/
theorem missing_mass (h : t.OK) : ∑ x, t.mass x = (∑ x, t.G x - t.δ) / (t.M0 * t.M) ∧
    0 ≤ t.δ ∧ t.δ ≤ t.δ0 + t.δ1 + t.δ2 := by
  have := mul_pos h.M0 h.M
  refine ⟨by rw [δ, sub_sub_cancel, mul_div_cancel_left₀ _ this.ne'], ?_, ?_⟩
  · rw [δ, mul_sum, ← sum_sub_distrib]; exact sum_nonneg fun x _ => sub_nonneg.mpr (h.scaled_le x)
  · rw [δ, mul_sum, ← sum_sub_distrib, sum_shift (t := t), δ0, δ1, δ2, ← add_div, ← add_div,
      ← sum_add_distrib, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun l _ => ?_
    simp only [mass, h.diff, ← sum_div, ← mul_sum]
    rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (h.μ.nonneg l))
      (Nat.cast_nonneg _)
    refine (sum_le_sum fun a _ => (h.gap l y a).2).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum (univ) _ (t.T0 y), sum_add_distrib, ← mul_sum univ _ (t.M * L),
      sum_gap h.ML, mul_div_cancel₀ _ h.ML.ne', mul_sum univ _ (max _ _)]

/-- a weight m below G / k, with missing mass d, normalizes to a law near G / |G| -/
theorem normalized {X : Type*} [Fintype X] {m G : X → ℝ} {k d : ℝ} (hk : 0 < k) (m0 : ∀ x, 0 ≤ m x)
    (hm : ∀ x, m x ≤ G x / k) (hd : ∑ x, G x - k * ∑ x, m x ≤ d) (hδ : d < ∑ x, G x) :
    tv (fun x => m x / ∑ x, m x) (fun x => G x / ∑ x, G x) ≤ d / ∑ x, G x ∧
    ∀ x, m x / ∑ x, m x ≤ G x / (∑ x, G x) / (1 - d / ∑ x, G x) := by
  have sc : ∀ x, k * m x ≤ G x := fun x => (le_div_iff₀' hk).mp (hm x)
  have d0 : 0 ≤ d := le_trans (by rw [mul_sum, ← sum_sub_distrib]; exact sum_nonneg fun x _ => sub_nonneg.mpr (sc x)) hd
  have hp : 0 < ∑ x, G x := d0.trans_lt hδ
  constructor
  · have := tv_normalise (fun x => k * m x) G (fun x => mul_nonneg hk.le (m0 x)) hp
    simp only [← mul_sum, mul_div_mul_left _ _ hk.ne'] at this
    refine this.trans (div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hd) hp.le)
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sc x))]
  · intro x
    have e : G x / (∑ x, G x) / (1 - d / ∑ x, G x) = G x / (∑ x, G x - d) := by
      have := (sub_pos.mpr hδ).ne'; field_simp
    rw [e, ← mul_div_mul_left _ _ hk.ne']
    exact div_le_div₀ ((mul_nonneg hk.le (m0 x)).trans (sc x)) (sc x) (sub_pos.mpr hδ) (by linarith)

/-- **Lemma 1(a), accepted outputs**: distance from G / |G|, and the pointwise bound. -/
theorem accepted (h : t.OK) (hδ : t.δ < ∑ x, t.G x) :
    tv (fun x => t.mass x / ∑ x, t.mass x) (fun x => t.G x / ∑ x, t.G x) ≤ t.δ / ∑ x, t.G x ∧
    ∀ x, t.mass x / ∑ x, t.mass x ≤ t.G x / (∑ x, t.G x) / (1 - t.δ / ∑ x, t.G x) :=
  normalized (mul_pos h.M0 h.M) h.mass0 (mass_le h) le_rfl hδ

/-- **Lemma 1(b).** -/
theorem bracket {u r : Fin L → ℝ} {m : ℝ} (u0 : ∀ a, 0 ≤ u a) (hu : ∀ a, min (r a) m ≤ u a) :
    max (∑ a, u a - m) 0 + ∑ a, max (r a - u a) 0 = max (∑ a, max (u a) (r a) - m) 0 := by
  have e : ∑ a, max (u a) (r a) = ∑ a, u a + ∑ a, max (r a - u a) 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by simp only [max_def]; split_ifs <;> linarith
  have p : 0 ≤ ∑ a, max (r a - u a) 0 := sum_nonneg fun _ _ => le_max_right _ _
  by_cases c : ∀ a, r a ≤ u a
  · have : ∑ a, max (r a - u a) 0 = 0 := sum_eq_zero fun a _ => max_eq_right (sub_nonpos.mpr (c a))
    rw [e, this]; simp
  · obtain ⟨a, ha⟩ := not_forall.mp c
    have a1 : m ≤ u a := (min_le_iff.mp (hu a)).resolve_left ha
    have a2 : u a ≤ ∑ a, u a := single_le_sum (fun a _ => u0 a) (mem_univ a)
    rw [e, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- **Lemma 1(c).** An implementation of precision η has the bounds of (a), with M0 / (1 + η) for M0. -/
theorem implementation (h : t.OK) (q : Λ → N → Fin L → ℝ) (η : ℝ) (η0 : 0 ≤ η)
    (up : ∀ l y a, t.P y * q l y a ≤ (1 + η) * t.T l a (y + t.v l a) / (t.M0 * t.M * L))
    (low : ∀ l y, ∑ a, t.exact l y a - η ≤ ∑ a, q l y a) :
    (∀ x, t.out q x ≤ t.G x / (t.M0 / (1 + η) * t.M)) ∧
    ∑ x, t.G x - t.M0 / (1 + η) * t.M * ∑ x, t.out q x ≤ t.δ + η * (∑ x, t.G x + t.M0 * t.M) := by
  have hk := mul_pos h.M0 h.M
  have hL : (0 : ℝ) < L := by have := h.L; positivity
  have e1 : 0 < 1 + η := by linarith
  constructor
  · rintro ⟨l, a, z⟩
    obtain ⟨y, rfl⟩ : ∃ y, z = y + t.v l a := ⟨z - t.v l a, by simp⟩
    rw [out_eq]
    refine (mul_le_mul_of_nonneg_left (up l y a) (h.μ.nonneg l)).trans (le_of_eq ?_)
    have := h.M0; have := h.M
    rw [G, Trial.ideal]; field_simp
  · have s : ∑ x, t.mass x - η ≤ ∑ x, t.out q x := by
      have e : ∑ l, t.μ l * ∑ y, t.P y * η = η := by rw [← sum_mul, ← sum_mul, h.μ.sum, h.P.sum]; ring
      have e2 : ∀ q, ∑ x, t.out q x = ∑ l, t.μ l * ∑ y, t.P y * ∑ a, q l y a := fun q => by
        rw [sum_shift (t := t)]; simp only [out_eq, mul_sum]
      rw [mass, e2, e2, sub_le_iff_le_add]
      conv_rhs => rw [← e, ← sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      rw [← mul_add, ← sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (h.μ.nonneg l)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [low l y]) (h.P.nonneg y)
    have d0 := (missing_mass h).2.1
    have g0 : 0 ≤ ∑ x, t.G x :=
      sum_nonneg fun x _ => (mul_nonneg hk.le (h.mass0 x)).trans (h.scaled_le x)
    have a : t.M0 / (1 + η) * t.M * ∑ x, t.out q x = t.M0 * t.M * (∑ x, t.out q x) / (1 + η) := by ring
    have b := mul_le_mul_of_nonneg_left s hk.le
    have c : t.M0 * t.M * ∑ x, t.mass x = ∑ x, t.G x - t.δ := by rw [δ]; ring
    rw [a, sub_le_comm, le_div_iff₀ e1]
    nlinarith [mul_nonneg η0 d0, mul_nonneg η0 (mul_nonneg η0 (add_nonneg g0 hk.le))]

theorem OK.out0 (h : t.OK) {q : Λ → N → Fin L → ℝ} (q0 : ∀ l y a, 0 ≤ q l y a) (x) : 0 ≤ t.out q x :=
  sum_nonneg fun y _ => mul_nonneg (mul_nonneg (mul_nonneg (h.μ.nonneg _) (h.P.nonneg _)) (q0 _ _ _)) (ind_nonneg _ _)

/-- **Lemma 1(c), accepted outputs**, with d = δ + η (|G| + M0 M). -/
theorem implementation_accepted (h : t.OK) (q : Λ → N → Fin L → ℝ) (q0 : ∀ l y a, 0 ≤ q l y a) (η : ℝ) (η0 : 0 ≤ η)
    (up : ∀ l y a, t.P y * q l y a ≤ (1 + η) * t.T l a (y + t.v l a) / (t.M0 * t.M * L))
    (low : ∀ l y, ∑ a, t.exact l y a - η ≤ ∑ a, q l y a)
    (d : ℝ) (hd : d = t.δ + η * (∑ x, t.G x + t.M0 * t.M)) (hδ : d < ∑ x, t.G x) :
    tv (fun x => t.out q x / ∑ x, t.out q x) (fun x => t.G x / ∑ x, t.G x) ≤ d / ∑ x, t.G x ∧
    ∀ x, t.out q x / ∑ x, t.out q x ≤ t.G x / (∑ x, t.G x) / (1 - d / ∑ x, t.G x) :=
  normalized (mul_pos (div_pos h.M0 (by linarith)) h.M) (h.out0 q0) (implementation h q η η0 up low).1
    (hd ▸ (implementation h q η η0 up low).2) hδ

/-! ### Proposition 2 -/

/-- the missing mass of a single challenge with constant m, averaged over the entries of the list -/
noncomputable def single (t : ListTrial Λ N L) (m : ℝ) : ℝ :=
  (∑ l, t.μ l * ∑ y, t.P y * ∑ a, max (t.ratio l y a - m) 0) / L

theorem sum_pos_part {x : Fin L → ℝ} (x0 : ∀ a, 0 ≤ x a) {m : ℝ} (m0 : 0 ≤ m) :
    ∑ a, max (x a - m) 0 ≤ max (∑ a, x a - m) 0 := by
  by_cases c : ∀ a, x a ≤ m
  · rw [sum_eq_zero fun a _ => max_eq_right (sub_nonpos.mpr (c a))]; exact le_max_right _ _
  · obtain ⟨a, ha⟩ := not_forall.mp c
    refine le_trans ?_ (le_max_left _ _)
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ x (mem_univ a), max_eq_left (by linarith)]
    have : ∑ b ∈ univ.erase a, max (x b - m) 0 ≤ ∑ b ∈ univ.erase a, x b :=
      sum_le_sum fun b _ => max_le (by linarith) (x0 b)
    linarith

/-- **Proposition 2.** -/
theorem list_gain (h : t.OK) (hP : ∀ y, 0 < t.P y) (h0 : t.T0 = t.P) (h1 : t.M0 = 1) (hu : t.u = t.ratio) :
    t.δ = t.δ1 ∧ t.single (t.M * L) ≤ t.δ ∧ t.δ ≤ t.single t.M ∧
    ∑ y, t.P y * max ((∑ l, t.μ l * ∑ a, t.ratio l y a) / L - t.M) 0 ≤ t.δ := by
  have hL : (0 : ℝ) < L := by have := h.L; positivity
  have hM := h.ML
  have e1 : t.δ1 = (∑ l, t.μ l * ∑ y, t.P y * max (∑ a, t.ratio l y a - t.M * L) 0) / L := by
    simp [δ1, h0, hu]
  have e : t.δ = t.δ1 := by
    rw [e1, δ, mul_sum, ← sum_sub_distrib, sum_shift (t := t), sum_div]
    refine sum_congr rfl fun l _ => ?_
    simp only [mass, h.diff, ← sum_div, ← mul_sum]
    congr 2
    refine sum_congr rfl fun y _ => ?_
    have g := sum_gap (u := t.ratio l y) hM
    rw [eq_div_iff hM.ne'] at g
    rw [← g, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    have p := (hP y).ne'
    have a1 : t.T l a (y + t.v l a) = t.P y * t.ratio l y a := by rw [ratio, h0]; field_simp
    have k : t.ker l y a = pick (t.ratio l y) (t.M * L) a := by
      rw [ker, hu]
      by_cases z : t.ratio l y a = 0
      · have b1 := pick_le (h.ratio0 l y) hM a
        rw [z, zero_div] at b1
        rw [le_antisymm b1 (pick_nonneg (h.ratio0 l y) hM a), zero_mul]
      · rw [div_self z, min_self, mul_one]
    rw [a1, exact, k, keep, h0, h1, one_mul, one_mul, div_self p, min_self]
    have := h.M.ne'
    field_simp
  refine ⟨e, ?_, ?_, ?_⟩ <;> rw [e, e1]
  · exact div_le_div_of_nonneg_right (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (sum_pos_part (h.ratio0 l y) hM.le) (hP y).le) (h.μ.nonneg l)) hL.le
  · refine div_le_div_of_nonneg_right (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (max_le ?_ (sum_nonneg fun _ _ => le_max_right _ _)) (hP y).le) (h.μ.nonneg l)) hL.le
    have : ∑ a, t.ratio l y a - t.M * L = ∑ a, (t.ratio l y a - t.M) := by simp [sum_sub_distrib, mul_comm]
    rw [this]; exact sum_le_sum fun _ _ => le_max_left _ _
  · simp only [mul_sum univ _ (t.μ _)]
    rw [sum_comm, sum_div]
    refine sum_le_sum fun y _ => ?_
    have : ∑ l, t.μ l * (t.P y * max (∑ a, t.ratio l y a - t.M * L) 0)
        = t.P y * ∑ l, t.μ l * max (∑ a, t.ratio l y a - t.M * L) 0 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (div_nonneg
      (sum_nonneg fun l _ => mul_nonneg (h.μ.nonneg l) (le_max_right _ _)) hL.le)) (hP y).le
    rw [le_div_iff₀ hL, sub_mul, div_mul_cancel₀ _ hL.ne']
    have : t.M * L = ∑ l, t.μ l * (t.M * L) := by rw [← sum_mul, h.μ.sum, one_mul]
    conv_lhs => rw [this, ← sum_sub_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [← mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.μ.nonneg l)
end ListTrial

/-! ### Lemma 4: loops that show three exits -/
section Exits
variable {X : Type*} [Fintype X]

/-- E φ(exits of the rejected trials, output) for at most n independent trials. A trial takes the first exit
(true) with probability e, outputs x with probability m x, and otherwise takes the second exit (false). -/
def loop3 (e : ℝ) (m : X → ℝ) : ℕ → (List Bool → Option X → ℝ) → ℝ
  | 0, φ => φ [] none
  | n + 1, φ => ∑ x, m x * φ [] (some x) + e * loop3 e m n (fun k => φ (true :: k))
      + (1 - e - ∑ x, m x) * loop3 e m n (fun k => φ (false :: k))

theorem loop3_mul {m w : X → ℝ} {e l c : ℝ} (e0 : 0 ≤ e) (h0 : ∀ x, 0 ≤ m x) (hmw : ∀ x, m x ≤ l * w x)
    (hs : ∑ x, w x ≤ ∑ x, m x) (h1 : e + ∑ x, m x ≤ 1) (hl : 1 ≤ l) (n : ℕ) (φ ψ : List Bool → Option X → ℝ)
    (hφ : ∀ k o, 0 ≤ φ k o) (hψ : ∀ k o, φ k o ≤ c * ψ k o) :
    0 ≤ loop3 e m n φ ∧ loop3 e m n φ ≤ l * c * loop3 e w n ψ := by
  induction n generalizing φ ψ with
  | zero =>
    simp only [loop3, mul_assoc]
    exact ⟨hφ _ _, (hψ _ _).trans (le_mul_of_one_le_left ((hφ _ _).trans (hψ _ _)) hl)⟩
  | succ n ih =>
    have i := ih (fun k => φ (true :: k)) (fun k => ψ (true :: k)) (fun _ _ => hφ _ _) fun _ _ => hψ _ _
    have j := ih (fun k => φ (false :: k)) (fun k => ψ (false :: k)) (fun _ _ => hφ _ _) fun _ _ => hψ _ _
    refine ⟨add_nonneg (add_nonneg (sum_nonneg fun x _ => mul_nonneg (h0 x) (hφ _ _)) (mul_nonneg e0 i.1))
      (mul_nonneg (by linarith) j.1), ?_⟩
    rw [loop3, loop3, mul_add, mul_add, mul_sum]
    refine add_le_add (add_le_add (sum_le_sum fun x _ => ?_) ?_) ?_
    · exact (mul_le_mul (hmw x) (hψ _ _) (hφ _ _) ((h0 x).trans (hmw x))).trans (le_of_eq (by ring))
    · exact (mul_le_mul_of_nonneg_left i.2 e0).trans (le_of_eq (by ring))
    · exact (mul_le_mul (show 1 - e - ∑ x, m x ≤ 1 - e - ∑ x, w x by linarith) j.2 j.1 (by linarith)).trans
        (le_of_eq (by ring))

/-- q adaptive requests for loops: the state picks the request and records the transcript -/
def game3 {σ : Type*} (e : σ → ℝ) (m : σ → X → ℝ) (n : ℕ) (step : σ → List Bool → Option X → σ) (win : σ → ℝ) :
    ℕ → σ → ℝ
  | 0, s => win s
  | q + 1, s => loop3 (e s) (m s) n fun k o => game3 e m n step win q (step s k o)
end Exits

/-- What a loop shows of one trial: it passes the weight test with probability p0, and outputs x with probability m x. -/
structure Round (Λ N : Type*) (L : ℕ) where
  μ : Λ → ℝ
  T : Λ → Fin L → N → ℝ
  m : Λ × Fin L × N → ℝ
  p0 : ℝ
  M0 : ℝ
  M : ℝ

namespace Round
variable {Λ N : Type*} [Fintype Λ] [Fintype N]

/-- Sim's output in one round: pass the weight test, continue with probability (1 - d) / M, and draw a list,
a uniform index and a response from the normalized target. The signer's m does not occur. -/
noncomputable def sim (r : Round Λ N L) (d : ℝ) (x : Λ × Fin L × N) : ℝ :=
  r.p0 * ((1 - d) / r.M) * (r.μ x.1 * (1 / L) * (r.T x.1 x.2.1 x.2.2 / ∑ z, r.T x.1 x.2.1 z))

/-- the pointwise bound of Lemma 1, and the second and third items of Condition C -/
structure CondC (r : Round Λ N L) (ε d d0 : ℝ) : Prop where
  μ : IsLaw r.μ
  M0 : 0 < r.M0
  M : 0 < r.M
  L : 0 < L
  m0 : ∀ x, 0 ≤ r.m x
  m1 : ∑ x, r.m x ≤ r.p0
  p1 : r.p0 ≤ 1
  le : ∀ x, r.m x ≤ Trial.ideal r.μ r.T x / (r.M0 * r.M)
  ε0 : 0 ≤ ε
  T : ∀ l a, |∑ z, r.T l a z - 1| ≤ ε
  δ : ∑ x, Trial.ideal r.μ r.T x - r.M0 * r.M * ∑ x, r.m x + 4 * ε ≤ d
  lo : (1 + ε) * (1 - d0) ≤ r.M0 * r.p0
  hi : r.M0 * r.p0 ≤ 1 + ε
  d1 : d < 1
  d00 : 0 ≤ d0
  d01 : d0 < 1

variable {r : Round Λ N L} {ε d d0 : ℝ}

theorem CondC.δ0 (c : r.CondC ε d d0) : 0 ≤ ∑ x, Trial.ideal r.μ r.T x - r.M0 * r.M * ∑ x, r.m x := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_nonneg fun x _ => sub_nonneg.mpr ((le_div_iff₀' (mul_pos c.M0 c.M)).mp (c.le x))

theorem round_le (c : r.CondC ε d d0) :
    (∀ x, r.m x ≤ (1 - d)⁻¹ * (1 - d0)⁻¹ * r.sim d x) ∧ ∑ x, r.sim d x ≤ ∑ x, r.m x := by
  have hL : (0 : ℝ) < L := by have := c.L; positivity
  have hM := c.M
  have h0 := c.M0
  have dd := c.δ0
  have e0 := c.ε0
  have e1 : ε < 1 := by linarith [c.δ, c.d1]
  have a : 0 < 1 - d := sub_pos.mpr c.d1
  have b : 0 < 1 - d0 := sub_pos.mpr c.d01
  have Tp : ∀ l a, 0 < ∑ z, r.T l a z := fun l a => by linarith [(abs_le.mp (c.T l a)).1]
  constructor
  · rintro ⟨l, i, z⟩
    refine (c.le _).trans ?_
    have T1 : ∑ z, r.T l i z ≤ 1 + ε := by linarith [(abs_le.mp (c.T l i)).2]
    have e : (1 - d)⁻¹ * (1 - d0)⁻¹ * r.sim d (l, i, z) = Trial.ideal r.μ r.T (l, i, z) / (r.M0 * r.M)
        * (r.M0 * r.p0 / ((1 - d0) * ∑ z, r.T l i z)) := by
      have := (Tp l i).ne'
      rw [sim, Trial.ideal]; field_simp
    rw [e]
    refine le_mul_of_one_le_right ((c.m0 _).trans (c.le _)) ?_
    rw [one_le_div (mul_pos b (Tp l i))]
    nlinarith [c.lo]
  · have s : ∑ x, r.sim d x = r.p0 * ((1 - d) / r.M) := by
      simp only [sim, ← mul_sum, Fintype.sum_prod_type, ← sum_div, div_self (Tp _ _).ne']
      simp [hL.ne', c.μ.sum]
    have g : 1 - ε ≤ ∑ x, Trial.ideal r.μ r.T x := by
      have : 1 - ε = ∑ l, ∑ _a : Fin L, r.μ l * (1 / L) * (1 - ε) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [sum_congr rfl fun l _ => (show (L : ℝ) * (r.μ l * (1 / L) * (1 - ε)) = r.μ l * (1 - ε) by field_simp),
          ← sum_mul, c.μ.sum, one_mul]
      rw [this]
      simp only [Trial.ideal, Fintype.sum_prod_type, ← mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (c.T l a)).1])
        (mul_nonneg (c.μ.nonneg l) (by positivity))
    rw [s, ← mul_le_mul_iff_right₀ (mul_pos h0 hM)]
    have : r.M0 * r.M * (r.p0 * ((1 - d) / r.M)) = r.M0 * r.p0 * (1 - d) := by field_simp
    rw [this]
    nlinarith [c.hi, c.δ, mul_nonneg e0 dd, mul_nonneg e0 e0]

/-- **Lemma 4, over q adaptive requests.** With fresh lists and all exits shown, the signer's loops win at most
Υ ^ q times as often as Sim's. -/
theorem simulator {σ : Type*} (r : σ → Round Λ N L) (c : ∀ s, (r s).CondC ε d d0)
    (n : ℕ) (step : σ → List Bool → Option (Λ × Fin L × N) → σ) (win : σ → ℝ) (hw : ∀ s, 0 ≤ win s) (q : ℕ) (s : σ) :
    game3 (fun s => 1 - (r s).p0) (fun s => (r s).m) n step win q s ≤ ((1 - d)⁻¹ * (1 - d0)⁻¹) ^ q *
      game3 (fun s => 1 - (r s).p0) (fun s => (r s).sim d) n step win q s := by
  have hl : 1 ≤ (1 - d)⁻¹ * (1 - d0)⁻¹ := by
    have c := c s
    have : 0 ≤ d := by linarith [c.δ, c.ε0, c.δ0]
    exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ (sub_pos.mpr c.d1)).mpr (by linarith))
      ((one_le_inv₀ (sub_pos.mpr c.d01)).mpr (by linarith [c.d00]))
  refine And.right (a := 0 ≤ game3 (fun s => 1 - (r s).p0) (fun s => (r s).m) n step win q s) ?_
  induction q generalizing s with
  | zero => simp [game3, hw]
  | succ q ih =>
    rw [pow_succ']
    exact loop3_mul (sub_nonneg.mpr (c s).p1) (c s).m0 (round_le (c s)).1 (round_le (c s)).2
      (by linarith [(c s).m1]) hl n _ _ (fun _ _ => (ih _).1) fun _ _ => (ih _).2
end Round

namespace ListTrial
variable {Λ N : Type*} [Fintype Λ] [Fintype N] [DecidableEq N] [AddCommGroup N]

/-- the pass rate of the weight test -/
noncomputable def p0 (t : ListTrial Λ N L) : ℝ := ∑ y, t.P y * t.keep y
/-- the exact trial as a round -/
noncomputable def round (t : ListTrial Λ N L) : Round Λ N L := ⟨t.μ, t.T, t.mass, t.p0, t.M0, t.M⟩
/-- an implementation of precision η, whose weight test passes with probability p, as a round -/
noncomputable def roundOf (t : ListTrial Λ N L) (q : Λ → N → Fin L → ℝ) (p η : ℝ) : Round Λ N L :=
  ⟨t.μ, t.T, t.out q, p, t.M0 / (1 + η), t.M⟩

variable {t : ListTrial Λ N L} {ε d d0 : ℝ}

theorem OK.keep01 (h : t.OK) (y) : 0 ≤ t.keep y ∧ t.keep y ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (h.T0 y) (mul_nonneg h.M0.le (h.P.nonneg y))), min_le_left _ _⟩

theorem OK.mass_le_p0 (h : t.OK) : ∑ x, t.mass x ≤ t.p0 ∧ t.p0 ≤ 1 := by
  refine ⟨?_, (sum_le_sum fun y _ => mul_le_of_le_one_right (h.P.nonneg y) (h.keep01 y).2).trans h.P.sum.le⟩
  rw [sum_shift (t := t), ← one_mul t.p0, ← h.μ.sum, sum_mul]
  refine sum_le_sum fun l _ => ?_
  simp only [mass, out_eq, ← mul_sum, exact]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (h.keep01 y).1 ?_) (h.P.nonneg y)) (h.μ.nonneg l)
  exact (sum_le_sum fun a _ => mul_le_of_le_one_right (pick_nonneg (h.u l y) h.ML a) (min_le_left _ _)).trans
    (by rw [sum_pick h.ML, div_le_one h.ML]; exact min_le_right _ _)

/-- the exact trial meets the hypotheses of Lemma 4 under Condition C -/
theorem round_condC (h : t.OK) (ε0 : 0 ≤ ε) (hT : ∀ l a, |∑ z, t.T l a z - 1| ≤ ε) (hδ : t.δ + 4 * ε ≤ d)
    (lo : (1 + ε) * (1 - d0) ≤ t.M0 * t.p0) (hi : t.M0 * t.p0 ≤ 1 + ε) (d1 : d < 1) (d00 : 0 ≤ d0) (d01 : d0 < 1) :
    t.round.CondC ε d d0 :=
  ⟨h.μ, h.M0, h.M, h.L, h.mass0, h.mass_le_p0.1, h.mass_le_p0.2, mass_le h, ε0, hT, hδ, lo, hi, d1, d00, d01⟩

/-- so does an implementation as in Lemma 1(c), with its constant and its missing mass -/
theorem roundOf_condC (h : t.OK) (q : Λ → N → Fin L → ℝ) (q0 : ∀ l y a, 0 ≤ q l y a) (p η : ℝ) (η0 : 0 ≤ η)
    (up : ∀ l y a, t.P y * q l y a ≤ (1 + η) * t.T l a (y + t.v l a) / (t.M0 * t.M * L))
    (low : ∀ l y, ∑ a, t.exact l y a - η ≤ ∑ a, q l y a) (p0 : ∑ x, t.out q x ≤ p) (p1 : p ≤ 1)
    (ε0 : 0 ≤ ε) (hT : ∀ l a, |∑ z, t.T l a z - 1| ≤ ε) (hδ : t.δ + η * (∑ x, t.G x + t.M0 * t.M) + 4 * ε ≤ d)
    (lo : (1 + ε) * (1 - d0) ≤ t.M0 / (1 + η) * p) (hi : t.M0 / (1 + η) * p ≤ 1 + ε)
    (d1 : d < 1) (d00 : 0 ≤ d0) (d01 : d0 < 1) : (t.roundOf q p η).CondC ε d d0 :=
  ⟨h.μ, div_pos h.M0 (by linarith), h.M, h.L, h.out0 q0, p0, p1, (implementation h q η η0 up low).1, ε0, hT,
    le_trans (add_le_add (implementation h q η η0 up low).2 le_rfl) hδ, lo, hi, d1, d00, d01⟩

/-! ### An instance, in which the proposal is not the reference and one ratio exceeds M -/

/-- Nonces in Z/2 from a fair coin, reference and targets (3/4, 1/4), shifts 0 and 1, exact ratios. -/
noncomputable def small (M : ℝ) : ListTrial Unit (ZMod 2) 2 where
  μ _ := 1
  P _ := 1 / 2
  T0 y := if y = 0 then 3 / 4 else 1 / 4
  v _ a := if a = 0 then 0 else 1
  T _ _ z := if z = 0 then 3 / 4 else 1 / 4
  u _ y a := if a = 0 then 1 else if y = 0 then 1 / 3 else 3
  M0 := 3 / 2
  M := M

theorem sum_two (f : ZMod 2 → ℝ) : ∑ y, f y = f 0 + f 1 := Fin.sum_univ_two f

theorem small_ok {M : ℝ} (hM : 0 < M) : (small M).OK := by
  refine ⟨⟨fun _ => by simp [small], by simp [small]⟩, ⟨fun _ => by simp [small], by norm_num [small, sum_two]⟩,
    fun _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, by norm_num [small], hM, two_pos⟩ <;>
  simp only [small] <;> split_ifs <;> norm_num

/-- At M = 2 nothing is lost and Condition C holds, although one ratio is 3. At M = 3 / 2 the list overflows. -/
theorem small_spec : (small 2).ratio () 1 1 = 3 ∧ (small 2).round.CondC 0 0 0 ∧ 0 < (small (3 / 2)).δ := by
  have o : (1 + 1 : ZMod 2) = 0 := rfl
  have o2 : (2 : ZMod 2) = 0 := rfl
  have p : (small 2).p0 = 2 / 3 := by norm_num [p0, keep, small, sum_two]
  refine ⟨by norm_num [ratio, small, o], round_condC (small_ok two_pos) le_rfl (fun _ _ => by norm_num [small, sum_two]) ?_
    (by rw [p]; norm_num [small]) (by rw [p]; norm_num [small]) one_pos le_rfl one_pos, ?_⟩
  · refine le_trans (by simpa using (missing_mass (small_ok two_pos)).2.2) (le_of_eq ?_)
    norm_num [δ0, δ1, δ2, ratio, small, sum_two]
    rw [if_pos o2]; norm_num
  · rw [δ, sum_shift (t := small (3 / 2)), sum_shift (t := small (3 / 2)) (mass _)]
    simp only [mass, out_eq]
    norm_num [G, Trial.ideal, exact, keep, ker, pick, cum, ratio, small, sum_two]
    rw [if_pos o2, if_pos o2]; norm_num

/-- Without the weight test, the pointwise bound of Lemma 1(a) fails on this instance. -/
theorem small_needs_test : (small 2).G ((), 0, 1) / ((small 2).M0 * (small 2).M) < (small 2).out (small 2).ker ((), 0, 1) := by
  have := out_eq (t := small 2) (small 2).ker () 0 1
  rw [show (1 : ZMod 2) + (small 2).v () 0 = 1 by simp [small]] at this
  rw [this]
  norm_num [G, Trial.ideal, ker, pick, cum, ratio, small]
end ListTrial
end ListRejectionSig.ListSignerMasking
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.mass_le
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.missing_mass
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.accepted
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.bracket
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.implementation
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.list_gain
#print axioms ListRejectionSig.ListSignerMasking.Round.simulator
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.implementation_accepted
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.round_condC
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.roundOf_condC
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.small_spec
#print axioms ListRejectionSig.ListSignerMasking.ListTrial.small_needs_test
