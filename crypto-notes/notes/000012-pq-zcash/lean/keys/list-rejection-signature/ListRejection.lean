import AdaptiveMessages

/-! List rejection, finite model: one trial, the capped loop, the q-fold simulation bound. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking
variable {L : ℕ}

/-- running sum of the first n bounds -/
def cum (u : Fin L → ℝ) (n : ℕ) : ℝ := ∑ b : Fin L, if b.val < n then u b else 0
/-- Pr over U uniform in [0,M) that the running sum first passes U at index a (see pick_count) -/
noncomputable def pick (u : Fin L → ℝ) (M : ℝ) (a : Fin L) : ℝ :=
  (min (cum u (a + 1)) M - min (cum u a) M) / M

theorem cum_succ (u : Fin L → ℝ) (a : Fin L) : cum u (a + 1) = cum u a + u a := by
  have : u a = ∑ b, if b = a then u b else 0 := by simp
  rw [this, cum, cum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem cum_mono {u : Fin L → ℝ} (hu : ∀ a, 0 ≤ u a) : Monotone (cum u) := fun n m h =>
  sum_le_sum fun b _ => by
    split_ifs
    exacts [le_rfl, by omega, hu b, le_rfl]

theorem cum_top (u : Fin L → ℝ) : cum u L = ∑ a, u a := by simp [cum]

/-- the integer pick of the scheme: U uniform in {0..M-1}, a = first index whose running sum exceeds U -/
theorem pick_count (u : Fin L → ℕ) (M : ℕ) (a : Fin L) :
    (((range M).filter fun U : ℕ => (U : ℝ) < cum (fun b => (u b : ℝ)) (a + 1) ∧
        ∀ b : Fin L, b < a → ¬ (U : ℝ) < cum (fun b => (u b : ℝ)) (b + 1)).card : ℝ) / M
      = pick (fun b => (u b : ℝ)) M a := by
  have mono := cum_mono (u := fun b => (u b : ℝ)) fun _ => Nat.cast_nonneg _
  have nat : ∀ n, ∃ A : ℕ, cum (fun b => (u b : ℝ)) n = A := fun n =>
    ⟨∑ b : Fin L, if b.val < n then u b else 0, by simp [cum]⟩
  obtain ⟨A, hA⟩ := nat a
  obtain ⟨B, hB⟩ := nat (a + 1)
  have hAB : A ≤ B := by
    have := mono (Nat.le_succ a.val); rw [hA, hB] at this; exact_mod_cast this
  have : ((range M).filter fun U : ℕ => (U : ℝ) < cum (fun b => (u b : ℝ)) (a + 1) ∧
        ∀ b : Fin L, b < a → ¬ (U : ℝ) < cum (fun b => (u b : ℝ)) (b + 1)) = Ico (min A M) (min B M) := by
    ext U
    have : (∀ b : Fin L, b < a → ¬ (U : ℝ) < cum (fun b => (u b : ℝ)) (b + 1)) ↔ A ≤ U := by
      rw [← Nat.cast_le (α := ℝ), ← hA]
      constructor
      · intro h
        obtain ⟨a, ha⟩ := a
        cases a with
        | zero => simp [cum]
        | succ a => exact not_lt.mp (h ⟨a, by omega⟩ (by simp [Fin.lt_def]))
      · intro h b hb
        exact not_lt.mpr ((mono (show b.val + 1 ≤ a.val from hb)).trans h)
    simp only [mem_filter, mem_range, mem_Ico, this, hB, Nat.cast_lt]
    omega
  rw [this, Nat.card_Ico, pick, hA, hB, Nat.cast_sub (by omega)]
  simp

section pick
variable {u : Fin L → ℝ} {M : ℝ}
theorem pick_nonneg (hu : ∀ a, 0 ≤ u a) (hM : 0 < M) (a : Fin L) : 0 ≤ pick u M a :=
  div_nonneg (sub_nonneg.mpr (min_le_min_right _ (cum_mono hu (Nat.le_succ _)))) hM.le

theorem pick_le (hu : ∀ a, 0 ≤ u a) (hM : 0 < M) (a : Fin L) : pick u M a ≤ u a / M := by
  unfold pick; gcongr; rw [cum_succ]
  have := hu a
  simp only [min_def]; split_ifs <;> linarith

theorem pick_eq (hu : ∀ a, 0 ≤ u a) (h : ∑ a, u a ≤ M) (a : Fin L) : pick u M a = u a / M := by
  rw [← cum_top] at h
  rw [pick, min_eq_left ((cum_mono hu a.2).trans h), min_eq_left ((cum_mono hu a.2.le).trans h), cum_succ]
  simp

theorem sum_pick (hM : 0 < M) : ∑ a, pick u M a = min (∑ a, u a) M / M := by
  simp only [pick]
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun n => min (cum u (n + 1)) M - min (cum u n) M),
    sum_range_sub (fun n => min (cum u n) M), cum_top]
  simp [cum, hM.le]

theorem sum_gap (hM : 0 < M) : ∑ a, (u a / M - pick u M a) = max (∑ a, u a - M) 0 / M := by
  rw [sum_sub_distrib, sum_pick hM, ← sum_div, ← sub_div]
  congr 1
  simp only [min_def, max_def]; split_ifs <;> linarith
end pick

/-- One trial. Λ: lists, with an arbitrary joint law μ, independent of y ~ P.
v l a = c_a s (the only place where the secret enters, besides the free choice of u). -/
structure Trial (Λ N : Type*) (L : ℕ) where
  μ : Λ → ℝ
  P : N → ℝ
  v : Λ → Fin L → N
  T : Λ → Fin L → N → ℝ      -- target weight T_{c_a}
  u : Λ → N → Fin L → ℝ      -- the bounds u_a
  M : ℝ                      -- M' = Mr * L

namespace Trial
variable {Λ N : Type*} [Fintype Λ] [Fintype N] [DecidableEq N] [AddCommGroup N] (t : Trial Λ N L)

noncomputable def ratio (l : Λ) (y : N) (a : Fin L) : ℝ := t.T l a (y + t.v l a) / t.P y
/-- two-stage pick: hit a, then accept w.p. ratio_a / u_a (capped at 1 if u_a is not an upper bound) -/
noncomputable def ker (l : Λ) (y : N) (a : Fin L) : ℝ :=
  pick (t.u l y) t.M a * min 1 (t.ratio l y a / t.u l y a)
/-- Pr[the trial outputs (list, a, z)] -/
noncomputable def mass (x : Λ × Fin L × N) : ℝ :=
  ∑ y, t.μ x.1 * t.P y * t.ker x.1 y x.2.1 * ind (y + t.v x.1 x.2.1) x.2.2
/-- list law x uniform index x target: no v, P, u, M -/
noncomputable def ideal (μ : Λ → ℝ) (T : Λ → Fin L → N → ℝ) (x : Λ × Fin L × N) : ℝ :=
  μ x.1 * (1 / L) * T x.1 x.2.1 x.2.2
/-- delta = E (sum u - M')_+ / L -/
noncomputable def δ : ℝ := (∑ l, ∑ y, t.μ l * t.P y * max (∑ a, t.u l y a - t.M) 0) / L
/-- target mass that no bound covers: z - c s outside supp P, or u_a < ratio_a (clipped bounds) -/
noncomputable def δ0 : ℝ :=
  (∑ l, ∑ y, t.μ l * ∑ a, max (t.T l a (y + t.v l a) - t.P y * t.u l y a) 0) / L

structure OK : Prop where
  μ : IsLaw t.μ
  P : IsLaw t.P
  T : ∀ l a z, 0 ≤ t.T l a z
  u : ∀ l y a, 0 ≤ t.u l y a
  M : 0 < t.M
  L : 0 < L

/-- u_a ≥ ratio_a and supp T(. + c s) ⊆ supp P, in one inequality -/
def Covers (l : Λ) (y : N) (a : Fin L) : Prop := t.T l a (y + t.v l a) ≤ t.P y * t.u l y a

variable {t}
theorem covers_iff (h : t.OK) (l y a) : t.Covers l y a ↔
    t.ratio l y a ≤ t.u l y a ∧ (t.P y = 0 → t.T l a (y + t.v l a) = 0) := by
  unfold Covers ratio
  rcases (h.P.nonneg y).eq_or_lt with e | e
  · simp only [← e, zero_mul, div_zero, h.u, true_and, forall_true_left]
    exact ⟨fun x => le_antisymm x (h.T _ _ _), le_of_eq⟩
  · simp [div_le_iff₀' e, e.ne']

theorem δ0_eq_zero (hc : ∀ l y a, t.Covers l y a) : t.δ0 = 0 := by
  have : ∀ l y a, max (t.T l a (y + t.v l a) - t.P y * t.u l y a) 0 = 0 := fun l y a =>
    max_eq_right (sub_nonpos.mpr (hc l y a))
  simp [δ0, this]

theorem mass_eq (l a y) : t.mass (l, a, y + t.v l a) = t.μ l * (t.P y * t.ker l y a) := by
  simp [mass, ind, mul_assoc]

theorem OK.acc0 (h : t.OK) (l y a) : 0 ≤ min 1 (t.ratio l y a / t.u l y a) :=
  le_min zero_le_one (div_nonneg (div_nonneg (h.T _ _ _) (h.P.nonneg _)) (h.u _ _ _))
theorem OK.ker0 (h : t.OK) (l y a) : 0 ≤ t.ker l y a :=
  mul_nonneg (pick_nonneg (h.u l y) h.M a) (h.acc0 l y a)
theorem OK.ker1 (h : t.OK) (l y) : ∑ a, t.ker l y a ≤ 1 :=
  (sum_le_sum fun a _ => mul_le_of_le_one_right (pick_nonneg (h.u l y) h.M a) (min_le_left _ _)).trans
    (by rw [sum_pick h.M, div_le_one h.M]; exact min_le_right _ _)

theorem OK.gap (h : t.OK) (l y a) : t.T l a (y + t.v l a) / t.M - t.P y * t.ker l y a
    = max (t.T l a (y + t.v l a) - t.P y * t.u l y a) 0 / t.M
      + t.P y * min 1 (t.ratio l y a / t.u l y a) * (t.u l y a / t.M - pick (t.u l y) t.M a) := by
  have := mul_acc (t.P y * t.u l y a) (t.T l a (y + t.v l a)) 1
    (mul_nonneg (h.P.nonneg _) (h.u _ _ _)) (h.T _ _ _) one_pos
  rw [min_eq _ _ _ one_pos, one_mul, div_one, ← div_div] at this
  have e : max (t.T l a (y + t.v l a) - t.P y * t.u l y a) 0
      = t.T l a (y + t.v l a) - t.P y * t.u l y a * min 1 (t.ratio l y a / t.u l y a) := by
    unfold ratio; linarith
  rw [e, ker]; ring

theorem OK.mass0 (h : t.OK) (x) : 0 ≤ t.mass x := sum_nonneg fun _ _ =>
  mul_nonneg (mul_nonneg (mul_nonneg (h.μ.nonneg _) (h.P.nonneg _)) (h.ker0 _ _ _)) (ind_nonneg _ _)

theorem sum_shift (F : Λ × Fin L × N → ℝ) : ∑ x, F x = ∑ l, ∑ y, ∑ a, F (l, a, y + t.v l a) := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun a _ => Setup.shift_sum _ _

theorem OK.mass1 (h : t.OK) : ∑ x, t.mass x ≤ 1 := by
  rw [sum_shift (t := t), ← h.μ.sum]
  simp only [mass_eq, ← mul_sum]
  refine sum_le_sum fun l _ => mul_le_of_le_one_right (h.μ.nonneg _) ?_
  rw [← h.P.sum]
  exact sum_le_sum fun y _ => mul_le_of_le_one_right (h.P.nonneg _) (h.ker1 l y)

/-- **List rejection, pointwise bound** (any u ≥ 0) -/
theorem mass_le (h : t.OK) (l a z) : t.mass (l, a, z) ≤ t.μ l * t.T l a z / t.M := by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + t.v l a := ⟨z - t.v l a, by simp⟩
  rw [mass_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (sub_nonneg.mp ?_) (h.μ.nonneg l)
  rw [h.gap]
  exact add_nonneg (div_nonneg (le_max_right _ _) h.M.le) (mul_nonneg (mul_nonneg (h.P.nonneg _) (h.acc0 _ _ _))
    (sub_nonneg.mpr (pick_le (h.u l y) h.M a)))

/-- **List rejection, equality off overflow** -/
theorem mass_exact (h : t.OK) (l a y) (hc : t.Covers l y a) (hfit : ∑ a, t.u l y a ≤ t.M) :
    t.mass (l, a, y + t.v l a) = t.μ l * t.T l a (y + t.v l a) / t.M := by
  have := h.gap l y a
  rw [pick_eq (h.u l y) hfit, max_eq_right (sub_nonpos.mpr hc)] at this
  rw [mass_eq, mul_div_assoc]; congr 1; simp at this; linarith

noncomputable def lost (t : Trial Λ N L) : ℝ :=
  ∑ x : Λ × Fin L × N, (t.μ x.1 * t.T x.1 x.2.1 x.2.2 / t.M - t.mass x)

/-- **List rejection, lost mass** ≤ (δ + δ0) L / M' -/
theorem lost_le (h : t.OK) : t.lost ≤ (t.δ + t.δ0) * L / t.M := by
  have hL : (L : ℝ) ≠ 0 := by have := h.L; positivity
  rw [lost, sum_shift (t := t), δ, δ0, ← add_div, div_mul_cancel₀ _ hL, ← sum_add_distrib, sum_div]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_add_distrib, sum_div]
  refine sum_le_sum fun y _ => ?_
  simp only [mass_eq, mul_div_assoc, ← mul_sub, h.gap, ← mul_sum]
  rw [mul_assoc, ← mul_add, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (h.μ.nonneg l)
  rw [add_div, mul_div_assoc, ← sum_gap h.M, sum_add_distrib, sum_div, mul_sum, add_comm]
  refine add_le_add (sum_le_sum fun a _ => ?_) le_rfl
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (h.P.nonneg _) (min_le_left _ _))
    (sub_nonneg.mpr (pick_le (h.u l y) h.M a))

/-- with covering bounds: lost mass ≤ delta L / M' -/
theorem lost_le' (h : t.OK) (hc : ∀ l y a, t.Covers l y a) : t.lost ≤ t.δ * L / t.M := by
  simpa [δ0_eq_zero hc] using lost_le h

/-- with exact bounds (u = ratio, supports fit) the lost mass equals delta L / M' -/
theorem lost_eq (h : t.OK) (hc : ∀ l y a, t.T l a (y + t.v l a) = t.P y * t.u l y a) :
    t.lost = t.δ * L / t.M := by
  have hL : (L : ℝ) ≠ 0 := by have := h.L; positivity
  rw [lost, sum_shift (t := t), δ, div_mul_cancel₀ _ hL, sum_div]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [mass_eq, mul_div_assoc, ← mul_sub, h.gap, ← mul_sum]
  rw [mul_assoc, ← sum_gap h.M, mul_sum _ _ (t.P y)]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [ratio, hc, sub_self, max_self, zero_div, zero_add]
  by_cases h1 : t.P y = 0
  · simp [h1]
  by_cases h2 : t.u l y a = 0
  · have a1 := pick_le (h.u l y) h.M a
    have a2 := pick_nonneg (h.u l y) h.M a
    rw [h2, zero_div] at a1
    simp [h2, le_antisymm a1 a2]
  rw [mul_div_cancel_left₀ _ h1, div_self h2]; simp

theorem OK.δ_nonneg (h : t.OK) : 0 ≤ t.δ + t.δ0 :=
  add_nonneg (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg (h.μ.nonneg _) (h.P.nonneg _)) (le_max_right _ _)) (by positivity))
   (div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h.μ.nonneg _)
    (sum_nonneg fun _ _ => le_max_right _ _)) (by positivity))

/-! ### with a further retry test ok(list, a, z) in [0,1] (norm bound, code overflow); ok = 1 allowed -/
variable {ok : Λ × Fin L × N → ℝ}

theorem scaled_le (h : t.OK) (x) : t.M / L * t.mass x ≤ ideal t.μ t.T x := by
  have hL : (0 : ℝ) < L := by have := h.L; positivity
  have hM := h.M
  refine (mul_le_mul_of_nonneg_left (mass_le h x.1 x.2.1 x.2.2) (by positivity)).trans (le_of_eq ?_)
  unfold ideal; field_simp

theorem scaled_lost (h : t.OK) (h1 : ∀ x, ok x ≤ 1) :
    ∑ x, (ideal t.μ t.T x * ok x - t.M / L * (t.mass x * ok x)) ≤ t.δ + t.δ0 := by
  have hL : (0 : ℝ) < L := by have := h.L; positivity
  have hM := h.M
  calc _ ≤ ∑ x, (ideal t.μ t.T x - t.M / L * t.mass x) := sum_le_sum fun x _ => by
        rw [← mul_assoc, ← sub_mul]
        exact mul_le_of_le_one_right (sub_nonneg.mpr (scaled_le h x)) (h1 x)
    _ = t.M / L * t.lost := by
        rw [lost, mul_sum]; refine sum_congr rfl fun x _ => ?_
        unfold ideal; field_simp
    _ ≤ t.M / L * ((t.δ + t.δ0) * L / t.M) := mul_le_mul_of_nonneg_left (lost_le h) (by positivity)
    _ = _ := by field_simp

/-- law of the released (list, a, z) -/
noncomputable def accLaw (t : Trial Λ N L) (ok : Λ × Fin L × N → ℝ) (x : Λ × Fin L × N) : ℝ :=
  t.mass x * ok x / ∑ x, t.mass x * ok x
/-- p_B: ideal mass passing the test -/
noncomputable def pOk (μ : Λ → ℝ) (T : Λ → Fin L → N → ℝ) (ok : Λ × Fin L × N → ℝ) : ℝ :=
  ∑ x, ideal μ T x * ok x

theorem ideal_sum (hμ : IsLaw t.μ) (hL : 0 < L) (hT : ∀ l a, ∑ z, t.T l a z = 1) :
    pOk t.μ t.T (fun _ => 1) = 1 := by
  have hL : (L : ℝ) ≠ 0 := by positivity
  simp only [pOk, ideal, mul_one, Fintype.sum_prod_type, ← mul_sum, hT]
  simp [hL, hμ.sum]

/-- success probability of a trial lies in [(p_B - delta)/Mr, p_B/Mr] -/
theorem pacc_bounds (h : t.OK) (h0 : ∀ x, 0 ≤ ok x) (h1 : ∀ x, ok x ≤ 1) :
    pOk t.μ t.T ok - (t.δ + t.δ0) ≤ t.M / L * ∑ x, t.mass x * ok x ∧
    t.M / L * ∑ x, t.mass x * ok x ≤ pOk t.μ t.T ok := by
  have := scaled_lost h h1
  rw [sum_sub_distrib, ← mul_sum] at this
  refine ⟨by unfold pOk; linarith, ?_⟩
  rw [mul_sum]
  exact sum_le_sum fun x _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaled_le h x) (h0 x)

/-- **accepted law**: TV to (list law x uniform index x target | ok) ≤ delta / p_B -/
theorem tv_accLaw (h : t.OK) (h0 : ∀ x, 0 ≤ ok x) (h1 : ∀ x, ok x ≤ 1) (hp : 0 < pOk t.μ t.T ok) :
    tv (t.accLaw ok) (fun x => ideal t.μ t.T x * ok x / pOk t.μ t.T ok) ≤ (t.δ + t.δ0) / pOk t.μ t.T ok := by
  have hk : 0 < t.M / L := by have := h.L; have := h.M; positivity
  have := tv_normalise (fun x => t.M / L * (t.mass x * ok x)) (fun x => ideal t.μ t.T x * ok x)
    (fun x => mul_nonneg hk.le (mul_nonneg (h.mass0 x) (h0 x))) hp
  simp only [← mul_sum, mul_div_mul_left _ _ hk.ne'] at this
  refine this.trans (div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) (scaled_lost h h1)) hp.le)
  refine sum_congr rfl fun x _ => ?_
  rw [abs_sub_comm, abs_of_nonneg]
  rw [← mul_assoc, ← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (scaled_le h x)) (h0 x)

/-- no retry test, targets of mass 1, true upper bounds: TV ≤ delta -/
theorem tv_accLaw_plain (h : t.OK) (hc : ∀ l y a, t.Covers l y a) (hT : ∀ l a, ∑ z, t.T l a z = 1) :
    tv (t.accLaw fun _ => 1) (ideal t.μ t.T) ≤ t.δ := by
  have e := ideal_sum h.μ h.L hT
  simpa [e, δ0_eq_zero hc] using tv_accLaw (ok := fun _ => 1) h (fun _ => zero_le_one) (fun _ => le_rfl)
    (by rw [e]; exact one_pos)

/-- two secrets (any shifts, proposals, bounds, constants) with the same list law and target -/
theorem tv_two {t' : Trial Λ N L} (h : t.OK) (h' : t'.OK) (eμ : t'.μ = t.μ) (eT : t'.T = t.T)
    (h0 : ∀ x, 0 ≤ ok x) (h1 : ∀ x, ok x ≤ 1) (hp : 0 < pOk t.μ t.T ok) :
    tv (t.accLaw ok) (t'.accLaw ok) ≤ (t.δ + t.δ0 + (t'.δ + t'.δ0)) / pOk t.μ t.T ok := by
  have a := tv_accLaw h h0 h1 hp
  have b := tv_accLaw h' h0 h1 (by rwa [eμ, eT])
  rw [eμ, eT] at b
  rw [add_div]
  refine (tv_triangle _ _ _).trans (add_le_add a (le_trans (le_of_eq ?_) b))
  simp only [tv, abs_sub_comm]

/-- accepted ≤ ideal / (p_B - delta), pointwise -/
theorem accLaw_le (h : t.OK) (h0 : ∀ x, 0 ≤ ok x) (h1 : ∀ x, ok x ≤ 1)
    (hp : t.δ + t.δ0 < pOk t.μ t.T ok) (x) :
    t.accLaw ok x ≤ ideal t.μ t.T x * ok x / (pOk t.μ t.T ok - (t.δ + t.δ0)) := by
  have hk : 0 < t.M / L := by have := h.L; have := h.M; positivity
  have b : t.M / L * (t.mass x * ok x) ≤ ideal t.μ t.T x * ok x := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaled_le h x) (h0 x)
  rw [accLaw, ← mul_div_mul_left _ _ hk.ne']
  exact div_le_div₀ ((mul_nonneg hk.le (mul_nonneg (h.mass0 x) (h0 x))).trans b) b (by linarith)
    (pacc_bounds h h0 h1).1
end Trial

/-! ### the capped loop, with the trial count and the failure symbol visible -/
section Loop
variable {X : Type*} [Fintype X]

/-- E φ(number of failed trials, output) for at most n independent trials with success weights m -/
def loop (m : X → ℝ) : ℕ → (ℕ → Option X → ℝ) → ℝ
  | 0, φ => φ 0 none
  | n + 1, φ => ∑ x, m x * φ 0 (some x) + (1 - ∑ x, m x) * loop m n (fun k => φ (k + 1))

/-- output law of the capped loop: m / |m| w.p. 1 - (1-p)^n, else failure -/
theorem loop_out (m : X → ℝ) (hp : ∑ x, m x ≠ 0) (n : ℕ) (ψ : Option X → ℝ) :
    loop m n (fun _ => ψ) = (1 - (1 - ∑ x, m x) ^ n) * ∑ x, m x / (∑ x, m x) * ψ (some x)
      + (1 - ∑ x, m x) ^ n * ψ none := by
  have e : ∑ x, m x * ψ (some x) = (∑ x, m x) * ∑ x, m x / (∑ x, m x) * ψ (some x) := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by field_simp
  induction n with
  | zero => simp [loop]
  | succ n ih => rw [loop, ih, e]; ring

theorem loop_mem {m : X → ℝ} (h0 : ∀ x, 0 ≤ m x) (h1 : ∑ x, m x ≤ 1) (n : ℕ) (φ : ℕ → Option X → ℝ) (c : ℝ) :
    ((∀ k o, 0 ≤ φ k o) → 0 ≤ loop m n φ) ∧ ((∀ k o, φ k o ≤ c) → loop m n φ ≤ c) := by
  induction n generalizing φ with
  | zero => exact ⟨fun h => h _ _, fun h => h _ _⟩
  | succ n ih =>
    refine ⟨fun h => add_nonneg (sum_nonneg fun x _ => mul_nonneg (h0 x) (h _ _))
      (mul_nonneg (by linarith) ((ih _).1 fun _ _ => h _ _)), fun h => ?_⟩
    have a : ∑ x, m x * φ 0 (some x) ≤ (∑ x, m x) * c := by
      rw [sum_mul]; exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _ _) (h0 x)
    have b := mul_le_mul_of_nonneg_left ((ih fun k => φ (k + 1)).2 fun _ _ => h _ _)
      (show 0 ≤ 1 - ∑ x, m x by linarith)
    rw [loop]; linarith

theorem loop_tv {m w : X → ℝ} (h0 : ∀ x, 0 ≤ m x) (hmw : ∀ x, m x ≤ w x) (h1 : ∑ x, w x ≤ 1)
    (hp : 0 < ∑ x, w x) (n : ℕ) (φ : ℕ → Option X → ℝ) (hφ : ∀ k o, 0 ≤ φ k o ∧ φ k o ≤ 1) :
    |loop m n φ - loop w n φ| ≤ (∑ x, (w x - m x)) / ∑ x, w x := by
  have e0 : 0 ≤ ∑ x, (w x - m x) := sum_nonneg fun x _ => sub_nonneg.mpr (hmw x)
  have m1 : ∑ x, m x ≤ 1 := (sum_le_sum fun x _ => hmw x).trans h1
  induction n generalizing φ with
  | zero => simp only [loop, sub_self, abs_zero]; positivity
  | succ n ih =>
    have i := abs_le.mp (ih (fun k => φ (k + 1)) fun _ _ => hφ _ _)
    have v := loop_mem h0 m1 n (fun k => φ (k + 1)) 1
    have v0 := v.1 fun _ _ => (hφ _ _).1
    have v1 := v.2 fun _ _ => (hφ _ _).2
    have a0 : 0 ≤ ∑ x, (w x - m x) * φ 0 (some x) :=
      sum_nonneg fun x _ => mul_nonneg (sub_nonneg.mpr (hmw x)) (hφ _ _).1
    have a1 : ∑ x, (w x - m x) * φ 0 (some x) ≤ ∑ x, (w x - m x) :=
      sum_le_sum fun x _ => mul_le_of_le_one_right (sub_nonneg.mpr (hmw x)) (hφ _ _).2
    have d : (∑ x, w x) * ((∑ x, (w x - m x)) / ∑ x, w x) = ∑ x, (w x - m x) := by field_simp
    simp only [sub_mul, sum_sub_distrib] at *
    simp only [loop]
    generalize (∑ x, w x - ∑ x, m x) / ∑ x, w x = D at *
    have b0 := mul_le_mul_of_nonneg_left i.1 (sub_nonneg.mpr h1)
    have b1 := mul_le_mul_of_nonneg_left i.2 (sub_nonneg.mpr h1)
    have c0 := mul_nonneg e0 v0
    have c1 := mul_le_mul_of_nonneg_left v1 e0
    rw [abs_le]; constructor <;> nlinarith

theorem loop_mul {m w : X → ℝ} {l c : ℝ} (h0 : ∀ x, 0 ≤ m x) (hmw : ∀ x, m x ≤ l * w x)
    (hs : ∑ x, w x ≤ ∑ x, m x) (h1 : ∑ x, m x ≤ 1) (hl : 1 ≤ l) (n : ℕ) (φ ψ : ℕ → Option X → ℝ)
    (hφ : ∀ k o, 0 ≤ φ k o) (hψ : ∀ k o, φ k o ≤ c * ψ k o) : loop m n φ ≤ l * c * loop w n ψ := by
  induction n generalizing φ ψ with
  | zero =>
    simp only [loop, mul_assoc]
    exact (hψ _ _).trans (le_mul_of_one_le_left ((hφ _ _).trans (hψ _ _)) hl)
  | succ n ih =>
    have i := ih (fun k => φ (k + 1)) (fun k => ψ (k + 1)) (fun _ _ => hφ _ _) fun _ _ => hψ _ _
    have v0 := (loop_mem h0 h1 n (fun k => φ (k + 1)) 1).1 fun _ _ => hφ _ _
    rw [loop, loop, mul_add, mul_sum]
    refine add_le_add (sum_le_sum fun x _ => ?_) ?_
    · exact (mul_le_mul (hmw x) (hψ _ _) (hφ _ _) ((h0 x).trans (hmw x))).trans (le_of_eq (by ring))
    · exact (mul_le_mul (show 1 - ∑ x, m x ≤ 1 - ∑ x, w x by linarith) i v0 (by linarith)).trans
        (le_of_eq (by ring))

/-- q adaptive signing loops. The state holds everything else (adversary coins, oracle table, log);
it picks the request, and step may use the trial count, the output or failure, and program tables. -/
def game {σ : Type*} (m : σ → X → ℝ) (n : ℕ) (step : σ → ℕ → Option X → σ) (win : σ → ℝ) : ℕ → σ → ℝ
  | 0, s => win s
  | q + 1, s => loop (m s) n fun k o => game m n step win q (step s k o)

theorem game_mul {σ : Type*} {m w : σ → X → ℝ} {l : ℝ} (h0 : ∀ s x, 0 ≤ m s x) (hmw : ∀ s x, m s x ≤ l * w s x)
    (hs : ∀ s, ∑ x, w s x ≤ ∑ x, m s x) (h1 : ∀ s, ∑ x, m s x ≤ 1) (hl : 1 ≤ l) (n : ℕ)
    (step : σ → ℕ → Option X → σ) (win : σ → ℝ) (hw : ∀ s, 0 ≤ win s) (q : ℕ) (s : σ) :
    0 ≤ game m n step win q s ∧ game m n step win q s ≤ l ^ q * game w n step win q s := by
  induction q generalizing s with
  | zero => simp [game, hw]
  | succ q ih =>
    refine ⟨(loop_mem (h0 s) (h1 s) n _ 1).1 fun _ _ => (ih _).1, ?_⟩
    rw [pow_succ']
    exact loop_mul (h0 s) (hmw s) (hs s) (h1 s) hl n _ _ (fun _ _ => (ih _).1) fun _ _ => (ih _).2
end Loop

namespace Trial
variable {Λ N : Type*} [Fintype Λ] [Fintype N] [DecidableEq N] [AddCommGroup N]

/-- capped loop, (trial count, output or failure) jointly: within delta / p_B of the secret-free loop -/
theorem loop_tv_list {t : Trial Λ N L} {ok : Λ × Fin L × N → ℝ} (h : t.OK) (h0 : ∀ x, 0 ≤ ok x)
    (h1 : ∀ x, ok x ≤ 1) (hp : 0 < pOk t.μ t.T ok) (hM : pOk t.μ t.T ok ≤ t.M / L) (n : ℕ)
    (φ : ℕ → Option (Λ × Fin L × N) → ℝ) (hφ : ∀ k o, 0 ≤ φ k o ∧ φ k o ≤ 1) :
    |loop (fun x => t.mass x * ok x) n φ - loop (fun x => ideal t.μ t.T x * ok x / (t.M / L)) n φ|
      ≤ (t.δ + t.δ0) / pOk t.μ t.T ok := by
  have hk : 0 < t.M / L := hp.trans_le hM
  have e : ∑ x, ideal t.μ t.T x * ok x / (t.M / L) = pOk t.μ t.T ok / (t.M / L) := by rw [← sum_div]; rfl
  refine (loop_tv (fun x => mul_nonneg (h.mass0 x) (h0 x)) (fun x => ?_) (by rwa [e, div_le_one hk])
    (by rw [e]; positivity) n φ hφ).trans ?_
  · rw [le_div_iff₀' hk, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (scaled_le h x) (h0 x)
  · have := (pacc_bounds h h0 h1).1
    rw [sum_sub_distrib, e, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hk.ne']
    gcongr; linarith

/-- **(1 - δ/pmin)^(-q).** In every state the signer's trial has δ + δ0 ≤ d and
p_B ≥ p > d. The simulator's trial succeeds w.p. p0 = (1 - d/p)/Mr, draws from the ideal law and applies ok. -/
theorem sim_mul {σ : Type*} (t : σ → Trial Λ N L) (ok : σ → Λ × Fin L × N → ℝ) (d p : ℝ)
    (h : ∀ s, (t s).OK) (h0 : ∀ s x, 0 ≤ ok s x) (h1 : ∀ s x, ok s x ≤ 1)
    (hd : ∀ s, (t s).δ + (t s).δ0 ≤ d) (hp : ∀ s, p ≤ pOk (t s).μ (t s).T (ok s)) (hdp : d < p)
    (n : ℕ) (step : σ → ℕ → Option (Λ × Fin L × N) → σ) (win : σ → ℝ) (hw : ∀ s, 0 ≤ win s) (q : ℕ) (s : σ) :
    game (fun s x => (t s).mass x * ok s x) n step win q s ≤ ((1 - d / p)⁻¹) ^ q *
      game (fun s x => (1 - d / p) / ((t s).M / L) * (ideal (t s).μ (t s).T x * ok s x)) n step win q s := by
  have d0 : 0 ≤ d := (h s).δ_nonneg.trans (hd s)
  have p0 : 0 < p := d0.trans_lt hdp
  have e0 : 0 < 1 - d / p := by rw [sub_pos, div_lt_one p0]; exact hdp
  have e1 : 0 ≤ d / p := by positivity
  have hk : ∀ s, 0 < (t s).M / L := fun s => by have := (h s).L; have := (h s).M; positivity
  refine (game_mul (fun s x => mul_nonneg ((h s).mass0 x) (h0 s x)) (fun s x => ?_) (fun s => ?_) (fun s => ?_)
    ((one_le_inv₀ e0).mpr (by linarith)) n step win hw q s).2
  · rw [← mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ e0.ne', one_div, le_inv_mul_iff₀ (hk s), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (scaled_le (h s) x) (h0 s x)
  · rw [← mul_sum, div_mul_eq_mul_div, div_le_iff₀' (hk s)]
    refine le_trans ?_ (pacc_bounds (h s) (h0 s) (h1 s)).1
    have := mul_le_mul_of_nonneg_left (hp s) e1
    rw [div_mul_cancel₀ _ p0.ne'] at this
    have := hd s
    unfold pOk at *; nlinarith
  · exact (sum_le_sum fun x _ => mul_le_of_le_one_right ((h s).mass0 x) (h1 s x)).trans (h s).mass1

/-- no retry test, targets of mass 1: factor (1 - delta)^(-q), p0 = (1 - delta)/Mr -/
theorem sim_mul_plain {σ : Type*} (t : σ → Trial Λ N L) (d : ℝ) (h : ∀ s, (t s).OK)
    (hc : ∀ s l y a, (t s).Covers l y a) (hT : ∀ s l a, ∑ z, (t s).T l a z = 1)
    (hd : ∀ s, (t s).δ ≤ d) (hd1 : d < 1)
    (n : ℕ) (step : σ → ℕ → Option (Λ × Fin L × N) → σ) (win : σ → ℝ) (hw : ∀ s, 0 ≤ win s) (q : ℕ) (s : σ) :
    game (fun s => (t s).mass) n step win q s ≤ ((1 - d)⁻¹) ^ q *
      game (fun s x => (1 - d) / ((t s).M / L) * ideal (t s).μ (t s).T x) n step win q s := by
  simpa using sim_mul t (fun _ _ => 1) d 1 h (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun s => by rw [δ0_eq_zero (hc s), add_zero]; exact hd s)
    (fun s => (ideal_sum (h s).μ (h s).L (hT s)).ge) hd1 n step win hw q s
end Trial

end ListRejectionSig.ListSignerMasking
#print axioms ListRejectionSig.ListSignerMasking.pick_count
#print axioms ListRejectionSig.ListSignerMasking.Trial.covers_iff
#print axioms ListRejectionSig.ListSignerMasking.Trial.mass_le
#print axioms ListRejectionSig.ListSignerMasking.Trial.mass_exact
#print axioms ListRejectionSig.ListSignerMasking.Trial.lost_le
#print axioms ListRejectionSig.ListSignerMasking.Trial.lost_le'
#print axioms ListRejectionSig.ListSignerMasking.Trial.lost_eq
#print axioms ListRejectionSig.ListSignerMasking.Trial.pacc_bounds
#print axioms ListRejectionSig.ListSignerMasking.Trial.tv_accLaw
#print axioms ListRejectionSig.ListSignerMasking.Trial.tv_accLaw_plain
#print axioms ListRejectionSig.ListSignerMasking.Trial.tv_two
#print axioms ListRejectionSig.ListSignerMasking.Trial.accLaw_le
#print axioms ListRejectionSig.ListSignerMasking.loop_out
#print axioms ListRejectionSig.ListSignerMasking.Trial.loop_tv_list
#print axioms ListRejectionSig.ListSignerMasking.Trial.sim_mul
#print axioms ListRejectionSig.ListSignerMasking.Trial.sim_mul_plain
