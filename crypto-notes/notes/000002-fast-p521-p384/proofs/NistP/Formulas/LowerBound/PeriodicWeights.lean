import NistP.Formulas.LowerBound.PeriodicGrowth

/-!
# Periodic programs with four values: the weights

With four values a period every step doubles the energy exactly. This forces the weights `a, b, 2 a, 2 b, …`, and values
next to each other in weight have no common zero.
-/
namespace NistP.LowerBound

open Function

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {σ : F →ₐ[k] F} {ι : Type*}

namespace Run.Sorted
variable {R : Run σ ι} {E : Places σ} [Fintype ι] (Z : R.Sorted)

/-- The envelope before step `c`, moved so that its first corner is at zero. -/
noncomputable def g (E : Places σ) (c : ℕ) (Q : E.P) (x : ℝ) : ℝ := R.env E (Z.S c) Q (Z.μ E Q + x)

theorem g_succ (c : ℕ) (Q : E.P) (x : ℝ) :
    Z.g E (c + 1) Q x = max (Z.g E c Q x) (Z.W c * x - Z.O E (Z.u c) Q) := by
  rw [g, env_succ, g, O, W]
  congr 1; ring

/-- Some value of the top weight has no zero at `Q`. -/
def Flat (E : Places σ) (c : ℕ) (Q : E.P) : Prop := ∀ x, Z.g E (c + 1) Q x = Z.W c * max x 0

/-- The envelope has one corner beside the first. -/
def Bent (E : Places σ) (c : ℕ) (τ : ℝ) (Q : E.P) : Prop :=
  0 < τ ∧ τ < Z.W c ∧ 0 < Z.O E (Z.u c) Q ∧
    ∀ x, Z.g E (c + 1) Q x = max (τ * max x 0) (Z.W c * x - Z.O E (Z.u c) Q)

theorem W_pos (c : ℕ) : (0 : ℝ) < Z.W c := by exact_mod_cast R.wt_pos _

theorem flat_of_zero {c : ℕ} {Q : E.P} (h : Z.O E (Z.u c) Q = 0) : Z.Flat E c Q := fun x => by
  have p := Z.W_pos c
  refine le_antisymm ((R.env_le E).2 ⟨by positivity, fun j hj => ?_⟩) ?_
  · have a : (R.wt j : ℝ) ≤ Z.W c := by exact_mod_cast Z.sup_S c ▸ Finset.le_sup (f := R.wt) hj
    have b := Z.O_nonneg E j Q
    have d := mul_le_mul_of_nonneg_left (le_max_left x 0) (Nat.cast_nonneg (α := ℝ) (R.wt j))
    have e := mul_le_mul_of_nonneg_right a (le_max_right x 0)
    rw [O] at b
    linarith
  · rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, mul_zero]; exact R.env_nonneg E ..
    · rw [max_eq_left hx, g_succ, h, sub_zero]; exact le_max_right ..

theorem Flat.of_eq {c : ℕ} {Q : E.P} (h : Z.Flat E c Q) (e : Z.W (c + 1) = Z.W c) : Z.Flat E (c + 1) Q := fun x => by
  rw [g_succ, h, e]
  exact max_eq_left (by
    linarith [Z.O_nonneg E (Z.u (c + 1)) Q, mul_le_mul_of_nonneg_left (le_max_left x 0) (Z.W_pos c).le])

theorem u_add_mul (c m : ℕ) : Z.u (c + Fintype.card ι * m) = sh^[m] (Z.u c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [mul_add, mul_one, ← add_assoc, Z.u_add, ih, iterate_succ_apply']

theorem exists_iterate_eq (j : ι × ℕ) {m : ℕ} (h : Z.t ≤ m) : ∃ c, Z.u c = sh^[m] j :=
  (Z.early_or _).resolve_left (by
    rw [wt_iterate]
    have := Nat.lt_pow_self (n := m) R.two_le
    nlinarith [R.wt_pos j])

variable (hm : ∃ j l Q, R.wt l * R.o E j Q ≠ R.wt j * R.o E l Q) (hn : Fintype.card ι = 4)
include Z hm hn

theorem D_eq : R.D = 4 := by
  have := Z.four_mul_le hm
  have := Z.four_le hm
  rw [hn] at *
  omega

theorem tight (c : ℕ) :
    (∀ Q, ∀ s ∈ (R.fam E (Z.S c)).M Q, R.env E (Z.S (c + 1)) Q s = 2 * R.env E (Z.S c) Q s) ∧
      (0 < (R.fam E (Z.S c)).mass → Z.W c = 2 * (Z.S c).sup R.wt) := by
  have : Nonempty E.P := let ⟨_, _, Q, _⟩ := hm; ⟨Q⟩
  have a := R.energy_sh E (Z.S_nonempty c) fun j => Z.sh_mem
  have b := Z.energy_add_le (E := E) (c + 1) 3
  rw [Z.D_eq hm hn, hn] at a
  refine (Z.step E c).2 ?_
  norm_num at a b
  linarith

theorem O_iterate (m : ℕ) (j : ι × ℕ) (Q : E.P) : Z.O E (sh^[m] j) Q = Z.O E j (E.dbl^[m] Q) := by
  induction m generalizing Q with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', Z.O_sh (Z.D_eq hm hn), ih, iterate_succ_apply]

theorem O_add (c m : ℕ) (Q : E.P) : Z.O E (Z.u (c + 4 * m)) Q = Z.O E (Z.u c) (E.dbl^[m] Q) := by
  rw [← Z.O_iterate hm hn, ← u_add_mul, hn]

theorem W_add_mul (c m : ℕ) : Z.W (c + 4 * m) = 4 ^ m * Z.W c := by
  rw [W, ← hn, u_add_mul, wt_iterate, Z.D_eq hm hn, hn, W]

theorem exists_zero_lt (Q : E.P) : ∃ i < 4 * Z.t, Z.O E (Z.u i) Q = 0 := by
  obtain ⟨j, hj, e⟩ := Z.exists_O_eq_zero E (E.dbl^[Z.t] Q)
  obtain ⟨i, hi⟩ := Z.exists_iterate_eq j le_rfl
  refine ⟨i, Z.W_mono.reflect_lt ?_, by rw [hi, Z.O_iterate hm hn, e]⟩
  have lt : R.wt j < Z.W 0 := ((Z.mem_S.1 hj).resolve_right (by simp)).trans_le (Z.le_wt 0)
  have := Z.W_add_mul hm hn 0 Z.t
  rw [zero_add] at this
  rw [this, W, hi, wt_iterate, Z.D_eq hm hn]
  exact Nat.mul_lt_mul_of_pos_left lt (by positivity)

theorem Bent.step {c : ℕ} {τ : ℝ} {Q : E.P} (h : Z.Bent E c τ Q) :
    (Z.O E (Z.u (c + 1)) Q = 0 ↔ Z.W (c + 1) = 2 * τ) ∧ 2 * τ ≤ Z.W (c + 1) ∧
      (0 < Z.O E (Z.u (c + 1)) Q → Z.Bent E (c + 1) τ Q) := by
  obtain ⟨h0, hτ, hO, hg⟩ := h
  obtain ⟨s, hs, e⟩ : ∃ s, 0 < s ∧ Z.O E (Z.u c) Q = (Z.W c - τ) * s :=
    ⟨Z.O E (Z.u c) Q / (Z.W c - τ), div_pos hO (by linarith), (mul_div_cancel₀ _ (by linarith)).symm⟩
  have gs : Z.g E (c + 1) Q s = τ * s := by rw [hg, max_eq_left hs.le, max_eq_left (by linarith)]
  have mem : Z.μ E Q + s ∈ (R.fam E (Z.S (c + 1))).M Q := mem_iff_corner.2 fun δ hδ => by
    have a := hg (s + δ)
    have b := hg (s - δ)
    have a' := le_max_right (τ * max (s + δ) 0) (Z.W c * (s + δ) - Z.O E (Z.u c) Q)
    have b' := le_max_left (τ * max (s - δ) 0) (Z.W c * (s - δ) - Z.O E (Z.u c) Q)
    have b'' := mul_le_mul_of_nonneg_left (le_max_left (s - δ) 0) h0.le
    simp only [rep_fam, add_assoc, add_sub_assoc]
    unfold g at a b gs
    nlinarith
  have t := (Z.tight hm hn (c + 1)).1 Q _ mem
  change Z.g E (c + 1 + 1) Q s = 2 * Z.g E (c + 1) Q s at t
  rw [g_succ, gs] at t
  have p := mul_pos h0 hs
  have t' : Z.O E (Z.u (c + 1)) Q = (Z.W (c + 1) - 2 * τ) * s := by
    rcases max_cases (τ * s) (Z.W (c + 1) * s - Z.O E (Z.u (c + 1)) Q) with m | m <;> linarith [m.1]
  have up : (Z.W c : ℝ) ≤ Z.W (c + 1) := by exact_mod_cast Z.W_mono c.le_succ
  refine ⟨by rw [t', mul_eq_zero, or_iff_left hs.ne', sub_eq_zero],
    by nlinarith [Z.O_nonneg E (Z.u (c + 1)) Q], fun hO' => ⟨h0, by linarith, hO', fun x => ?_⟩⟩
  rw [g_succ, hg, max_assoc]
  refine le_antisymm (max_le (le_max_left ..) (max_le ?_ (le_max_right ..))) (max_le_max le_rfl (le_max_right ..))
  rcases le_total x s with hx | hx
  · exact le_max_of_le_left (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left x 0) h0.le])
  · exact le_max_of_le_right (by nlinarith)

theorem Bent.next {c : ℕ} {τ : ℝ} {Q : E.P} (h : Z.Bent E c τ Q) :
    Z.O E (Z.u (c + 1)) Q = 0 ∧ Z.W (c + 1) = 2 * τ := by
  obtain ⟨e, le, nx⟩ := Bent.step Z hm hn h
  by_contra hne
  have hO : Z.O E (Z.u (c + 1)) Q ≠ 0 := fun h0 => hne ⟨h0, e.1 h0⟩
  have lt : 2 * τ < Z.W (c + 1) := lt_of_le_of_ne le fun h0 => hO (e.2 h0.symm)
  have all : ∀ m, Z.Bent E (c + 1 + m) τ Q := fun m => by
    induction m with
    | zero => exact nx (lt_of_le_of_ne (Z.O_nonneg E _ Q) hO.symm)
    | succ m ih =>
      obtain ⟨e', -, nx'⟩ := Bent.step Z hm hn ih
      have up : (Z.W (c + 1) : ℝ) ≤ Z.W (c + 1 + m + 1) := by exact_mod_cast Z.W_mono (by omega)
      exact nx' (lt_of_le_of_ne (Z.O_nonneg E _ Q) fun h0 => by linarith [e'.1 h0.symm])
  obtain ⟨i, -, hi⟩ := Z.exists_zero_lt hm hn (E.dbl^[c + 1] Q)
  rw [← Z.O_add hm hn] at hi
  have := (all (i + 3 * (c + 1))).2.2.1
  rw [show c + 1 + (i + 3 * (c + 1)) = i + 4 * (c + 1) by ring, hi] at this
  exact lt_irrefl _ this

theorem Flat.next {c : ℕ} {Q : E.P} (h : Z.Flat E c Q) (lt : Z.W c < Z.W (c + 1))
    (hO : 0 < Z.O E (Z.u (c + 1)) Q) : Z.O E (Z.u (c + 2)) Q = 0 ∧ Z.W (c + 2) = 2 * Z.W c := by
  have := Bent.next Z hm hn (c := c + 1) (τ := Z.W c) (Q := Q)
    ⟨Z.W_pos c, by exact_mod_cast lt, hO, fun x => by rw [g_succ, h]⟩
  exact ⟨this.1, by exact_mod_cast this.2⟩

theorem flat_or (Q : E.P) {c : ℕ} (hc : 4 * Z.t ≤ c) : Z.Flat E c Q ∨ Z.O E (Z.u (c + 1)) Q = 0 := by
  obtain ⟨i, hi, h0⟩ := Z.exists_zero_lt hm hn Q
  have le : i ≤ c := by omega
  clear hc
  induction le with
  | refl => exact .inl (Z.flat_of_zero h0)
  | @step c _ ih =>
    rcases ih with h | h
    swap
    · exact .inl (Z.flat_of_zero h)
    rcases (Z.W_mono c.le_succ).eq_or_lt with e | lt
    · exact .inl (Flat.of_eq Z h e.symm)
    rcases (Z.O_nonneg E (Z.u (c + 1)) Q).eq_or_lt with e | p
    · exact .inl (Z.flat_of_zero e.symm)
    · exact .inr (Flat.next Z hm hn h lt p).1

/-- After a rise of the weight, a zero of the new value is no zero of the next one. -/
theorem of_lt {c : ℕ} (lt : Z.W c < Z.W (c + 1)) {Q : E.P} (hO : 0 < Z.O E (Z.u (c + 1)) Q) :
    Z.O E (Z.u (c + 2)) Q = 0 ∧ Z.W (c + 2) = 2 * Z.W c := by
  obtain ⟨Q', rfl⟩ := (surjective_of_fiber E.card_fiber).iterate Z.t Q
  have w := Z.W_add_mul hm hn
  have e₁ : c + 4 * Z.t + 1 = c + 1 + 4 * Z.t := by ring
  have e₂ : c + 4 * Z.t + 2 = c + 2 + 4 * Z.t := by ring
  rw [← Z.O_add hm hn, ← e₁] at hO
  have fl := (Z.flat_or hm hn Q' (c := c + 4 * Z.t) (by omega)).resolve_right hO.ne'
  have := Flat.next Z hm hn fl (by rw [e₁, w, w]; exact Nat.mul_lt_mul_of_pos_left lt (by positivity)) hO
  rw [e₂, Z.O_add hm hn, w, w, mul_left_comm] at this
  exact ⟨this.1, Nat.eq_of_mul_eq_mul_left (by positivity) this.2⟩

/-- Two values of one weight have different zeros, and the next weight is twice as large. -/
theorem of_eq {c : ℕ} (e : Z.W (c + 1) = Z.W c) :
    (∃ Q, R.o E (Z.u c) Q ≠ R.o E (Z.u (c + 1)) Q) ∧ Z.W (c + 2) = 2 * Z.W c := by
  have mem : Z.u c ∈ Z.S (c + 1) := Z.mem_S.2 (.inr ⟨c, by omega, rfl⟩)
  have ne : ∃ Q, R.o E (Z.u c) Q ≠ R.o E (Z.u (c + 1)) Q := by
    by_contra h
    push Not at h
    obtain ⟨t₁, t₂⟩ := Z.tight hm hn (c + 1)
    have := t₂ (Z.mass_pos_of hm fun Q s hs => by
      have a := t₁ Q s hs
      rw [env_succ, e, ← h, W, max_eq_left (R.le_env E mem Q s)] at a
      linarith)
    rw [sup_S, e] at this
    have := R.wt_pos (Z.u c)
    unfold W at *
    omega
  refine ⟨ne, ?_⟩
  have := (Z.tight hm hn (c + 2)).2 (by
    by_contra h
    have z : ∀ j ∈ Z.S (c + 2), R.wt j = Z.W (c + 1) → ∀ Q,
        R.o E j Q - ((R.fam E (Z.S (c + 2))).M Q).sum = 0 := fun j hj ej =>
      finsum_eq_zero_of_nonneg
        (((R.finite_o E j).union (R.fam E (Z.S (c + 2))).finite_sum).subset (support_sub _ _))
        (fun Q => sub_nonneg.2 (R.sum_le_o E hj (by rw [sup_S, ej]) Q)) (by
          rw [finsum_sub_distrib (R.finite_o E j) (R.fam E (Z.S (c + 2))).finite_sum, finsum_o, zero_sub]
          exact not_lt.1 h)
    obtain ⟨Q, hQ⟩ := ne
    have a := z (Z.u c) (Z.mem_S.2 (.inr ⟨c, by omega, rfl⟩)) e.symm Q
    have b := z (Z.u (c + 1)) (Z.mem_S.2 (.inr ⟨c + 1, by omega, rfl⟩)) rfl Q
    exact hQ (by linarith))
  rwa [sup_S, e] at this

theorem W_add_two (c : ℕ) : Z.W (c + 2) = 2 * Z.W c := by
  rcases (Z.W_mono c.le_succ).eq_or_lt with e | lt
  · exact (Z.of_eq hm hn e.symm).2
  · obtain ⟨Q, hQ⟩ := Z.exists_O_pos hm (Z.u (c + 1))
    exact (Z.of_lt hm hn lt hQ).2

end Run.Sorted
end NistP.LowerBound
