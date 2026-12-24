import LowerBounds.Seeds.Statement.Stock
/-! # Information from one event

Let `o(σ, W)` be a guess of `z` from `σ` and `W`, and let `γ(W)` bound the chance of each value of `z` given `W`. Then
`I(σ; z | W) ≥ E[1_{z = o} log(1/γ)] - log 2`, by Gibbs' inequality against weights under which `σ` and `z` are
independent given `W`. -/
set_option linter.unusedSectionVars false

namespace LowerBounds.Seeds.Stock
open Finset Real LowerBounds.Entropy
open scoped Classical

section
variable {Ω S WT ZT : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- Gibbs' inequality over the atoms of C against a sub-probability q. -/
theorem gibbs_atoms {γ : Type*} (hw : IsProb w) (C : Ω → γ) (q : γ → ℝ) (hq0 : ∀ c, 0 ≤ q c)
    (hqpos : ∀ ω, 0 < w ω → 0 < q (C ω)) (hsum : ∑ c ∈ univ.image C, q c ≤ 1) :
    0 ≤ ∑ ω, w ω * (Real.log (pa w C ω) - Real.log (q (C ω))) := by
  have key : ∀ ω, w ω * (Real.log (q (C ω)) - Real.log (pa w C ω)) ≤ w ω * (q (C ω) / pa w C ω) - w ω := by
    intro ω
    rcases (hw.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have p := pa_pos hw C h0
      have hl := Real.log_le_sub_one_of_pos (div_pos (hqpos ω h0) p)
      rw [Real.log_div (hqpos ω h0).ne' p.ne'] at hl
      nlinarith [hw.nonneg ω]
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  rw [sum_sub_distrib, hw.sum_one] at hs
  have hc := sum_div_pa_le hw C q hq0
  have : ∑ ω, w ω * (Real.log (pa w C ω) - Real.log (q (C ω))) =
      -∑ ω, w ω * (Real.log (q (C ω)) - Real.log (pa w C ω)) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun ω _ => by ring
  rw [this]; linarith

/-- A value that is not taken has chance zero. -/
theorem mass_eq_zero {α : Type*} (X : Ω → α) (a : α) (h : a ∉ univ.image X) : mass w X a = 0 := by
  unfold mass
  rw [Finset.sum_eq_zero]
  intro ω hω
  simp only [mem_filter, mem_univ, true_and] at hω
  exact absurd (hω ▸ mem_image_of_mem X (mem_univ ω)) h

theorem sum_bool_mass (B : Ω → Bool) (W : Ω → WT) (wv : WT) :
    mass w (fun ω => (B ω, W ω)) (true, wv) + mass w (fun ω => (B ω, W ω)) (false, wv) = mass w W wv := by
  rw [← sum_mass_pair_left (w := w) B W wv,
    show mass w (fun ω => (B ω, W ω)) (true, wv) + mass w (fun ω => (B ω, W ω)) (false, wv) =
      ∑ b : Bool, mass w (fun ω => (B ω, W ω)) (b, wv) from
        (Fintype.sum_bool (fun b => mass w (fun ω => (B ω, W ω)) (b, wv))).symm]
  refine (sum_subset (subset_univ _) fun b _ hb => ?_).symm
  refine mass_eq_zero _ _ fun h' => hb ?_
  simp only [mem_image, mem_univ, true_and, Prod.mk.injEq] at h' ⊢
  obtain ⟨ω, h1, _⟩ := h'
  exact ⟨ω, h1⟩

section Info
variable (w) (σ : Ω → S) (W : Ω → WT) (z : Ω → ZT) (o : S → WT → ZT)

/-- The event z = o*(σ, W), as a bit. -/
noncomputable def bit (ω : Ω) : Bool := decide (z ω = o (σ ω) (W ω))

/-- P_b(wv) = Σ over (s, zv) with [zv = o s wv] = b of p(s, wv) p(wv, zv). -/
noncomputable def Pm (wv : WT) (b : Bool) : ℝ :=
  ∑ s ∈ univ.image σ, ∑ zv ∈ univ.image z,
    if decide (zv = o s wv) = b then mass w (fun ω => (σ ω, W ω)) (s, wv) * mass w (fun ω => (W ω, z ω)) (wv, zv)
    else 0

/-- Q(bit = b | W = wv) for the product of the conditional distributions of σ and of z given W. -/
noncomputable def Qv (wv : WT) (b : Bool) : ℝ := Pm w σ W z o wv b / mass w W wv ^ 2

/-- The reference weights on atoms (σ, (W, z)): p(σ,W) p(W,z) / p(W), reweighted by P(bit | W) / Q(bit | W). -/
noncomputable def qref (c : S × WT × ZT) : ℝ :=
  mass w (fun ω => (σ ω, W ω)) (c.1, c.2.1) * mass w (fun ω => (W ω, z ω)) c.2 / mass w W c.2.1 *
    (mass w (fun ω => (bit σ W z o ω, W ω)) (decide (c.2.2 = o c.1 c.2.1), c.2.1) / mass w W c.2.1) /
      Qv w σ W z o c.2.1 (decide (c.2.2 = o c.1 c.2.1))

end Info

variable {σ : Ω → S} {W : Ω → WT} {z : Ω → ZT} {o : S → WT → ZT}

theorem Pm_nonneg (hw : IsProb w) (wv : WT) (b : Bool) : 0 ≤ Pm w σ W z o wv b :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)
    · exact le_rfl

theorem Qv_nonneg (hw : IsProb w) (wv : WT) (b : Bool) : 0 ≤ Qv w σ W z o wv b :=
  div_nonneg (Pm_nonneg hw wv b) (sq_nonneg _)

theorem qref_nonneg (hw : IsProb w) (c : S × WT × ZT) : 0 ≤ qref w σ W z o c :=
  div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)) (mass_nonneg hw _ _))
    (div_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _))) (Qv_nonneg hw _ _)

theorem Pm_pos (hw : IsProb w) {ω : Ω} (h0 : 0 < w ω) : 0 < Pm w σ W z o (W ω) (bit σ W z o ω) := by
  have t : 0 < mass w (fun ω => (σ ω, W ω)) (σ ω, W ω) * mass w (fun ω => (W ω, z ω)) (W ω, z ω) :=
    mul_pos (pa_pos hw (fun ω => (σ ω, W ω)) h0) (pa_pos hw (fun ω => (W ω, z ω)) h0)
  refine t.trans_le ?_
  have hs := single_le_sum (f := fun s => ∑ zv ∈ univ.image z,
      if decide (zv = o s (W ω)) = bit σ W z o ω then mass w (fun ω => (σ ω, W ω)) (s, W ω) *
        mass w (fun ω => (W ω, z ω)) (W ω, zv) else 0)
    (fun s _ => sum_nonneg fun _ _ => by
      split_ifs
      · exact mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)
      · exact le_rfl) (mem_image_of_mem σ (mem_univ ω))
  refine le_trans ?_ hs
  have hz := single_le_sum (f := fun zv => if decide (zv = o (σ ω) (W ω)) = bit σ W z o ω then
      mass w (fun ω => (σ ω, W ω)) (σ ω, W ω) * mass w (fun ω => (W ω, z ω)) (W ω, zv) else 0)
    (fun zv _ => by
      split_ifs
      · exact mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)
      · exact le_rfl) (mem_image_of_mem z (mem_univ ω))
  refine le_trans ?_ hz
  simp [bit]

theorem Qv_pos (hw : IsProb w) {ω : Ω} (h0 : 0 < w ω) : 0 < Qv w σ W z o (W ω) (bit σ W z o ω) :=
  div_pos (Pm_pos hw h0) (pow_pos (pa_pos hw W h0) 2)
end

section
variable {Ω S WT ZT : Type*} [Fintype Ω] {w : Ω → ℝ}
variable {σ : Ω → S} {W : Ω → WT} {z : Ω → ZT} {o : S → WT → ZT}

theorem Qv_true_le (hw : IsProb w) {γ : ℝ} (wv : WT) (hl : 0 < mass w W wv)
    (hγ : ∀ a, mass w (fun ω => (W ω, z ω)) (wv, a) ≤ γ * mass w W wv) :
    Qv w σ W z o wv true ≤ γ := by
  unfold Qv Pm
  rw [div_le_iff₀ (pow_pos hl 2)]
  have inner : ∀ s ∈ univ.image σ, (∑ zv ∈ univ.image z,
      if decide (zv = o s wv) = true then mass w (fun ω => (σ ω, W ω)) (s, wv) *
        mass w (fun ω => (W ω, z ω)) (wv, zv) else 0) ≤
      mass w (fun ω => (σ ω, W ω)) (s, wv) * (γ * mass w W wv) := by
    intro s _
    rw [Finset.sum_eq_single (o s wv)]
    · simp only [decide_true, ite_true]
      exact mul_le_mul_of_nonneg_left (hγ _) (mass_nonneg hw _ _)
    · intro zv _ hne
      simp [hne]
    · intro hn
      have : mass w (fun ω => (W ω, z ω)) (wv, o s wv) = 0 := by
        refine mass_eq_zero _ _ fun h' => hn ?_
        simp only [mem_image, mem_univ, true_and, Prod.mk.injEq] at h' ⊢
        obtain ⟨ω, _, h2⟩ := h'
        exact ⟨ω, h2⟩
      simp [this]
  calc _ ≤ ∑ s ∈ univ.image σ, mass w (fun ω => (σ ω, W ω)) (s, wv) * (γ * mass w W wv) := sum_le_sum inner
    _ = γ * mass w W wv ^ 2 := by rw [← sum_mul, sum_mass_pair_left]; ring

theorem Qv_false_le (hw : IsProb w) (wv : WT) : Qv w σ W z o wv false ≤ 1 := by
  unfold Qv
  rcases (mass_nonneg hw W wv).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  rw [div_le_one (pow_pos h0 2)]
  unfold Pm
  calc _ ≤ ∑ s ∈ univ.image σ, ∑ zv ∈ univ.image z,
        mass w (fun ω => (σ ω, W ω)) (s, wv) * mass w (fun ω => (W ω, z ω)) (wv, zv) :=
        sum_le_sum fun s _ => sum_le_sum fun zv _ => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)
    _ = mass w W wv ^ 2 := by rw [← sum_mul_sum, sum_mass_pair_left, sum_mass_pair_right]; ring

/-- The constant factor of qref on the atoms with bit b over wv. -/
noncomputable def Kc (w : Ω → ℝ) (σ : Ω → S) (W : Ω → WT) (z : Ω → ZT) (o : S → WT → ZT) (wv : WT) (b : Bool) : ℝ :=
  mass w (fun ω => (bit σ W z o ω, W ω)) (b, wv) / mass w W wv / mass w W wv / Qv w σ W z o wv b

theorem qref_split (s : S) (wv : WT) (zv : ZT) : qref w σ W z o (s, wv, zv) =
    (if decide (zv = o s wv) = true then mass w (fun ω => (σ ω, W ω)) (s, wv) *
      mass w (fun ω => (W ω, z ω)) (wv, zv) else 0) * Kc w σ W z o wv true +
    (if decide (zv = o s wv) = false then mass w (fun ω => (σ ω, W ω)) (s, wv) *
      mass w (fun ω => (W ω, z ω)) (wv, zv) else 0) * Kc w σ W z o wv false := by
  unfold qref Kc
  rcases Bool.eq_false_or_eq_true (decide (zv = o s wv)) with h | h <;>
    simp only [h, Bool.true_eq_false, Bool.false_eq_true, if_true, if_false] <;> ring

theorem Kc_mul_Pm_le (hw : IsProb w) (wv : WT) (b : Bool) :
    Kc w σ W z o wv b * Pm w σ W z o wv b ≤ mass w (fun ω => (bit σ W z o ω, W ω)) (b, wv) := by
  unfold Kc
  rcases (mass_nonneg hw W wv).eq_or_lt with h0 | h0
  · rw [← h0]; simp [mass_nonneg hw]
  rcases (Pm_nonneg (σ := σ) (z := z) (o := o) hw wv b).eq_or_lt with h1 | h1
  · rw [← h1]; simp [mass_nonneg hw]
  unfold Qv
  refine le_of_eq ?_
  field_simp

theorem qref_sum_le (hw : IsProb w) :
    ∑ c ∈ univ.image (fun ω => (σ ω, W ω, z ω)), qref w σ W z o c ≤ 1 := by
  have hsub : univ.image (fun ω => (σ ω, W ω, z ω)) ⊆
      (univ.image σ) ×ˢ ((univ.image W) ×ˢ (univ.image z)) := by
    intro c hc
    simp only [mem_image, mem_univ, true_and] at hc
    obtain ⟨ω, rfl⟩ := hc
    simp [mem_product]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => qref_nonneg hw c)).trans ?_
  simp only [Finset.sum_product]
  rw [Finset.sum_comm]
  have per : ∀ wv ∈ univ.image W, ∑ s ∈ univ.image σ, ∑ zv ∈ univ.image z, qref w σ W z o (s, wv, zv) ≤
      mass w W wv := by
    intro wv _
    simp only [qref_split, sum_add_distrib, ← sum_mul]
    have h1 := Kc_mul_Pm_le (σ := σ) (W := W) (z := z) (o := o) hw wv true
    have h2 := Kc_mul_Pm_le (σ := σ) (W := W) (z := z) (o := o) hw wv false
    unfold Pm at h1 h2
    rw [← sum_bool_mass (w := w) (bit σ W z o) W wv]
    linarith
  calc _ ≤ ∑ wv ∈ univ.image W, mass w W wv := sum_le_sum per
    _ = 1 := sum_mass hw W
end

section
variable {Ω S WT ZT : Type*} [Fintype Ω] {w : Ω → ℝ}
variable {σ : Ω → S} {W : Ω → WT} {z : Ω → ZT} {o : S → WT → ZT}

theorem info_event (hw : IsProb w) (γ : WT → ℝ)
    (hγ : ∀ ω, ∀ a, mass w (fun ω => (W ω, z ω)) (W ω, a) ≤ γ (W ω) * mass w W (W ω)) :
    ∑ ω, w ω * (if z ω = o (σ ω) (W ω) then -Real.log (γ (W ω)) else 0) - Real.log 2 ≤
      MI w σ z W := by
  have hqpos : ∀ ω, 0 < w ω → 0 < qref w σ W z o (σ ω, W ω, z ω) := by
    intro ω h0
    exact div_pos (mul_pos (div_pos (mul_pos (pa_pos hw (fun ω => (σ ω, W ω)) h0)
      (pa_pos hw (fun ω => (W ω, z ω)) h0)) (pa_pos hw W h0))
      (div_pos (pa_pos hw (fun ω => (bit σ W z o ω, W ω)) h0) (pa_pos hw W h0)))
      (Qv_pos (σ := σ) (W := W) (z := z) (o := o) hw h0)
  have g := gibbs_atoms hw (fun ω => (σ ω, W ω, z ω)) (qref w σ W z o) (qref_nonneg hw) hqpos
    (by convert qref_sum_le (σ := σ) (W := W) (z := z) (o := o) hw using 3)
  have hB : Hc w (bit σ W z o) W ≤ Real.log 2 :=
    (Hc_le_H hw _ _).trans ((H_le_log_fintype hw _).trans (by simp))
  have key : ∀ ω, w ω * (Real.log (pa w (fun ω => (σ ω, W ω, z ω)) ω) -
        Real.log (qref w σ W z o (σ ω, W ω, z ω))) +
      w ω * (Real.log (pa w (fun ω => (bit σ W z o ω, W ω)) ω) - Real.log (pa w W ω)) +
      w ω * (if z ω = o (σ ω) (W ω) then -Real.log (γ (W ω)) else 0) ≤
      w ω * (Real.log (pa w (fun ω => (σ ω, W ω, z ω)) ω) + Real.log (pa w W ω) -
        Real.log (pa w (fun ω => (σ ω, W ω)) ω) - Real.log (pa w (fun ω => (W ω, z ω)) ω)) := by
    intro ω
    rcases (hw.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    have ha := pa_pos hw (fun ω => (σ ω, W ω)) h0
    have hb := pa_pos hw (fun ω => (W ω, z ω)) h0
    have hc := pa_pos hw W h0
    have hd := pa_pos hw (fun ω => (bit σ W z o ω, W ω)) h0
    have he := Qv_pos (σ := σ) (W := W) (z := z) (o := o) hw h0
    have hq : qref w σ W z o (σ ω, W ω, z ω) = pa w (fun ω => (σ ω, W ω)) ω * pa w (fun ω => (W ω, z ω)) ω /
        pa w W ω * (pa w (fun ω => (bit σ W z o ω, W ω)) ω / pa w W ω) /
        Qv w σ W z o (W ω) (bit σ W z o ω) := rfl
    rw [hq, Real.log_div (mul_pos (div_pos (mul_pos ha hb) hc) (div_pos hd hc)).ne' he.ne',
      Real.log_mul (div_pos (mul_pos ha hb) hc).ne' (div_pos hd hc).ne',
      Real.log_div (mul_pos ha hb).ne' hc.ne', Real.log_mul ha.ne' hb.ne', Real.log_div hd.ne' hc.ne']
    have hif : Real.log (Qv w σ W z o (W ω) (bit σ W z o ω)) +
        (if z ω = o (σ ω) (W ω) then -Real.log (γ (W ω)) else 0) ≤ 0 := by
      by_cases hE : z ω = o (σ ω) (W ω)
      · have hbit : bit σ W z o ω = true := by simp [bit, hE]
        rw [if_pos hE, hbit]
        have := Qv_true_le (σ := σ) (W := W) (z := z) (o := o) hw (W ω) hc (hγ ω)
        have hl := Real.log_le_log (hbit ▸ he) this
        linarith
      · have hbit : bit σ W z o ω = false := by simp [bit, hE]
        rw [if_neg hE, hbit]
        have := Qv_false_le (σ := σ) (W := W) (z := z) (o := o) hw (W ω)
        have hl := Real.log_le_log (hbit ▸ he) this
        rw [Real.log_one] at hl
        linarith
    nlinarith [hw.nonneg ω]
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  simp only [sum_add_distrib] at hs
  unfold MI Hc H
  unfold Hc H at hB
  simp only [mul_neg, sum_neg_distrib, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hs hB g ⊢
  linarith
end

end LowerBounds.Seeds.Stock
