import Mathlib
/-! # Shannon entropy on a finite probability space

Entropy is in nats and is written as the mean surprisal, so it depends only on the partition that a variable induces.
Conditional entropy is defined by the chain rule. The one analytic input is `log t ≤ t - 1`, which gives that
conditioning lowers entropy (`submod`) and that entropy is at most the logarithm of the number of values. -/

set_option linter.unusedSectionVars false

namespace LowerBounds.Entropy
open Finset Real
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- Weights that form a probability distribution on a finite set. -/
structure IsProb (w : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

/-- The chance that `X` takes the value `a`. -/
noncomputable def mass (w : Ω → ℝ) {α : Type*} (X : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => X ω = a), w ω

/-- The chance of the value that `X` takes at `ω`. -/
noncomputable def pa (w : Ω → ℝ) {α : Type*} (X : Ω → α) (ω : Ω) : ℝ := mass w X (X ω)

/-- Shannon entropy in nats: the mean of `-log P[X = X ω]`. Dividing by `log 2` gives bits. -/
noncomputable def H (w : Ω → ℝ) {α : Type*} (X : Ω → α) : ℝ := ∑ ω, w ω * -Real.log (pa w X ω)

/-- Conditional entropy H(X | Y) = H(X, Y) - H(Y). -/
noncomputable def Hc (w : Ω → ℝ) {α β : Type*} (X : Ω → α) (Y : Ω → β) : ℝ :=
  H w (fun ω => (X ω, Y ω)) - H w Y

/-- Conditional mutual information I(X; Z | Y) = H(X | Y) - H(X | Y, Z). -/
noncomputable def MI (w : Ω → ℝ) {α β γ : Type*} (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) : ℝ :=
  Hc w X Y - Hc w X (fun ω => (Y ω, Z ω))

/-- `X` is determined by `Y`. -/
def Det {α β : Type*} (X : Ω → α) (Y : Ω → β) : Prop := ∀ ω ω', Y ω = Y ω' → X ω = X ω'

variable {w : Ω → ℝ} {α β γ δ : Type*}

theorem mass_nonneg (hw : IsProb w) (X : Ω → α) (a : α) : 0 ≤ mass w X a :=
  sum_nonneg fun _ _ => hw.nonneg _

theorem self_le_pa (hw : IsProb w) (X : Ω → α) (ω : Ω) : w ω ≤ pa w X ω :=
  single_le_sum (f := w) (fun _ _ => hw.nonneg _) (by simp)

theorem pa_le_one (hw : IsProb w) (X : Ω → α) (ω : Ω) : pa w X ω ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw.nonneg _)).trans hw.sum_one.le

theorem pa_pos (hw : IsProb w) (X : Ω → α) {ω : Ω} (h : 0 < w ω) : 0 < pa w X ω :=
  h.trans_le (self_le_pa hw X ω)

theorem pa_mono (hw : IsProb w) {X : Ω → α} {Y : Ω → β} (h : Det X Y) (ω : Ω) : pa w Y ω ≤ pa w X ω := by
  unfold pa mass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw.nonneg _)
  intro ω' h'
  simp only [mem_filter, mem_univ, true_and] at h' ⊢
  exact h _ _ h'

/-- Entropy grows along determination: a function of Y has at most the entropy of Y. -/
theorem H_mono (hw : IsProb w) {X : Ω → α} {Y : Ω → β} (h : Det X Y) : H w X ≤ H w Y := by
  unfold H
  refine sum_le_sum fun ω _ => ?_
  rcases (hw.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · refine mul_le_mul_of_nonneg_left (neg_le_neg ?_) (hw.nonneg ω)
    exact Real.log_le_log (pa_pos hw Y h0) (pa_mono hw h ω)

theorem H_congr (hw : IsProb w) {X : Ω → α} {Y : Ω → β} (h1 : Det X Y) (h2 : Det Y X) : H w X = H w Y :=
  le_antisymm (H_mono hw h1) (H_mono hw h2)

theorem H_nonneg (hw : IsProb w) (X : Ω → α) : 0 ≤ H w X :=
  sum_nonneg fun ω _ => mul_nonneg (hw.nonneg ω)
    (neg_nonneg.2 (Real.log_nonpos (mass_nonneg hw X _) (pa_le_one hw X ω)))

theorem det_refl (X : Ω → α) : Det X X := fun _ _ h => h

theorem det_fst (X : Ω → α) (Y : Ω → β) : Det X (fun ω => (X ω, Y ω)) :=
  fun _ _ h => (Prod.ext_iff.1 h).1

theorem det_snd (X : Ω → α) (Y : Ω → β) : Det Y (fun ω => (X ω, Y ω)) :=
  fun _ _ h => (Prod.ext_iff.1 h).2

theorem det_pair {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h1 : Det X Z) (h2 : Det Y Z) :
    Det (fun ω => (X ω, Y ω)) Z := fun _ _ h => Prod.ext (h1 _ _ h) (h2 _ _ h)

theorem det_trans {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h1 : Det X Y) (h2 : Det Y Z) : Det X Z :=
  fun _ _ h => h1 _ _ (h2 _ _ h)

theorem det_const (c : α) (Y : Ω → β) : Det (fun _ => c) Y := fun _ _ _ => rfl

theorem Hc_nonneg (hw : IsProb w) (X : Ω → α) (Y : Ω → β) : 0 ≤ Hc w X Y :=
  sub_nonneg.2 (H_mono hw (det_snd X Y))

/-- If X is a function of (X', Z), then H(X | Z) ≤ H(X' | Z). -/
theorem Hc_le_of_det (hw : IsProb w) {X : Ω → α} {X' : Ω → β} {Z : Ω → γ}
    (h : Det X (fun ω => (X' ω, Z ω))) : Hc w X Z ≤ Hc w X' Z :=
  sub_le_sub_right (H_mono hw (det_pair h (det_snd X' Z))) _

theorem Hc_eq_zero_of_det (hw : IsProb w) {X : Ω → α} {Z : Ω → γ} (h : Det X Z) : Hc w X Z = 0 :=
  sub_eq_zero.2 (H_congr hw (det_pair h (det_refl Z)) (det_snd X Z))

theorem Hc_congr_left (hw : IsProb w) {X : Ω → α} {X' : Ω → β} {Z : Ω → γ}
    (h1 : Det X (fun ω => (X' ω, Z ω))) (h2 : Det X' (fun ω => (X ω, Z ω))) : Hc w X Z = Hc w X' Z :=
  le_antisymm (Hc_le_of_det hw h1) (Hc_le_of_det hw h2)

theorem H_const (hw : IsProb w) (c : α) : H w (fun _ : Ω => c) = 0 := by
  unfold H pa mass
  simp [hw.sum_one]


/-- A sum over Ω weighted by w / P[atom of C] is at most the sum over the values of C. -/
theorem sum_div_pa_le (hw : IsProb w) (C : Ω → γ) (F : γ → ℝ) (hF : ∀ c, 0 ≤ F c) :
    ∑ ω, w ω * (F (C ω) / pa w C ω) ≤ ∑ c ∈ univ.image C, F c := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image C) (g := C)
    (fun ω _ => mem_image_of_mem C (mem_univ ω))]
  refine sum_le_sum fun c _ => ?_
  have e : ∀ ω ∈ univ.filter (fun ω => C ω = c),
      w ω * (F (C ω) / pa w C ω) = w ω * (F c / mass w C c) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    simp [pa, hω]
  rw [sum_congr rfl e, ← sum_mul]
  change mass w C c * (F c / mass w C c) ≤ F c
  rcases (mass_nonneg hw C c).eq_or_lt with h | h
  · rw [← h]; simp [hF c]
  · exact le_of_eq (by field_simp)

theorem sum_mass_pair_left (X : Ω → α) (Y : Ω → β) (b : β) :
    ∑ a ∈ univ.image X, mass w (fun ω => (X ω, Y ω)) (a, b) = mass w Y b := by
  unfold mass
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => Y ω = b)) (t := univ.image X)
    (g := X) (fun ω _ => mem_image_of_mem X (mem_univ ω))]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  exact and_comm

theorem sum_mass_pair_right (Y : Ω → β) (Z : Ω → γ) (b : β) :
    ∑ d ∈ univ.image Z, mass w (fun ω => (Y ω, Z ω)) (b, d) = mass w Y b := by
  unfold mass
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter (fun ω => Y ω = b)) (t := univ.image Z)
    (g := Z) (fun ω _ => mem_image_of_mem Z (mem_univ ω))]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]

theorem sum_mass (hw : IsProb w) (Y : Ω → β) : ∑ b ∈ univ.image Y, mass w Y b = 1 := by
  unfold mass
  rw [Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image Y) (g := Y)
    (fun ω _ => mem_image_of_mem Y (mem_univ ω))]
  exact hw.sum_one

/-- The atom sum of the submodularity proof is at most 1. -/
theorem atom_sum_le (hw : IsProb w) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    ∑ c ∈ univ.image (fun ω => (X ω, Y ω, Z ω)),
      mass w (fun ω => (X ω, Y ω)) (c.1, c.2.1) * mass w (fun ω => (Y ω, Z ω)) c.2 / mass w Y c.2.1 ≤ 1 := by
  have hsub : univ.image (fun ω => (X ω, Y ω, Z ω)) ⊆
      (univ.image X) ×ˢ ((univ.image Y) ×ˢ (univ.image Z)) := by
    intro c hc
    simp only [mem_image, mem_univ, true_and] at hc
    obtain ⟨ω, rfl⟩ := hc
    simp [mem_product]
  have G0 : ∀ c : α × β × γ, 0 ≤ mass w (fun ω => (X ω, Y ω)) (c.1, c.2.1) *
      mass w (fun ω => (Y ω, Z ω)) c.2 / mass w Y c.2.1 := fun c =>
    div_nonneg (mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)) (mass_nonneg hw _ _)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => G0 c)).trans ?_
  simp only [Finset.sum_product]
  rw [Finset.sum_comm]
  have e : ∀ b ∈ univ.image Y, ∑ a ∈ univ.image X, ∑ d ∈ univ.image Z,
      mass w (fun ω => (X ω, Y ω)) (a, b) * mass w (fun ω => (Y ω, Z ω)) (b, d) / mass w Y b
      = mass w Y b * mass w Y b / mass w Y b := by
    intro b _
    have h1 := sum_mass_pair_left (w := w) X Y b
    have h2 := sum_mass_pair_right (w := w) Y Z b
    calc _ = (∑ a ∈ univ.image X, mass w (fun ω => (X ω, Y ω)) (a, b)) *
          (∑ d ∈ univ.image Z, mass w (fun ω => (Y ω, Z ω)) (b, d)) / mass w Y b := by
            rw [sum_mul_sum]; simp only [sum_div]
      _ = _ := by rw [h1, h2]
  rw [sum_congr rfl e]
  calc ∑ b ∈ univ.image Y, mass w Y b * mass w Y b / mass w Y b ≤ ∑ b ∈ univ.image Y, mass w Y b :=
        sum_le_sum fun b _ => by
          rcases (mass_nonneg hw Y b).eq_or_lt with h | h
          · rw [← h]; simp
          · exact le_of_eq (by field_simp)
    _ = 1 := sum_mass hw Y

/-- Conditioning reduces entropy: H(X | Y, Z) ≤ H(X | Y) (submodularity of H). -/
theorem submod (hw : IsProb w) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    Hc w X (fun ω => (Y ω, Z ω)) ≤ Hc w X Y := by
  have key : ∀ ω, w ω * (1 - pa w (fun ω => (X ω, Y ω)) ω * pa w (fun ω => (Y ω, Z ω)) ω / pa w Y ω
        / pa w (fun ω => (X ω, Y ω, Z ω)) ω) ≤
      w ω * (Real.log (pa w (fun ω => (X ω, Y ω, Z ω)) ω) + Real.log (pa w Y ω)
        - Real.log (pa w (fun ω => (X ω, Y ω)) ω) - Real.log (pa w (fun ω => (Y ω, Z ω)) ω)) := by
    intro ω
    rcases (hw.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg ω)
      have p1 := pa_pos hw (fun ω => (X ω, Y ω, Z ω)) h0
      have p2 := pa_pos hw Y h0
      have p3 := pa_pos hw (fun ω => (X ω, Y ω)) h0
      have p4 := pa_pos hw (fun ω => (Y ω, Z ω)) h0
      have hl := Real.log_le_sub_one_of_pos (div_pos (div_pos (mul_pos p3 p4) p2) p1)
      rw [Real.log_div (div_pos (mul_pos p3 p4) p2).ne' p1.ne', Real.log_div (mul_pos p3 p4).ne' p2.ne',
        Real.log_mul p3.ne' p4.ne'] at hl
      linarith
  have hs := sum_le_sum fun ω (_ : ω ∈ univ) => key ω
  have hG : ∑ ω, w ω * (pa w (fun ω => (X ω, Y ω)) ω * pa w (fun ω => (Y ω, Z ω)) ω / pa w Y ω
        / pa w (fun ω => (X ω, Y ω, Z ω)) ω) ≤ 1 :=
    (sum_div_pa_le hw (fun ω => (X ω, Y ω, Z ω)) (fun c => mass w (fun ω => (X ω, Y ω)) (c.1, c.2.1) *
      mass w (fun ω => (Y ω, Z ω)) c.2 / mass w Y c.2.1) (fun c =>
        div_nonneg (mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)) (mass_nonneg hw _ _))).trans
      (by convert atom_sum_le hw X Y Z using 3)
  unfold Hc H
  simp only [mul_sub, mul_add, mul_one, sum_sub_distrib, sum_add_distrib, mul_neg, sum_neg_distrib] at hs ⊢
  rw [hw.sum_one] at hs
  linarith

/-- Finer conditioning reduces entropy: if Y' is a function of Y, H(X | Y) ≤ H(X | Y'). -/
theorem cond_mono (hw : IsProb w) {X : Ω → α} {Y : Ω → β} {Y' : Ω → γ} (h : Det Y' Y) :
    Hc w X Y ≤ Hc w X Y' := by
  have e1 : Hc w X Y = Hc w X (fun ω => (Y' ω, Y ω)) := by
    unfold Hc
    rw [H_congr hw (X := fun ω => (X ω, Y ω)) (Y := fun ω => (X ω, (Y' ω, Y ω))) ?_ ?_,
      H_congr hw (X := Y) (Y := fun ω => (Y' ω, Y ω)) (det_snd _ _) (det_pair h (det_refl Y))]
    · intro ω ω' e; simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, e.2.2⟩
    · intro ω ω' e; simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, h _ _ e.2, e.2⟩
  rw [e1]; exact submod hw X Y' Y

theorem Hc_congr_right (hw : IsProb w) {X : Ω → α} {Y : Ω → β} {Y' : Ω → γ} (h1 : Det Y Y') (h2 : Det Y' Y) :
    Hc w X Y = Hc w X Y' :=
  le_antisymm (cond_mono hw h2) (cond_mono hw h1)

/-- H(X | Y) ≤ H(X). -/
theorem Hc_le_H (hw : IsProb w) (X : Ω → α) (Y : Ω → β) : Hc w X Y ≤ H w X := by
  refine (cond_mono hw (det_const () Y)).trans (le_of_eq ?_)
  unfold Hc
  rw [H_const hw, sub_zero]
  exact H_congr hw (det_pair (det_refl X) (det_const () X)) (det_fst _ _)

/-- The chain rule: H(X, X' | Z) = H(X' | Z) + H(X | Z, X'). -/
theorem Hc_pair (hw : IsProb w) (X : Ω → α) (X' : Ω → β) (Z : Ω → γ) :
    Hc w (fun ω => (X ω, X' ω)) Z = Hc w X' Z + Hc w X (fun ω => (Z ω, X' ω)) := by
  unfold Hc
  have e1 : H w (fun ω => ((X ω, X' ω), Z ω)) = H w (fun ω => (X ω, (Z ω, X' ω))) :=
    H_congr hw (by intro ω ω' e; simp only [Prod.mk.injEq] at e ⊢; tauto)
      (by intro ω ω' e; simp only [Prod.mk.injEq] at e ⊢; tauto)
  have e2 : H w (fun ω => (X' ω, Z ω)) = H w (fun ω => (Z ω, X' ω)) :=
    H_congr hw (by intro ω ω' e; simp only [Prod.mk.injEq] at e ⊢; tauto)
      (by intro ω ω' e; simp only [Prod.mk.injEq] at e ⊢; tauto)
  rw [e1, e2]; ring

/-- Entropy is at most the log of the number of values taken. -/
theorem H_le_log_card (hw : IsProb w) (X : Ω → α) : H w X ≤ Real.log (univ.image X).card := by
  have hne : (univ : Finset Ω).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (univ : Finset Ω) with h | h
    · have := hw.sum_one; rw [h, sum_empty] at this; norm_num at this
    · exact h
  have hN : (0 : ℝ) < (univ.image X).card := by exact_mod_cast (hne.image X).card_pos
  have key : ∀ ω, w ω * -Real.log (pa w X ω) ≤
      w ω * Real.log (univ.image X).card + 1 / ((univ.image X).card : ℝ) * (w ω * (1 / pa w X ω)) - w ω := by
    intro ω
    rcases (hw.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have p := pa_pos hw X h0
      have hl := Real.log_le_sub_one_of_pos (mul_pos (one_div_pos.2 hN) (one_div_pos.2 p))
      rw [Real.log_mul (one_div_pos.2 hN).ne' (one_div_pos.2 p).ne', Real.log_div one_ne_zero hN.ne',
        Real.log_div one_ne_zero p.ne', Real.log_one] at hl
      calc w ω * -Real.log (pa w X ω) ≤ w ω * (Real.log (univ.image X).card +
            (1 / ((univ.image X).card : ℝ) * (1 / pa w X ω) - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (hw.nonneg ω)
        _ = _ := by ring
  have hc := sum_div_pa_le hw X (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hc
  have hc' : 1 / ((univ.image X).card : ℝ) * ∑ ω, w ω * (1 / pa w X ω) ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hN]; exact hc
  calc H w X = ∑ ω, w ω * -Real.log (pa w X ω) := rfl
    _ ≤ ∑ ω, (w ω * Real.log (univ.image X).card + 1 / ((univ.image X).card : ℝ) * (w ω * (1 / pa w X ω))
          - w ω) := sum_le_sum fun ω _ => key ω
    _ = (∑ ω, w ω) * Real.log (univ.image X).card +
          1 / ((univ.image X).card : ℝ) * ∑ ω, w ω * (1 / pa w X ω) - ∑ ω, w ω := by
        rw [sum_sub_distrib, sum_add_distrib, sum_mul, mul_sum]
    _ ≤ Real.log (univ.image X).card := by rw [hw.sum_one]; linarith

/-- Entropy is at most the log of the size of the type of values. -/
theorem H_le_log_fintype {w : Ω → ℝ} (hw : IsProb w) {α : Type*} [Fintype α] (X : Ω → α) :
    H w X ≤ Real.log (Fintype.card α) := by
  refine (H_le_log_card hw X).trans ?_
  have hne : (univ.image X).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (univ : Finset Ω) with h | h
    · have := hw.sum_one; rw [h, sum_empty] at this; norm_num at this
    · exact h.image X
  exact Real.log_le_log (by exact_mod_cast hne.card_pos) (by exact_mod_cast card_le_univ _)

/-- The variables `U i` are independent: the chance of a tuple of values is the product of the chances. -/
def Independent (w : Ω → ℝ) {ι : Type*} [Fintype ι] {α : ι → Type*} (U : (i : ι) → Ω → α i) : Prop :=
  ∀ u : (i : ι) → α i, mass w (fun ω i => U i ω) u = ∏ i, mass w (U i) (u i)

/-- The entropy of independent variables is the sum of their entropies. -/
theorem H_of_independent (hw : IsProb w) {ι : Type*} [Fintype ι] {α : ι → Type*} {U : (i : ι) → Ω → α i}
    (h : Independent w U) : H w (fun ω i => U i ω) = ∑ i, H w (U i) := by
  unfold H
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hw.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [← mul_sum, sum_neg_distrib, ← Real.log_prod fun i _ => (pa_pos hw (U i) h0).ne']
    exact congrArg (fun t => w ω * -Real.log t) (h fun i => U i ω)

end LowerBounds.Entropy
