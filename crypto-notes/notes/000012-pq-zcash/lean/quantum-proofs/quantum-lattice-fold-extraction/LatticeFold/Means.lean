import LatticeFold.ViewGame
/-! Means, resampling and the hybrid over rows. -/
open scoped InnerProductSpace
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]

/-- The uniform weights. -/
def uw (α : Type) [Fintype α] : α → ℝ := fun _ => 1 / Fintype.card α
theorem unif_eq (φ : α → ℝ) : unif φ = mean (uw α) φ := by
  rw [unif, mean, sum_div]; exact sum_congr rfl fun _ _ => by rw [uw]; ring
/-- Weights of a distribution. -/
structure Law (w : α → ℝ) : Prop where
  w0 : ∀ x, 0 ≤ w x
  w1 : ∑ x, w x = 1
theorem law_uw [Nonempty α] : Law (uw α) :=
  ⟨fun _ => by unfold uw; positivity, by simp [uw]⟩
theorem Law.prod {w : α → ℝ} (l : Law w) : Law (prodw (ι := ι) w) :=
  ⟨fun x => prod_nonneg fun i _ => l.w0 _, by
    have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset α)) fun _ => w
    simp only [l.w1, prod_const_one, Fintype.piFinset_univ] at this
    exact this.symm⟩
theorem uw_pi : uw (ι → α) = prodw (uw α) := by
  ext x; simp [uw, prodw]
theorem Law.mono {w : α → ℝ} (l : Law w) {φ φ' : α → ℝ} (h : ∀ x, φ x ≤ φ' x) : mean w φ ≤ mean w φ' :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (l.w0 x)
theorem Law.const {w : α → ℝ} (l : Law w) (a : ℝ) : mean w (fun _ => a) = a := by
  rw [mean, ← sum_mul, l.w1, one_mul]
theorem Law.le {w : α → ℝ} (l : Law w) {φ : α → ℝ} {a : ℝ} (h : ∀ x, φ x ≤ a) : mean w φ ≤ a :=
  (l.mono h).trans_eq (l.const a)
theorem Law.ge {w : α → ℝ} (l : Law w) {φ : α → ℝ} {a : ℝ} (h : ∀ x, a ≤ φ x) : a ≤ mean w φ :=
  (l.const a).symm.trans_le (l.mono h)
theorem Law.unit {w : α → ℝ} (l : Law w) {φ : α → ℝ} (h : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) : 0 ≤ mean w φ ∧ mean w φ ≤ 1 :=
  ⟨l.ge fun x => (h x).1, l.le fun x => (h x).2⟩
theorem mean_comm (w : α → ℝ) (v : β → ℝ) (φ : α → β → ℝ) :
    mean w (fun a => mean v (φ a)) = mean v fun b => mean w fun a => φ a b := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem mean_add (w φ φ' : α → ℝ) : mean w (fun a => φ a + φ' a) = mean w φ + mean w φ' := by
  simp only [mean, mul_add, sum_add_distrib]
theorem mean_mul (w φ : α → ℝ) (c : ℝ) : mean w (fun a => c * φ a) = c * mean w φ := by
  simp only [mean, mul_sum, mul_left_comm]
theorem mean_shift [AddCommGroup α] (φ : α → ℝ) (d : α) : mean (uw α) (fun a => φ (a + d)) = mean (uw α) φ :=
  Fintype.sum_equiv (Equiv.addRight d) _ _ fun _ => rfl

theorem resample {w : α → ℝ} (l : Law w) (r : ι) (φ : (ι → α) → ℝ) :
    mean w (fun ρ => mean (prodw w) fun σ => φ (Function.update σ r ρ)) = mean (prodw w) φ := by
  have inv : Function.Involutive fun z : α × (ι → α) => (z.2 r, Function.update z.2 r z.1) := fun z => by simp
  rw [← l.const (mean (prodw w) φ)]
  simp only [mean, mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv inv.toPerm _ _ fun z => ?_
  show _ = w (z.2 r) * (prodw w (Function.update z.2 r z.1) * φ (Function.update z.2 r z.1))
  have e : ∀ σ : ι → α, prodw w σ = w (σ r) * ∏ i ∈ univ.erase r, w (σ i) := fun σ =>
    (mul_prod_erase _ (fun i => w (σ i)) (mem_univ r)).symm
  rw [e, e, Function.update_self, prod_congr (f := fun i => w (Function.update z.2 r z.1 i)) (g := fun i => w (z.2 i)) rfl
    fun i hi => by rw [Function.update_of_ne (mem_erase.1 hi).1]]
  ring

/-- A surjective additive map sends the uniform distribution to 0 with probability one over the size of its range. -/
theorem mean_ker [AddCommGroup α] [AddCommGroup β] (φ : α →+ β) (s : Function.Surjective φ) :
    mean (uw α) (fun a => if φ a = 0 then 1 else 0) = 1 / Fintype.card β := by
  have e : ∀ b, mean (uw α) (fun a => if φ a = b then 1 else 0) = mean (uw α) fun a => if φ a = 0 then 1 else 0 := by
    intro b
    obtain ⟨d, rfl⟩ := s b
    rw [← mean_shift _ d]
    simp
  have t : ∑ b, mean (uw α) (fun a => if φ a = b then 1 else 0) = 1 := by
    simp only [mean]
    rw [sum_comm]
    simp [← mul_sum, (law_uw (α := α)).w1]
  simp only [e, sum_const, card_univ, nsmul_eq_mul] at t
  have : (Fintype.card β : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

namespace Cyc
variable {R Rp : Type} [CommRing R] [CommRing Rp] [Fintype Rp] {p h f Q : ℕ} (c : Cyc R Rp p h f Q) {m n t : ℕ} {γ : ℝ}
  (χ : Noise γ)
theorem law_row : Law (prodw (ι := (Fin n ⊕ Fin m) × Fin (2 * h)) χ.w) := Law.prod ⟨χ.w0, χ.w1⟩
theorem law_roww : Law (roww (h := h) (m := m) (n := n) (t := t) χ) := (law_row χ).prod

/-- The hybrid over the t rows. -/
theorem rows (G : Matrix (Fin n) (Fin m) Rp → (Fin t → Fin m → Rp) → ℝ) {ε : ℝ}
    (hA : ∀ r, c.advM χ (c.rowTest χ G r) ≤ ε) :
    |mean (uw _) (fun A => mean (roww χ) fun σ => G A fun r => c.smp χ A (σ r)) - mean (uw _) fun A => mean (uw _) (G A)|
      ≤ t * ε := by
  let H : ℕ → ℝ := fun i => mean (uw _) fun A => mean (roww χ) fun σ : Fin t → Row χ h m n =>
    mean (uw (Fin t → Fin m → Rp)) fun B => G A fun r => if (r : ℕ) < i then B r else c.smp χ A (σ r)
  have step : ∀ i < t, |H i - H (i + 1)| ≤ ε := fun i hi => by
    have := hA ⟨i, hi⟩
    unfold advM rowTest at this
    simp only [unif_eq] at this
    convert this using 3
    · refine congrArg (mean _) (funext fun A => ?_)
      unfold roww
      rw [← resample (law_row χ) ⟨i, hi⟩]
      refine congrArg _ (funext fun ρ => congrArg _ (funext fun σ => congrArg _ (funext fun B => congrArg _ (funext fun r => ?_))))
      by_cases e : r = ⟨i, hi⟩
      · subst e; simp
      · simp [e, Fin.lt_def]
    · refine congrArg (mean _) (funext fun A => ?_)
      rw [mean_comm (uw (Fin m → Rp))]
      refine congrArg _ (funext fun σ => ?_)
      rw [uw_pi (ι := Fin t), ← resample law_uw ⟨i, hi⟩]
      refine congrArg _ (funext fun ρ => congrArg _ (funext fun B => congrArg _ (funext fun r => ?_)))
      by_cases e : r = ⟨i, hi⟩
      · subst e; simp
      · have : (r : ℕ) ≠ i := fun k => e (Fin.ext k)
        simp [e, Fin.lt_def, show (r : ℕ) < i + 1 ↔ (r : ℕ) < i by omega]
  have all : ∀ i ≤ t, |H 0 - H i| ≤ i * ε := fun i hi => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := abs_sub_le (H 0) (H i) (H (i + 1))
      have := ih (by omega)
      have := step i (by omega)
      push_cast; linarith
  have := all t le_rfl
  simp only [H, Nat.not_lt_zero, if_false, Fin.is_lt, if_true, law_uw.const, (law_roww χ).const] at this
  exact this
end Cyc
end LatticeFold
