import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.MassLinear

/-! # A false claim in (A1) passes uniform weights with a small chance -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
namespace Weights

/-- Many sums over any ring, each on weights of its own. -/
theorem rows {A R ι : Type} [Fintype A] [AddCommGroup A] [Ring R] [Fintype ι] {n : ℕ} (π : A → Fin n → ι → R) (hπ : ∀ x y, π (x + y) = π x + π y)
    (e : (Fin n → ι → R) → A) (he : ∀ u, π (e u) = u) {x y : ι → R} (h : x ≠ y) :
    mean (unif A) (fun w => ind (∀ t, ∑ i, π w t i * x i = ∑ i, π w t i * y i)) ≤ 1 / 2 ^ n := by
  obtain ⟨i, hi⟩ := ne_iff.1 h
  have hd : x i - y i ≠ 0 := sub_ne_zero.2 hi
  have := mean_kernel_le (κ := Fin n → Bool) (fun w t => ∑ i, π w t i * (x i - y i))
    (fun a b => by funext t; simp [hπ, add_mul, sum_add_distrib]) (fun c => e fun t => Pi.single i (if c t then 1 else 0)) fun a b h => by
      funext t
      have := congrFun h t
      simp only [he, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, one_mul] at this
      by_contra ne
      rcases Bool.eq_false_or_eq_true (a t) with ha | ha <;> rcases Bool.eq_false_or_eq_true (b t) with hb | hb
      · exact ne (ha.trans hb.symm)
      · exact hd (by simpa [ha, hb] using this)
      · exact hd (by simpa [ha, hb] using this.symm)
      · exact ne (ha.trans hb.symm)
  refine (mean_ind_mono _ fun w _ hw => ?_).trans (this.trans (by simp))
  funext t
  simp [mul_sub, sum_sub_distrib, hw t]

/-- One sum over a field. -/
theorem form {A K ι : Type} [Fintype A] [AddCommGroup A] [Field K] [Fintype K] (π : A → ι → K) (hπ : ∀ x y, π (x + y) = π x + π y)
    (e : (ι → K) → A) (he : ∀ u, π (e u) = u) (I : Finset ι) {x y : ι → K} {i : ι} (hI : i ∈ I) (hi : x i ≠ y i) :
    mean (unif A) (fun w => ind (∑ i ∈ I, π w i * x i = ∑ i ∈ I, π w i * y i)) ≤ 1 / Fintype.card K := by
  have := mean_form_le (fun w => ∑ i ∈ I, π w i * (x i - y i)) (fun a b => by simp [hπ, add_mul, sum_add_distrib])
    (fun c => e (Pi.single i c)) (sub_ne_zero.2 hi) fun c => by simp [he, Pi.single_apply, hI]
  refine (mean_ind_mono _ fun w _ hw => ?_).trans this
  simp [mul_sub, sum_sub_distrib, hw]

theorem bits_pos (x : ℝ) : 0 < bits x := Real.rpow_pos_of_pos two_pos _
theorem half_eq : (1 / 2 ^ 64 : ℝ≥0∞) = .ofReal (bits 64) := by
  have : bits 64 = 1 / 2 ^ 64 := by
    rw [bits, Real.rpow_neg two_pos.le, one_div]; exact congrArg _ (by exact_mod_cast Real.rpow_natCast 2 64)
  rw [this, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
theorem card_eq (K : Type) [Fintype K] [Nonempty K] : (1 / Fintype.card K : ℝ≥0∞) = .ofReal (1 / Fintype.card K) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

variable {p : Profile} {X : Firm p}
/-- With equal claims at both ends, the claimed key of a pair is that of either end. -/
theorem said {a : Name} {c : p.Party → X.Claimed} (h : ∀ j ∈ members a, ∀ l ∈ (members a).erase j, (c j).keys l = (c l).keys j)
    {j l : p.Party} (hj : j ∈ members a) (hl : l ∈ (members a).erase j) : (c s(j, l).out.1).keys s(j, l).out.2 = (c j).keys l := by
  have e : s(s(j, l).out.1, s(j, l).out.2) = s(j, l) := Quot.out_eq _
  rcases Sym2.eq_iff.1 e with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
  · rw [e₁, e₂]
  · rw [e₁, e₂, h j hj l hl]
end Weights
open Weights

theorem mass : Mass := by
  intro p X ε C' m a x μ k c ok no
  have hε : 0 ≤ ε := (bits_pos _).le.trans ok.salts
  have hF : (0 : ℝ) ≤ 1 / Fintype.card X.F := by positivity
  have b₁ : (1 / 2 ^ 64 : ℝ≥0∞) ≤ .ofReal (X.luck ε) := by
    rw [half_eq]; exact ENNReal.ofReal_le_ofReal (by unfold luck; linarith)
  have b₂ : (1 / Fintype.card X.F : ℝ≥0∞) ≤ .ofReal (X.luck ε) := by
    rw [card_eq]; exact ENNReal.ofReal_le_ofReal (by unfold luck; linarith [bits_pos 64])
  have b₃ : (1 / Fintype.card X.R.K : ℝ≥0∞) ≤ .ofReal (X.luck ε) := by
    rw [card_eq]; exact ENNReal.ofReal_le_ofReal (by unfold luck; linarith [bits_pos 64, ok.rings.large.1])
  set t := claimed C' m a x μ k with ht
  by_cases h₁ : ∃ j ∈ members a, (c j).shares.1 ≠ (t j).shares.1
  · obtain ⟨j, hj, h⟩ := h₁
    exact (mean_ind_mono _ fun w _ hw => (hw.1 j hj).1).trans
      ((rows (fun w : X.Blend => w.1) (fun _ _ => rfl) (fun u => (u, 0)) (fun _ => rfl) h).trans b₁)
  by_cases h₂ : ∃ j ∈ members a, (c j).shares.2 ≠ (t j).shares.2
  · obtain ⟨j, hj, h⟩ := h₂
    exact (mean_ind_mono _ fun w _ hw => (hw.1 j hj).2.1).trans
      ((rows (fun w : X.Blend => w.2.1) (fun _ _ => rfl) (fun u => (0, u, 0)) (fun _ => rfl) h).trans b₁)
  by_cases h₃ : ∃ j ∈ members a, (c j).μ ≠ (t j).μ
  · obtain ⟨j, hj, h⟩ := h₃
    obtain ⟨i, hi⟩ := ne_iff.1 h
    have : Fact q.Prime := ⟨by norm_num [q]⟩
    exact (mean_ind_mono _ fun w _ hw => (hw.1 j hj).2.2).trans
      ((form (fun w : X.Blend => w.2.2.1) (fun _ _ => rfl) (fun u => (0, 0, u, 0)) (fun _ => rfl) univ
        (x := fun i => X.emb ((c j).μ i)) (y := fun i => X.emb ((t j).μ i)) (mem_univ i) fun e => hi (X.emb.injective e)).trans b₂)
  push Not at h₁ h₂ h₃
  have keys : ¬ ∀ j ∈ members a, (c j).η = k (.inl j) ∧ ∀ l ∈ (members a).erase j, (c j).keys l = k (.inr s(j, l)) := fun h =>
    no fun j hj => ⟨(h j hj).1, fun l hl => ((h j hj).2 l hl).trans (if_pos hl).symm, Prod.ext (h₁ j hj) (h₂ j hj), h₃ j hj⟩
  by_cases ends : ∀ j ∈ members a, ∀ l ∈ (members a).erase j, (c j).keys l = (c l).keys j
  · have : ∃ o ∈ owners (p := p) a, k o ≠ Sum.elim (fun j => (c j).η) (fun e : Sym2 p.Party => (c e.out.1).keys e.out.2) o := by
      by_contra all
      push Not at all
      refine keys fun j hj => ⟨(all (.inl j) (by simpa [owners] using hj)).symm, fun l hl => ?_⟩
      have hl' := mem_erase.1 hl
      rw [all (.inr s(j, l)) (by simp [owners, hj, hl'.2, hl'.1.symm])]
      exact (said ends hj hl).symm
    obtain ⟨o, ho, h⟩ := this
    exact (mean_ind_mono _ fun w _ hw => (hw.2.resolve_left keys).2).trans
      ((form (fun w : X.Blend => w.2.2.2) (fun _ _ => rfl) (fun u => (0, 0, 0, u)) (fun _ => rfl) (owners a) ho h).trans b₃)
  · exact (mean_le _ fun w _ => (ind_neg fun hw => ends (hw.2.resolve_left keys).1).le).trans zero_le

end RobustTables.Luck
