import Ml87.Glaze.Moulin.Proof.First.Mean.Base
-- A copy of `Moulin.Proof.First.Mean`, cut to what is used here, with no constant changed.
open Common
noncomputable section
namespace Moulin.Base
open Classical Finset Function
open scoped ENNReal
variable {α β γ : Type}

theorem bind_congr_support {p : PMF α} {f f' : α → PMF β} (h : ∀ a ∈ p.support, f a = f' a) : p >>= f = p >>= f' :=
  ext_mean fun g => by rw [mean_bind', mean_bind']; exact mean_congr p fun a ha => by rw [h a ha]
theorem mem_support_bind' {p : PMF α} {f : α → PMF β} {b : β} :
    b ∈ (p >>= f).support ↔ ∃ a ∈ p.support, b ∈ (f a).support := PMF.mem_support_bind_iff _ _ _
theorem mem_support_pure' {a b : α} : b ∈ (pure a : PMF α).support ↔ b = a := PMF.mem_support_pure_iff _ _

theorem given_apply {μ : PMF α} {test : α → Prop} (h : ∃ x ∈ μ.support, test x) (a : α) :
    given μ test a = (if test a then μ a else 0) * (mean μ fun x => if test x then 1 else 0)⁻¹ := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [given, dif_pos ⟨x, hx', hx⟩, PMF.filter_apply]
  simp [mean, Set.indicator_apply]
theorem mem_support_given {μ : PMF α} {test : α → Prop} (h : ∃ x ∈ μ.support, test x) {a : α} :
    a ∈ (given μ test).support ↔ test a ∧ a ∈ μ.support := by
  obtain ⟨x, hx, hx'⟩ := h
  rw [given, dif_pos ⟨x, hx', hx⟩]; exact PMF.mem_support_filter_iff _
end Moulin.Base
