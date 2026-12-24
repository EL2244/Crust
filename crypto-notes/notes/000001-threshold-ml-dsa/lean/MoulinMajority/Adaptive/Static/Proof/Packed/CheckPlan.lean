-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.CheckPlan`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Plan
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
attribute [local irreducible] instFintypeF4

theorem mem_all {K : Type} {_ : Fintype K} {p : K → Prop} {_ : DecidablePred p} {r : K} : r ∈ univ.filter p ↔ p r := by
  simp
def Fit (p : ∀ (G : Setup) (_ : Task G), Prop) : Prop := Each fun G t => Sized t → p G t
def Roots0 : Prop := Fit fun _ t => ∀ y V, Lists t y →
  #(Bad0 t y V) ≤ (y.l.length + y.l'.length + t.slots) * Fintype.card Kp
def MetGap : Prop := Fit fun _ t => ∀ y V, Lists t y → Met t V y.l y.l' → y.σ ≠ 0 → gap1 t y V = 0
def Rounds : Prop := Fit fun _ t => ∀ y V, #(Bad1 t y V) ≤ 2 * (plan t).k1 - 2 ∧ #(Bad2 t y V) ≤ 2 * (plan t).k2 ∧
  (gap1 t y V = 0 → (∀ e < 2 * (plan t).k1 - 2, nth y.τ₂ e = sum2 t y V e) → gap3 t y V = 0) ∧
  (gap3 t y V = 0 → (∀ e < 2 * (plan t).k2, nth y.τ₄ e = sum4 t y V e) → gap5 t y V = 0)
def Moves : Prop := Fit fun _ t => ∀ y V U, Lists t y → y.σ ≠ 0 → (∀ e ∈ Icc 1 (plan t).k2, y.r₂ ≠ (e : Kp)) →
  Met t V y.l y.l' → Met t U y.l y.l' → ∃! V', Takes t V U V' ∧ Shows t y V V'
def Added : Prop := Fit fun G t => ∀ y x V, Lists t y → Curves t x V → ∀ e,
  ∑ i ∈ t.parties, field2 t y (x (G.point i)) i e = sum2 t y V e ∧ ∑ i ∈ t.parties, field4 t y (x (G.point i)) i e = sum4 t y V e

theorem weighed (hs : Sizes) (h0 : Roots0) (hr : Rounds) : Weighed := by
  intro G t ht y V hy
  obtain ⟨b1, b2, -, -⟩ := hr G t ht (hs G t ht) y V
  refine ⟨h0 G t ht (hs G t ht) y V hy, b1, b2, fun hm hσ h5 => ?_⟩
  by_cases h1 : gap1 t y V = 0
  · exact .inl (mem_all.2 ⟨hm, hσ, h1⟩)
  by_cases h3 : gap3 t y V = 0
  · exact .inr (.inl (mem_all.2 ⟨h1, h3⟩))
  exact .inr (.inr (mem_all.2 ⟨h3, h5⟩))
theorem complete (hs : Sizes) (hg : MetGap) (hr : Rounds) : Complete := by
  intro G t ht y V hy hm hσ h2 h4
  obtain ⟨-, -, c3, c5⟩ := hr G t ht (hs G t ht) y V
  exact c5 (c3 (hg G t ht (hs G t ht) y V hy hm hσ) h2) h4
theorem changes (hs : Sizes) (h : Moves) : Changes := fun G t ht => h G t ht (hs G t ht)
theorem summed (hs : Sizes) (h : Added) : Summed := fun G t ht => h G t ht (hs G t ht)
end MoulinMajority.Adaptive.Packed.Check
