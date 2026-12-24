import Refine.RimeWider.Core.Statement
import Pingo.Ramp.Proof.Embeds
import Pingo.Game.Ramp.Rows
/-! # The rows with all holder sets meet the premises of the lemmas on a ramp key -/
noncomputable section
namespace Refine.RampCore.Proof
open Common Pingo.Ramp Pingo.Game.Ramp
open Finset hiding image
open Refine.RimeWider (Row nine KeyCheck Accepts)

/-- The checks on one part, for the width `x` in steps. -/
def Part (ρ : Row) (v w : ℕ) (x : ℚ) : Prop :=
  let p := precise ((ρ.N - ρ.f).choose (ρ.N - ρ.T + 1)) ((ρ.N - ρ.f).choose ρ.s) ((ρ.N - ρ.T + 1).choose ρ.s) v w
  0 < v ∧ 0 < w ∧ x ^ 2 ≤ p.1⁻¹ ∧ p.1⁻¹ ≤ 1.0001 * x ^ 2 ∧ p.2 ≤ 1 / 18
instance (ρ v w x) : Decidable (Part ρ v w x) := by unfold Part; infer_instance
theorem checks : ∀ ρ ∈ nine.take 4, (∃ τ ∈ Pingo.Coin.rows, τ.N = ρ.N ∧ τ.active = ρ.T ∧ τ.f = ρ.f) ∧ (0 < ρ.s ∧ ρ.s < ρ.N - ρ.T + 1) ∧
    Part ρ ρ.piece.1.1 ρ.noise.1.1 (1024 * 7.04) ∧ Part ρ ρ.piece.2.1 ρ.noise.2.1 (1024 * 1.403) := by decide +kernel

theorem hidden : Hidden := by
  intro ρ hρ K
  obtain ⟨some, size, ⟨v1, w1, l1, u1, b1⟩, v2, w2, l2, u2, b2⟩ := checks ρ hρ
  refine ⟨some, fun τ ⟨row, eN, eT, ef⟩ U hU => ?_⟩
  intro ϱ
  rw [← eN, ← eT] at size
  rw [← eN, ← eT, ← ef] at l1 u1 b1 l2 u2 b2
  rw [← ef] at hU
  have up {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h
  have l1 := up l1; have l2 := up l2; have u1 := up u1; have u2 := up u2; have b1 := up b1; have b2 := up b2
  rw [← spread_cast] at l1 l2
  rw [← spread_cast] at u1 u2
  simp only [precise] at b1 b2
  push_cast at l1 l2 u1 u2 b1 b2
  change _ ≤ ϱ.1 at l1; change _ ≤ ϱ.2 at l2; change ϱ.1 ≤ _ at u1; change ϱ.2 ≤ _ at u2
  have fit (a) (h : Narrow a) : K.Roomy τ a := by
    obtain ⟨a1, a2, a3, a4⟩ := h
    refine ⟨⟨size, ⟨by linarith, by linarith, v1, v2, w1, w2⟩, ⟨?_, ?_⟩, b1, b2⟩, a1, a2, ?_, ?_⟩
    · show _ ≤ ϱ.1; nlinarith
    · show _ ≤ ϱ.2; nlinarith
    · show _ ≤ ϱ.1 - _ - _; nlinarith
    · show _ ≤ ϱ.2 - _ - _; nlinarith
  refine ⟨⟨⟨(le_div_iff₀ (by norm_num)).2 (by linarith), (div_le_iff₀ (by norm_num)).2 u1⟩, (le_div_iff₀ (by norm_num)).2 (by linarith),
    (div_le_iff₀ (by norm_num)).2 u2⟩, fun Ψ => law row (fit (1, 1) (by norm_num [Narrow])).1 hU Ψ, fun a h =>
    ⟨fun Q R E G => (Pingo.Ramp.Proof.embeds.1 τ K U a Q R E G row (fit a h) hU).1,
      fun shape => (Pingo.Ramp.Proof.decides' τ K shape U a row (fit a h) hU).2.1⟩⟩

theorem needed : Needed := by
  simp only [Needed, nine, List.take, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, RimeWider.ramp, Row.g, spread, abs_le]
  norm_num [Nat.choose]
end Refine.RampCore.Proof
