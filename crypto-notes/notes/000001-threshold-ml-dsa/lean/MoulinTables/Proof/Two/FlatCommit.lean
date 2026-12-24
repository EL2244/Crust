import MoulinTables.Proof.Two.Plan
import MoulinTables.Proof.Flat.Sums

/-! # One Commit in two rounds: the summed noise is near one draw -/
noncomputable section
namespace MoulinTables.Two
open Common Common.KeyOnly Function Classical Flat
open Finset hiding image
open MoulinCores (Good slight smoothFactor)
open scoped ENNReal
variable {p : Profile}

theorem Profile.Ok.dev_ge (ok : p.Ok) : 75 ≤ p.dev.1 ∧ 75 ≤ p.dev.2 := by
  obtain ⟨d1, d2, w1, w2⟩ := ok.widths
  obtain ⟨s1, s2⟩ := smooth_ge p.row
  have le {T : ℕ} {S : Finset p.Party} (h : #S = T) : ((T - p.f : ℕ) : ℝ) ≤ 256 := by
    have := card_le_univ S
    rw [Fintype.card_fin] at this
    have := ok.sizes.1
    exact_mod_cast (by omega : T - p.f ≤ 256)
  have a := le ((ok.panels 0).1 0); have b := le ((ok.panels 0).2 0)
  exact ⟨by by_contra h; nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg p.dev.1), not_le.1 h],
    by by_contra h; nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg p.dev.2), not_le.1 h]⟩

/-- A fresh mask, the two sums that show and the mask itself, against uniform sums with the noise drawn on its coset. -/
theorem commit_near (ok : p.Ok) (s : Split p) {C : Finset p.Party} {a : Name} (fit : (s.moves C a).fit) (w : (s.moves C a).Wide p.row)
    {A : Mat} (g : Good A) (x : Pair) :
    RatioLe (.ofReal smoothFactor) ((unif (Vec 5 Fq)).bind fun μ => (each p.N fun j => if j ∈ C then pure 0 else s.noise a x j).map
        fun y => ((modq (∑ j, y j).1 - μ, modq (∑ j, y j).2 + A.app μ), μ))
      ((unif (Vec 5 Fq)).bind fun e => (imageFirst (s.moves C a) p.row A x).map fun y => ((e, y.1 - A.app e), modq y.2.1 - e)) := by
  obtain ⟨hC, u1, u2⟩ := fit
  have ne {T : ℕ} {S : Finset p.Party} (h : #S = T) (hT : p.f + 1 ≤ T) : (S \ C).Nonempty :=
    card_pos.1 (by have := le_card_sdiff C S; omega)
  have e : (fun j => if j ∈ C then pure 0 else s.noise a x j) = fun j => indep₂
      (fun i => if j ∈ p.wide a i \ C then
        gauss p.dev.1 (q * (s.unit₁ j i * p.row.k₁ * x.1 i + s.base₁ j i).val / 2 ^ p.row.n + s.move₁ j i) else pure 0)
      fun i => if j ∈ p.narrow a i \ C then
        gauss p.dev.2 (q * (s.unit₂ j i * p.row.k₂ * x.2 i + s.base₂ j i).val / 2 ^ (p.row.n - 1) + s.move₂ j i) else pure 0 := by
    funext j
    by_cases e : j ∈ C
    · simp only [mem_sdiff, e, not_true, and_false, if_false, if_true, indep_zero]
    · simp only [mem_sdiff, e, not_false_iff, and_true, if_false, Split.noise]
  rw [e]
  exact members_ratio ok.sizes.1 ok.dev_ge.1 ok.dev_ge.2 rfl rfl s.unit₁ s.base₁ s.unit₂ s.base₂ s.move₁ s.move₂
    (fun i => ne ((ok.panels a).1 i) ok.sizes.2.2.1) (fun i => ne ((ok.panels a).2 i) ok.sizes.2.2.2) u1 u2 rfl rfl w g x

end MoulinTables.Two
