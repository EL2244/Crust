import LowerBounds.Votes.Proof.Cert.Tests
import LowerBounds.Votes.Proof.Cert.Compose
/-! The adversary's success for one outcome. -/

namespace LowerBounds.Votes.Cert
open Finset
open scoped BigOperators Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {Ω Party S X Pub O Y : Type} [Fintype Ω] [Fintype X] [Fintype O] [Fintype Y] [DecidableEq X] [DecidableEq O] {m : ℕ}
variable {W : World Ω Party S X Pub m} {s QV QE : ℕ}

def greedyAdv (Sc : Scheme W O Y s QV QE) (θ : ℝ) (capT g : ℕ) (ω₀ : Ω) :
    Pub × (Fin m → Y) → Adv Party S (Pt m X O) Y (Cert s) :=
  fun i => advT Sc θ capT g ω₀ i.1 i.2 (univ.filter fun u => W.pub u = i.1) 0 0

theorem per_omega [Nonempty Y] (Sc : Scheme W O Y s QV QE) (θ : ℝ) (capT g : ℕ) (ω₀ ω : Ω) :
    (if (W.greedy θ (W.cell ω) ω).1 ≤ capT ∧ (W.greedy θ (W.cell ω) ω).2 ≤ g then (1:ℝ) else 0) -
        (W.greedy θ (W.cell ω) ω).1 / Fintype.card Y ≤
      ((univ.filter fun G : Pt m X O → Y =>
        (Sc.V (W.pub ω) (pinsOf W G ω) (((greedyAdv Sc θ capT g ω₀) (W.pub ω, pinsOf W G ω)).run
          (fun i => W.st i ω) G)).run G = true).card / (Fintype.card (Pt m X O → Y) : ℝ)) := by
  set T := (W.greedy θ (W.cell ω) ω).1
  have hcY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hcG : (0:ℝ) < Fintype.card (Pt m X O → Y) := by exact_mod_cast Fintype.card_pos
  have hcp : (0:ℝ) < Fintype.card (Fin m → Y) := by exact_mod_cast Fintype.card_pos
  have hT0 : (0:ℝ) ≤ T / Fintype.card Y := by positivity
  have hrp := card_rp (W := W) ω (fun G : Pt m X O → Y =>
    (Sc.V (W.pub ω) (pinsOf W G ω) (((greedyAdv Sc θ capT g ω₀) (W.pub ω, pinsOf W G ω)).run
      (fun i => W.st i ω) G)).run G = true)
  split_ifs with hgood
  swap
  · refine le_trans ?_ (div_nonneg (Nat.cast_nonneg _) hcG.le)
    linarith
  have hacc : ∀ u : (Fin m → Y) × (Pt m X O → Y), ¬ W.fp θ ω u.1 u.2 (W.cell ω) →
      (Sc.V (W.pub ω) (pinsOf W (gOf W ω u.1 u.2) ω) (((greedyAdv Sc θ capT g ω₀)
        (W.pub ω, pinsOf W (gOf W ω u.1 u.2) ω)).run (fun i => W.st i ω) (gOf W ω u.1 u.2))).run
          (gOf W ω u.1 u.2) = true := by
    intro u hfp
    rw [pins_gOf]
    have hrun := advT_run Sc (capT := capT) (g := g) (ω₀ := ω₀) (θ := θ) ω u.1 u.2 _ (W.cell ω) rfl 0 0
      (by simp [World.cell]) hfp (by omega) (by omega)
    simp only [greedyAdv]
    have hc : (univ.filter fun v => W.pub v = W.pub ω) = W.cell ω := rfl
    rw [hc, hrun]
    have := (Sc.honest ω (gOf W ω u.1 u.2)).1
    rwa [pins_gOf] at this
  have hsub : (univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => ¬ W.fp θ ω u.1 u.2 (W.cell ω)) ⊆
      univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) =>
        (Sc.V (W.pub ω) (pinsOf W (gOf W ω u.1 u.2) ω) (((greedyAdv Sc θ capT g ω₀)
          (W.pub ω, pinsOf W (gOf W ω u.1 u.2) ω)).run (fun i => W.st i ω) (gOf W ω u.1 u.2))).run
            (gOf W ω u.1 u.2) = true := by
    intro u hu; simp only [mem_filter, mem_univ, true_and] at hu ⊢; exact hacc u hu
  have h1 := card_le_card hsub
  have hfpc : ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => W.fp θ ω u.1 u.2 (W.cell ω)).card : ℝ) *
      Fintype.card Y ≤ Fintype.card (Fin m → Y) * (T * Fintype.card (Pt m X O → Y)) := by
    have e : ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => W.fp θ ω u.1 u.2 (W.cell ω)).card : ℝ) =
        ∑ p : Fin m → Y, ((univ.filter fun F : Pt m X O → Y => W.fp θ ω p F (W.cell ω)).card : ℝ) := by
      rw [card_filter, Fintype.sum_prod_type]; push_cast
      apply sum_congr rfl; intro p _; rw [card_filter]; push_cast; rfl
    rw [e, sum_mul]
    calc ∑ p : Fin m → Y, ((univ.filter fun F : Pt m X O → Y => W.fp θ ω p F (W.cell ω)).card : ℝ) *
          Fintype.card Y ≤ ∑ _p : Fin m → Y, (T : ℝ) * Fintype.card (Pt m X O → Y) :=
        sum_le_sum fun p _ => fp_count ω p _ (W.cell ω) rfl
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hsplit : ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => ¬ W.fp θ ω u.1 u.2 (W.cell ω)).card : ℝ) =
      Fintype.card (Fin m → Y) * Fintype.card (Pt m X O → Y) -
        (univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => W.fp θ ω u.1 u.2 (W.cell ω)).card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset ((Fin m → Y) × (Pt m X O → Y))))
      (fun u => W.fp θ ω u.1 u.2 (W.cell ω))
    rw [card_univ, Fintype.card_prod] at this
    have : ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => W.fp θ ω u.1 u.2 (W.cell ω)).card : ℝ) +
        (univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => ¬ W.fp θ ω u.1 u.2 (W.cell ω)).card =
        Fintype.card (Fin m → Y) * Fintype.card (Pt m X O → Y) := by exact_mod_cast this
    linarith
  have h1' : ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => ¬ W.fp θ ω u.1 u.2 (W.cell ω)).card : ℝ) ≤
      Fintype.card (Fin m → Y) * (univ.filter fun G : Pt m X O → Y =>
        (Sc.V (W.pub ω) (pinsOf W G ω) (((greedyAdv Sc θ capT g ω₀) (W.pub ω, pinsOf W G ω)).run
          (fun i => W.st i ω) G)).run G = true).card := by
    rw [← hrp]; exact_mod_cast h1
  rw [le_div_iff₀ hcG]
  have key : ((1:ℝ) - (T:ℝ) / Fintype.card Y) * ((Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y)) ≤
      (Fintype.card (Fin m → Y) : ℝ) * ((univ.filter fun G : Pt m X O → Y =>
        (Sc.V (W.pub ω) (pinsOf W G ω) (((greedyAdv Sc θ capT g ω₀) (W.pub ω, pinsOf W G ω)).run
          (fun i => W.st i ω) G)).run G = true).card : ℝ) := by
    refine le_trans ?_ h1'
    rw [hsplit]
    have : ((T:ℝ) / Fintype.card Y) * ((Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y)) ≥
        ((univ.filter fun u : (Fin m → Y) × (Pt m X O → Y) => W.fp θ ω u.1 u.2 (W.cell ω)).card : ℝ) := by
      rw [ge_iff_le, ← mul_le_mul_iff_of_pos_right hcY]
      calc _ ≤ (Fintype.card (Fin m → Y) : ℝ) * (T * Fintype.card (Pt m X O → Y)) := hfpc
        _ = _ := by field_simp
    nlinarith
  have key' : (Fintype.card (Fin m → Y) : ℝ) * ((1 - (T:ℝ) / Fintype.card Y) * Fintype.card (Pt m X O → Y)) ≤
      (Fintype.card (Fin m → Y) : ℝ) * ((univ.filter fun G : Pt m X O → Y =>
        (Sc.V (W.pub ω) (pinsOf W G ω) (((greedyAdv Sc θ capT g ω₀) (W.pub ω, pinsOf W G ω)).run
          (fun i => W.st i ω) G)).run G = true).card : ℝ) := by
    calc _ = ((1:ℝ) - (T:ℝ) / Fintype.card Y) * ((Fintype.card (Fin m → Y) : ℝ) * Fintype.card (Pt m X O → Y)) := by ring
      _ ≤ _ := key
  exact le_of_mul_le_mul_left key' hcp

end
end LowerBounds.Votes.Cert
