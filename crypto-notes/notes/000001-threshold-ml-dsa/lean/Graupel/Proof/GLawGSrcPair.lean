import Graupel.Proof.Rejection.KhinBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

namespace SrcB

def blk (e : ι ≃ P × Q) (ε : ι → Bool) (p : P) : Q → Bool := fun q => ε (e.symm (p, q))

lemma avg_prod (e : ι ≃ P × Q) (f : P → (Q → Bool) → ℝ) :
    Graupel.Rejection.Abstract.average (fun ε : ι → Bool => ∏ p, f p (blk e ε p)) = ∏ p, Graupel.Rejection.Abstract.average (f p) := by
  let E : (ι → Bool) ≃ (P → Q → Bool) :=
    (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry P Q Bool)
  have hE : ∀ ε, E ε = blk e ε := fun ε => by
    funext p q; simp [E, blk, Equiv.arrowCongr_apply]
  have hc : Fintype.card ι = Fintype.card P * Fintype.card Q := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  unfold Graupel.Rejection.Abstract.average
  have s1 : ∑ ε : ι → Bool, ∏ p, f p (blk e ε p) = ∑ g : P → Q → Bool, ∏ p, f p (g p) := by
    rw [← E.sum_comp]
    refine sum_congr rfl fun ε _ => ?_
    rw [hE]
  rw [s1, ← Fintype.piFinset_univ, ← prod_univ_sum, hc, mul_comm, pow_mul,
    ← Finset.card_univ (α := P), ← prod_const, ← prod_div_distrib]

noncomputable def law (e : ι ≃ P × Q) (φp : P → (Q → Bool) → ℝ) (h0 : ∀ p s, 0 ≤ φp p s)
    (h1 : ∀ p, Graupel.Rejection.Abstract.average (φp p) = 1) : Signs ι where
  φ ε := ∏ p, φp p (blk e ε p)
  nonneg ε := prod_nonneg fun p _ => h0 p _
  mean := by rw [avg_prod]; exact prod_eq_one fun p _ => h1 p

lemma avg_sq (e : ι ≃ P × Q) (φp : P → (Q → Bool) → ℝ) (h0 : ∀ p s, 0 ≤ φp p s)
    (h1 : ∀ p, Graupel.Rejection.Abstract.average (φp p) = 1) :
    Graupel.Rejection.Abstract.average (fun ε => ((law e φp h0 h1).φ ε - 1) ^ 2) = ∏ p, Graupel.Rejection.Abstract.average (fun s => φp p s ^ 2) - 1 := by
  have hm := (law e φp h0 h1).mean
  have hsq : Graupel.Rejection.Abstract.average (fun ε => (law e φp h0 h1).φ ε ^ 2) = ∏ p, Graupel.Rejection.Abstract.average (fun s => φp p s ^ 2) := by
    have := avg_prod e (fun p s => φp p s ^ 2)
    simp only [law, ← prod_pow]
    exact this
  have e1 : (fun ε => ((law e φp h0 h1).φ ε - 1) ^ 2) =
      fun ε => (law e φp h0 h1).φ ε ^ 2 + (-2) * (law e φp h0 h1).φ ε + 1 := by
    funext ε; ring
  rw [e1, Khin.avg_add, Khin.avg_add, Khin.avg_mul, Khin.avg_const, hm, hsq]
  ring

lemma prod_dev {s : Finset P} {a : P → ℝ} {lo hi : ℝ} (hlo : 0 ≤ lo) (hlo1 : lo ≤ 1) (hhi : 1 ≤ hi)
    (h : ∀ p ∈ s, lo ≤ a p ∧ a p ≤ hi) :
    |∏ p ∈ s, a p - 1| ≤ max (hi ^ s.card - 1) (1 - lo ^ s.card) := by
  have u : ∏ p ∈ s, a p ≤ hi ^ s.card := by
    rw [← prod_const]; exact prod_le_prod₀ (fun p hp => hlo.trans (h p hp).1) fun p hp => (h p hp).2
  have l : lo ^ s.card ≤ ∏ p ∈ s, a p := by
    rw [← prod_const]; exact prod_le_prod₀ (fun _ _ => hlo) fun p hp => (h p hp).1
  rw [abs_le]
  constructor
  · have := le_max_right (hi ^ s.card - 1) (1 - lo ^ s.card); linarith
  · have := le_max_left (hi ^ s.card - 1) (1 - lo ^ s.card); linarith

end SrcB

end Mldsa.LawG.Ad
