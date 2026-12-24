import Gyre.Records.Quantum.Proof.Defs
import Gyre.Records.Proof.SplitApart
/-! # Link keys and ciphertexts differ, except with the chance of a clash for each pair -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Function Prog Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open Gyre.Keyed (dist_bind dist_pure dist_each)
open scoped ENNReal
variable {α : Type} {n : ℕ}

theorem mean_each_one (l : Fin n → PMF α) (i : Fin n) (g : α → ℝ≥0∞) : mean (each n l) (fun v => g (v i)) = mean (l i) g := by
  rw [mean_each_update l i]; simp
theorem mean_each_two (l : Fin n → PMF α) {i j : Fin n} (h : i ≠ j) (g : α → α → ℝ≥0∞) :
    mean (each n l) (fun v => g (v i) (v j)) = mean (l i) fun a => mean (l j) fun b => g a b := by
  rw [mean_each_update _ i]
  refine mean_congr _ fun a _ => ?_
  rw [mean_each_update _ j]
  simp [update_of_ne h, update_of_ne h.symm]
theorem mean_grid {m : ℕ} (l : Fin n → PMF α) (t t' : Fin m) {i j : Fin n} (h : i ≠ j) (g : α → α → ℝ≥0∞) :
    mean (each m fun _ => each n l) (fun L => g (L t i) (L t' j)) = mean (l i) fun a => mean (l j) fun b => g a b := by
  by_cases e : t = t'
  · subst e
    exact (mean_each_one (fun _ => each n l) t fun v => g (v i) (v j)).trans (mean_each_two l h g)
  · rw [mean_each_two (fun _ => each n l) e fun u v => g (u i) (v j)]
    simp only [mean_each_one l j]
    exact mean_each_one l i fun a => mean (l j) (g a)
theorem links_apart (p : Setup) (π : Primitives) : mean (Env.closed.law (seeds (n := p.N) π))
    (fun z => Common.ind (¬ ∀ t b t' b', (z.link t b).1 = (z.link t' b').1 → b = b')) ≤ ENNReal.ofReal (linked π ^ 2 * cross π) := by
  have e : Env.closed.law (seeds (n := p.N) π) = Keyed.dist (seeds π) := Env.law_fixed _ _
  have c : ENNReal.ofReal (cross π) = mean (Keyed.dist π.kem.keygen) fun a => mean (Keyed.dist π.kem.keygen) fun b =>
      mean (Keyed.dist (π.kem.encaps a.1)) fun c => mean (Keyed.dist (π.kem.encaps b.1)) fun d => Common.ind (c.1 = d.1) := by
    rw [cross, Keyed.pr_closed, ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]
    simp only [dist_bind, mean_bind, dist_pure, mean_pure]
  have one (y : (Tag π.seats × Slot π) × Tag π.seats × Slot π) : mean (Keyed.dist (seeds (n := p.N) π))
      (fun z => Common.ind (y.1.2 ≠ y.2.2 ∧ (z.link y.1.1 y.1.2).1 = (z.link y.2.1 y.2.2).1)) ≤ ENNReal.ofReal (cross π) := by
    by_cases h : y.1.2 = y.2.2
    · exact mean_le _ fun z _ => (ind_neg fun a => a.1 h).trans_le zero_le
    simp only [seeds, dist_bind, mean_bind, dist_pure, mean_pure, mean_const, dist_each, ne_eq, h, not_false_eq_true, true_and]
    rw [c, ← mean_each_two (fun _ => Keyed.dist π.kem.keygen) h]
    exact le_of_eq (congrArg _ (funext fun k => mean_grid (fun b => Keyed.dist (π.kem.encaps (k b).1)) _ _ h fun c d => Common.ind (c.1 = d.1)))
  rw [e]
  calc _ ≤ mean (Keyed.dist (seeds (n := p.N) π)) fun z => Common.ind (∃ y ∈ (univ : Finset ((Tag π.seats × Slot π) × Tag π.seats × Slot π)),
        y.1.2 ≠ y.2.2 ∧ (z.link y.1.1 y.1.2).1 = (z.link y.2.1 y.2.2).1) := mean_ind_mono _ fun z _ h => by
        push Not at h
        obtain ⟨t, b, t', b', a₁, a₂⟩ := h
        exact ⟨((t, b), t', b'), mem_univ _, a₂, a₁⟩
    _ ≤ ∑ _y : (Tag π.seats × Slot π) × Tag π.seats × Slot π, ENNReal.ofReal (cross π) :=
        (mean_ind_exists_le _ _ _).trans (sum_le_sum fun y _ => one y)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, sum_const, nsmul_eq_mul]
        congr 1
        simp only [card_univ, Fintype.card_prod, Fintype.card_fin, linked]
        push_cast; ring
theorem apart_le (p : Setup) (π : Primitives) : mean (Env.closed.law (seeds (n := p.N) π)) (fun z => Common.ind (¬ Apart z)) ≤
    ENNReal.ofReal (π.slots ^ 2 * π.clash) + ENNReal.ofReal (linked π ^ 2 * cross π) :=
  (mean_mono _ fun _ _ => (ind_mono not_and_or.1).trans (ind_or_le _ _)).trans
    ((mean_add _ _ _).trans_le (add_le_add (seeds_apart p π) (links_apart p π)))
end Gyre.Records.Typed.Lifted
