import FoldStatements
import LatticeFold.Cheats
/-! Statements that test the computational hypotheses of the extraction theorem and the type of provers. -/
open Finset QuantumRewinding
noncomputable section
namespace LatticeFold
open Classical Sets Run
variable {F : Type} [Field F] [Fintype F]

/-- The cheating prover, with the amplifications set as in the four-round form at b = 1. -/
def tunedCheat (F : Type) [Field F] [Fintype F] (dig : Bool) := cheatRun (F := F) dig (1 / (256 * 72)) (1 / 768)
  ((8 * Fintype.card Unit * (1 / (2560 * (1 : ℕ)) / (4 * ((2 : ℕ) + 1) * ((2 : ℕ) + ((3 : ℕ) + 1))))) ^ 2) (1 / (2560 * (1 : ℕ)))

/-- The computational hypotheses cannot be dropped. In both protocols the other hypotheses of the four-round form hold
at b = 1, and a classical prover with two queries is always accepted though nothing is a witness. -/
theorem computational_needed (hF : 2 ^ 40 ≤ Fintype.card F) (dig : Bool) :
    Tuned (fun _ : Unit => tunedCheat F dig) 2 (1 / (256 * 72)) (1 / 768) (1 / (2560 * (1 : ℕ))) ∧
    (1 / Fintype.card F : ℝ) / Fintype.card Unit ≤ 1 / (2560 * (1 : ℕ) * 72) ∧
    16 * (16 * Real.log (2 * √(768 / 1)) * √(72 / 1) + 2) ^ 2 * ∑ _ : Fin 3, (1 / Fintype.card F : ℝ) ≤ 1 ∧
    (tunedCheat F dig).fail = 1 ∧
    ¬ Hard (fun _ : Unit => 1) (fun _ => tunedCheat F dig) (1 / 2 ^ 12) (1 / 2 ^ 10) (1 / 2 ^ 15) (1 / 2 ^ 9) (√1 / 8) := by
  have t : Tuned (fun _ : Unit => tunedCheat F dig) 2 (1 / (256 * 72)) (1 / 768) (1 / (2560 * (1 : ℕ))) :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  have f : (tunedCheat F dig).fail = 1 := cheat_fail ..
  refine ⟨t, (cheat_stat hF).1, (cheat_stat hF).2, f, fun h => ?_⟩
  have := extraction_four (wK := fun _ : Unit => 1) (fun _ => zero_le_one) (by simp) rfl ⟨le_rfl, by norm_num⟩ one_pos le_rfl
    (a := 72) (by norm_num) t (cheat_stat hF).1 (cheat_stat hF).2 h
  simp only [mean, univ_unique, sum_singleton, one_mul, f] at this
  norm_num at this

/-- With the zero commitment the reductions for digests have no advantage, so it is the hypotheses on responses and
views that fail. With digests that accept every message it is the other way round. -/
theorem which_fails :
    ((∀ t (g : Game ℂ (tunedCheat F false).X F F), gap (fun _ : Unit => 1) (fun _ => (tunedCheat F false).P.valid t) (fun _ => g) 1 = 0) ∧
      (tunedCheat F false).collide = 0) ∧
    gap (fun _ : Unit => 1) (fun _ => (tunedCheat F true).P.validZ) (fun _ => (tunedCheat F true).gameResp) 1 = 0 ∧
      ∀ T₀ T₁, (tunedCheat F true).viewGame T₀ T₁ viewOf = (tunedCheat F true).viewGame T₀ T₁ fun _ => () := by
  have u : ∀ t d m m', (tunedCheat F false).P.valid t d m → (tunedCheat F false).P.valid t d m' → m = m' :=
    fun _ _ _ _ p q => (p.resolve_left Bool.false_ne_true).symm.trans (q.resolve_left Bool.false_ne_true)
  refine ⟨⟨fun t _ => gap_zero fun _ => u t, ?_⟩, gap_zero fun _ _ _ _ p q => p.2.trans q.2.symm, fun _ _ =>
    sum_congr rfl fun l _ => ?_⟩; swap
  · refine Adv.congr _ (fun j _ u x y p q => iff_of_true ?_ rfl) _
    exact ((tunedCheat F true).P.com_view p).trans ((tunedCheat F true).P.com_view q).symm
  have : ∀ a m, ¬ (tunedCheat F false).P.Collide a m := fun a m h =>
    h.elim (fun h => h.2.2 (u _ _ _ _ h.2.1 h.1)) fun h => h.2.2 (u _ _ _ _ h.2.1 h.1)
  exact sum_eq_zero fun a _ => sum_eq_zero fun _ _ => if_neg (this _ _)

/-- A query may be in superposition. For any protocol, any two points and any bit of a cell, some prover with one
query ends with the exclusive or of that bit at the two points. -/
theorem superposition_query (𝕊 : Sets) (y : Bool → 𝕊.Pt) (inj : Function.Injective y) (bit : 𝕊.Val → Bool) :
    ∃ 𝒜 : QuantumRewinding.Adv Bool 𝕊.Pt 𝕊.Val, 𝒜.q = 1 ∧
      ‖pj (fun b : Bas Bool 𝕊.Pt 𝕊.Val => b.1 = xor (bit (b.2 (y false))) (bit (b.2 (y true)))) 𝒜.φ‖ ^ 2 = 1 :=
  ⟨twoPoints y inj bit, rfl, twoPoints_wins y inj bit⟩
end LatticeFold
