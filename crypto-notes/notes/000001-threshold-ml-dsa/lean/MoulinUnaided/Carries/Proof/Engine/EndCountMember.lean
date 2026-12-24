import Moulin.Proof.Engine.EndCountMember
import MoulinUnaided.Carries.Proof.Engine.EndPlan
noncomputable section
namespace Moulin.Engine.End
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β : Type} {κ : Dist → ℝ≥0∞}

theorem cost_productsC (D : Scene G) (j : Party G) (y : (Fin 192 → O) × (Fin 192 → Cell → Fq)) (pr : Fin 3 → Fin 256 → ℤ) :
    cost κ (D.productsC j y pr).run ≤ 0 :=
  zero_bind (cost_run_guard _).le fun _ => zero_bind (cost_fly _ _ _ _) fun _ =>
    zero_bind (cost_run_guard _).le fun _ => (cost_run_pure _).le

theorem cost_frontC (D : Scene G) (j : Party G) (x : FirstDraws G) (m : Field G → O) :
    cost κ (D.frontC j x m).run ≤ 32768 * κ (.wide 13 28143753123) + 3145728 * κ (.wide 45 0) :=
  le_trans (cost_run_bind_le (cost_fly _ _ _ _) fun ⟨_, D⟩ =>
    cost_run_bind_le (cost_run_liftM_le (cost_family_le fun _ => cost_family_le fun _ => cost_elt_le (cost_draw _).le))
      fun ga => cost_run_bind_le cost_toss fun _ => cost_run_bind_le (cost_fly _ _ _ _) fun ⟨r2, D⟩ =>
    cost_run_bind_le (cost_run_guard _).le fun _ => cost_run_bind_le (cost_run_liftM_le (cost_unif _).le) fun u =>
    cost_run_bind_le (cost_run_liftM_le (cost_family_le fun _ => cost_elt_le (cost_draw _).le)) fun pm =>
    cost_run_bind_le (cost_productsC _ _ _ _) fun ⟨r3, D⟩ => cost_run_bind_le (b2 := 0) (cost_middle _ _ _ _ _ _)
      fun ⟨kept, D⟩ => (cost_run_pure _).le) (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.div_one, Nat.cast_ofNat, zero_add, add_zero]
    exact le_of_eq (by ring))
theorem cost_memberC (D : Scene G) (j : Party G) (x : FirstDraws G) :
    cost κ (D.partyC j x).run ≤ 32768 * κ (.wide 13 28143753123) + 3145728 * κ (.wide 45 0) + 121344 * κ (.wide 3 0) +
      32768 * κ (.wide 15 881438214802) :=
  le_trans (cost_run_bind_le (cost_frontC _ _ _ _) fun F =>
    cost_run_bind_le (cost_run_liftM_le (cost_secrets j (.wide 3 0))) fun ⟨mw, me⟩ =>
    cost_back F j x _ mw me cost_toss) (le_of_eq (by ring))

theorem countsC : CountsC := fun κ G D j =>
  le_trans (add_le_add (cost_drawn j) (iSup_le fun x => cost_memberC D j x)) (le_of_eq (by unfold total; ring))
end Moulin.Engine.End
