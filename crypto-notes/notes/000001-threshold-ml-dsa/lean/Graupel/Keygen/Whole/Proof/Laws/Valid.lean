import Graupel.Keygen.Whole.Proof.Laws.Seeds
import Graupel.Proof.RowsSlots
/-! # Key generation: the choice of the reduction is valid -/
noncomputable section
namespace Graupel.Keygen.Whole
open Finset Function Common Matrix
open Graupel.Proof
open Rows (mu Blocks keyOf)
attribute [local irreducible] rowsUnderSk rowsUnderOk
namespace Classes

theorem mu_add_times (r u : Zeta5) : mu (r + zeta5Mul tp u) = mu r := (Rows.mu_eq_iff ..).2 fun i => by
  rw [show zeta5Mul tp u = _ from Rows.times_TP u]
  fin_cases i <;> simp [Rows.weight, Fin.sum_univ_four] <;> omega
/-- The points of the classes and their residues match one to one. -/
theorem mu_point : Bijective fun y => mu (Seeds.point y) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun y y' e => ?_, by simp [ZP, P]⟩
  obtain ⟨u, hu⟩ := Rows.multiple_of_mu e
  refine congrArg Prod.fst (Seeds.point_tile.1 (a₁ := (y, 0)) (a₂ := (y', u)) ?_)
  simp only [mulVec_zero, add_zero, Cosets.matrix_mulVec, ← hu, add_sub_cancel]
theorem indep_unif {κ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [Nonempty α] :
    (indep fun _ : κ => unif α) = unif (κ → α) := by
  ext z
  simp [indep_apply, PMF.uniformOfFintype_apply, ENNReal.inv_pow]
/-- The residues of the seed values of one row are uniform. -/
theorem row (Q c) : (seedValues Q c).map Rows.blocks = unif Blocks := by
  have one (r : Fin 15360 → Fin 769 × Fin 769) (u : Fin 4 × Fin 15360 → ℤ) :
      Rows.blocks ((fun a k => Seeds.point (r k) a) + partsMul tp fun a k => u (a, k)) = fun k => mu (Seeds.point (r k)) :=
    funext fun k => mu_add_times _ _
  simp only [Seeds.seedValues_eq, PMF.map_bind, PMF.map_comp, comp_def, one]
  refine (congrArg _ (funext fun r => PMF.map_const ..)).trans ((PMF.bind_pure_comp ..).trans ?_)
  rw [← Seeds.indep_map (fun _ => unif _) fun _ y => mu (Seeds.point y), ← indep_unif]
  exact congrArg _ (funext fun _ => unif_map_equiv (.ofBijective _ mu_point))
theorem seeds {p : Fin 3 → PMF Parts} (h : ∀ b, (p b).map Rows.blocks = unif Blocks) :
    (indep p).map (fun v => seedOf (0, v)) = unif GeneratorSeed := by
  have e : (fun v => seedOf (0, v)) = keyOf ∘ fun v b => Rows.blocks (v b) := funext fun v => Rows.key_eq _
  rw [e, ← PMF.map_comp, ← Seeds.indep_map p fun _ => Rows.blocks, funext h, indep_unif]
  exact unif_map_equiv (.ofBijective _ Rows.keyOf_bijective)
/-- Each seed row has a group. -/
theorem group_seed (b : Fin 3) : ∃ g, group (51 + b) = some g := by
  have len : rowsUnderSk.length = 42 := by decide +kernel
  exact ⟨_, dif_pos ⟨.sk ⟨33 + b, by omega⟩, by simp only [Group.number]; split_ifs <;> omega⟩⟩
end Classes

attribute [local irreducible] group places hinted rest seedValues groupPrecision precision indep gaussVec in
theorem valid : Valid := fun P p hp => by
  simp only [prepare, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hp
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hp
  dsimp only
  refine ⟨fun k => abs_sub_round _, Classes.seeds fun b => ?_⟩
  obtain ⟨g, hg⟩ := Classes.group_seed b
  rw [hg]
  exact Classes.row ..
end Graupel.Keygen.Whole
