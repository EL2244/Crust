import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Keygen.Whole.Proof.Laws.TieCut
/-! # Key generation: the errors of all groups, with the three seed rows drawn apart -/
noncomputable section
namespace Graupel.Keygen.Whole.Tie
open Classical Finset Function Common Common.Lattice Matrix
open scoped ENNReal

theorem length_sk : rowsUnderSk.length = 42 := by decide +kernel
theorem length_ok : rowsUnderOk.length = 6 := by decide +kernel
attribute [local irreducible] rowsUnderSk rowsUnderOk
/-- The group of seed row b, and the number of a seed row among the three. -/
def seedGroup (b : Fin 3) : Group := .sk ⟨33 + b, by rw [length_sk]; omega⟩
def seedNumber (g : Group) : Fin 3 := .ofNat _ (g.number - 51)
theorem number_seedGroup (b : Fin 3) : (seedGroup b).number = 51 + b := by
  simp only [seedGroup, Group.number]; split_ifs <;> omega
theorem seedGroup_number {g : Group} (h : g.Seed) : seedGroup (seedNumber g) = g := by
  have := length_sk
  have := length_ok
  cases g <;> simp only [Group.Seed, Group.number] at h
  · next i =>
    refine congrArg Group.sk (Fin.ext ?_)
    simp only [seedNumber, Group.number, Fin.val_ofNat]
    split_ifs at h ⊢ <;> omega
  all_goals omega
theorem seed_seedGroup (b : Fin 3) : (seedGroup b).Seed := by rw [Group.Seed, number_seedGroup]; omega
theorem seedNumber_group (b : Fin 3) : seedNumber (seedGroup b) = b := by
  rw [seedNumber, number_seedGroup]; exact Fin.ext (by rw [Fin.val_ofNat]; omega)
theorem group_seed (b : Fin 3) : group (51 + b) = some (seedGroup b) := by
  have h : ∃ g : Group, g.number = 51 + b := ⟨_, number_seedGroup b⟩
  rw [group, dif_pos h, ← seedGroup_number (g := h.choose) (by rw [Group.Seed, h.choose_spec]; omega), seedNumber, h.choose_spec]
  exact congrArg _ (congrArg _ (Fin.ext (by rw [Fin.val_ofNat]; omega)))

theorem errors (P : Public) (c : Group → Fin 4 × Fin 15360 → ℝ) (G : Errors → ℝ≥0∞) :
    mean (indep fun g => splitErrors P g (c g)) G =
      mean (indep fun g : Group => if g.Seed then pure 0 else rest (groupPrecision P g) (fun _ => 3.2) (c g)) fun r =>
      mean (indep fun g : Group => if g.Seed then pure 0 else partsOf (gauss 3.2)) fun u =>
      mean (indep fun b : Fin 3 => (group (51 + b)).elim (pure 0) fun g => seedValues (groupPrecision P g) (c g)) fun v =>
      mean (each 3 fun _ => partsOf (gauss 3.2)) fun e =>
        G fun g => if g.Seed then v (seedNumber g) + partsMul tp (e (seedNumber g)) else u g + fun a k => r g (a, k) := by
  have e (g : Group) : splitErrors P g (c g) = if g.Seed then
      ((group (51 + seedNumber g)).elim (pure 0) fun g => seedValues (groupPrecision P g) (c g)).bind fun v =>
        (partsOf (gauss 3.2)).map (v + partsMul tp ·)
      else (if g.Seed then pure 0 else rest (groupPrecision P g) (fun _ => 3.2) (c g)).bind fun r =>
        (if g.Seed then pure 0 else partsOf (gauss 3.2)).map (· + fun a k => r (a, k)) := by
    rw [splitErrors]
    split
    · next h => rw [group_seed, seedGroup_number h]; rfl
    · exact congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure (add_comm ..)))
  simp only [e]
  rw [piece seed_seedGroup seedNumber_group (fun _ => seedGroup_number) fun b : Fin 3 =>
    ((group (51 + b)).elim (pure 0) fun g => seedValues (groupPrecision P g) (c g)).bind fun v =>
      (partsOf (gauss 3.2)).map (v + partsMul tp ·)]
  simp only [indep_bind, indep_map, mean_bind, mean_map, indep_each fun _ : Fin 3 => partsOf (gauss 3.2)]
end Graupel.Keygen.Whole.Tie
