import LargeTables.Witness.Plan
import MoulinTables.Proof.Engine.Circuits

/-! # The alias table of the specification for a coefficient of the key -/
noncomputable section
namespace LargeTables.Witness.Gates
open Common Finset Classical LargeTables.Run
open MoulinCores.Run MoulinCores.Run.Tables MoulinCores.Circuits MoulinTables.Run.Kit
open scoped ENNReal

/-- The cells (a, 7) three times, (a, 8) three times, (a, 7), (b, 8), (0, 8), (0, 0), …, (0, 6), for a and b nearest to 2^40 7/9 and 2^40 8/9. -/
def keeps (j : Fin 16) : ℕ := if j.val < 7 then 855175710492 else if j.val = 7 then 977343669134 else 0
def others (j : Fin 16) : Fin 16 := ![7, 7, 7, 8, 8, 8, 7, 8, 8, 0, 1, 2, 3, 4, 5, 6] j
theorem keeps_lt (j : Fin 16) : keeps j < 2 ^ 40 := by unfold keeps; split_ifs <;> norm_num
def table : Table 15 40 := ⟨fun j => ⟨keeps j, keeps_lt j⟩, others⟩
theorem nearest : MoulinCores.nearest (2 ^ 40 * 7 / 9) = 855175710492 ∧ MoulinCores.nearest (2 ^ 40 * 8 / 9) = 977343669134 := by
  constructor <;> rw [MoulinCores.nearest, Nat.floor_eq_iff (by norm_num)] <;> norm_num
theorem masses : ∀ l : Fin 16, keeps l + ∑ j with others j = l, (2 ^ 40 - keeps j) ≤ 1954687338270 := by decide +kernel
theorem pick_le (ω : Pick 4 40) : (table.pick ω).val ≤ 8 := by
  have a : ∀ j : Fin (15 + 1), (table.other j).val ≤ 8 ∧ (0 < (table.keep j).val → j.val ≤ 8) := by decide +kernel
  unfold Table.pick
  simp only []
  split_ifs with h
  exacts [(a _).2 (Nat.zero_lt_of_lt h), (a _).1]

def names : Names (Fin (4 + 40) ⊕ (Big 4 ⊕ Fin 40)) 4 40 := partNames (fun y => finSumFinEquiv y) id
@[reducible] def gates : Circuit Unit (Fin (4 + 40)) := { Gate := Big 4 ⊕ Fin 40, layer := partLayer, depth := 44, form := partForm names table }
theorem layered : gates.Layered := fun y => have := part_bounds (by norm_num) y
  ⟨this.1, this.2.le, part_reads (layer := partLayer) (g := id) (fun _ => rfl) _ y⟩
@[reducible] def key : KeyGates := ⟨4 + 40, gates, names.chosenForm table 0⟩
def sources : (Fin (4 + 40) → Bit) ≃ Pick 4 40 := (Equiv.arrowCongr finSumFinEquiv.symm (.refl _)).trans (Equiv.sumArrowEquivProdArrow ..)
theorem value_eq (b : Fin (4 + 40) → Bit) : key.value b = table.pick (sources b) := by
  have gate := Circuit.gate_value layered () b
  have c (i) : (names.chosenForm table 0 i).value () (gates.wires () b) = table.chosen (sources b) i :=
    (Names.value_chosen (fun S => gate (.inl S)) (fun i => gate (.inr i)) _ i).trans (by rw [Lin.value_zero, add_zero]; rfl)
  rw [← table.number_chosen (a := 4) rfl]
  exact congrArg number (funext c)

/-- **The alias table of the specification,** on 44 fair bits and 51 gates, gives masses on 0 to 8 of at most (1 + 2^-39)/9 each. -/
theorem key_ok : key.Ok ∧ key.drawn = 44 ∧ key.gates.Within 51 44 128 128 ∧ ∀ i, (key.out i).Small 1 16 := by
  refine ⟨⟨layered, fun b => value_eq b ▸ pick_le _, fun v => ?_⟩, rfl, ⟨?_, le_rfl, part_small _ _ (by norm_num)⟩, Names.small_chosen (Nat.zero_le _)⟩
  · rw [← mean_ind_eq, mean_map]
    simp only [value_eq]
    rw [mean_unif_congr sources fun ω => ind ((table.pick ω).val = v), table.mean_pick (a := 4) rfl fun j => ind (j.val = v)]
    by_cases h : v < 16
    · have e : (fun j : Fin 16 => ind (j.val = v)) = fun j => ind (j = ⟨v, h⟩) := funext fun j => congrArg ind (propext ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩)
      rw [e, mean_ind_eq, MoulinCores.CoinCheck.aliasDraw_apply 40 _ _ fun j => (table.keep j).2.le, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast, div_le_iff₀ (by norm_num)]
      refine (Nat.cast_le.2 (le_of_eq_of_le (by congr!) (masses ⟨v, h⟩))).trans (by norm_num)
    · rw [(mean_ind_eq_zero _ fun j : Fin (15 + 1) => j.val = v).2 fun j _ e => h (e ▸ j.2)]; norm_num
  · refine (Fintype.card_congr (.refl (Big 4 ⊕ Fin 40))).trans_le ?_
    simp only [Fintype.card_sum, card_big, Fintype.card_fin]; norm_num

end LargeTables.Witness.Gates
