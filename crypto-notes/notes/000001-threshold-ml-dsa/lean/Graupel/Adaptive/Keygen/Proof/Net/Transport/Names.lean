import Graupel.Adaptive.Keygen.Proof.Net.Plan
/-! # The same names in two setups: each map is inverse to itself -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Net
open Classical Finset Function Common
open Moulin.Engine (Crs Coins Body Relation Part Field Column Slot)
variable {N : ℕ} {C C' C'' : Finset Party}

def slot : Slot (setup N C) → Slot (setup N C')
  | .ph k => .ph k | .sk => .sk | .uk => .uk | .e0 r => .e0 r | .e1 r => .e1 r | .rk j i => .rk j i | .e2 j i => .e2 j i | .e3 g => .e3 g
@[simp] theorem relation_relation (l : Relation (setup N C)) : relation (relation (C' := C') l) = relation (C' := C'') l := by cases l <;> rfl
@[simp] theorem part_part (l : Part (setup N C)) : part (part (C' := C') l) = part (C' := C'') l := by cases l <;> rfl
@[simp] theorem column_column (l : Column (setup N C)) : column (column (C' := C') l) = column (C' := C'') l := by cases l <;> rfl
@[simp] theorem slot_slot (l : Slot (setup N C)) : slot (slot (C' := C') l) = slot (C' := C'') l := by cases l <;> rfl
@[simp] theorem field_field (l : Field (setup N C)) : field (field (C' := C') l) = field (C' := C'') l := by
  cases l <;> simp only [field, relation_relation, part_part]
@[simp] theorem relation_self (l : Relation (setup N C)) : relation l = l := by cases l <;> rfl
@[simp] theorem part_self (l : Part (setup N C)) : part l = l := by cases l <;> rfl
@[simp] theorem column_self (l : Column (setup N C)) : column l = l := by cases l <;> rfl
@[simp] theorem slot_self (l : Slot (setup N C)) : slot l = l := by cases l <;> rfl
@[simp] theorem field_self (l : Field (setup N C)) : field l = l := by cases l <;> simp only [field, relation_self, part_self]
@[simp] theorem body_body (b : Body (setup N C)) : body (body (C' := C') b) = body (C' := C'') b := by
  simp only [body, comp_def, field_field]
@[simp] theorem body_self (b : Body (setup N C)) : body b = b := by simp only [body, comp_def, field_self]
@[simp] theorem coins_coins (x : Coins (setup N C)) : coins (coins (C' := C') x) = coins (C' := C'') x := by
  simp only [coins, column_column]
@[simp] theorem coins_self (x : Coins (setup N C)) : coins x = x := by simp only [coins, column_self]
@[simp] theorem string_string (s : Crs (setup N C)) : string (string (C' := C') s) = string (C' := C'') s := rfl
@[simp] theorem string_self (s : Crs (setup N C)) : string s = s := rfl
theorem body_empty : body ({} : Body (setup N C)) = ({} : Body (setup N C')) := rfl
theorem coins_none : coins ((0, 0, 1, 0) : Coins (setup N C)) = ((0, 0, 1, 0) : Coins (setup N C')) := rfl
theorem body_injective : Injective (body : Body (setup N C) → Body (setup N C')) :=
  LeftInverse.injective (g := body) fun b => (body_body b).trans (body_self b)
variable (N C C')
def relationE : Relation (setup N C) ≃ Relation (setup N C') := ⟨relation, relation, fun l => by simp, fun l => by simp⟩
def partE : Part (setup N C) ≃ Part (setup N C') := ⟨part, part, fun l => by simp, fun l => by simp⟩
def slotE : Slot (setup N C) ≃ Slot (setup N C') := ⟨slot, slot, fun l => by simp, fun l => by simp⟩
def fieldE : Field (setup N C) ≃ Field (setup N C') := ⟨field, field, fun l => by simp, fun l => by simp⟩
def coinsE : Coins (setup N C) ≃ Coins (setup N C') := ⟨coins, coins, fun l => by simp, fun l => by simp⟩
/-- A uniform toss in one setup is a uniform toss in the other. -/
theorem unif_coins : (unif (Coins (setup N C))).map coins = unif (Coins (setup N C')) := unif_map_equiv (coinsE N C C')
end Graupel.Adaptive.Keygen.Net
