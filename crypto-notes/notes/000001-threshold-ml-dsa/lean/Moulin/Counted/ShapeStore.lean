import Cost.Proof.LogicParts
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Cost.Val
open Cost.Data (code)
variable {α β : Type} {v w : Val} {b m m' m'' s D D' : ℕ} {r r' : Rep β}

class Narrow' (r : Rep β) (s : outParam ℕ) : Prop where out : ∀ y w, r y w → w.size ≤ s
instance [Data β] : Narrow' (sized b : Rep β) b := ⟨fun _ _ h => h.2⟩
instance [h : Narrow' r s] : Narrow' (maybe r) (s + 3) := ⟨fun o w g => by
  cases o with
  | none => obtain rfl : w = num 0 := g; simp [Val.size]
  | some y => cases w with
    | num => exact absurd g.1 (by simp [fst])
    | pair x z => obtain rfl : x = num 1 := g.1; exact size_tag le_rfl (h.out y _ g.2)⟩
end Cost
