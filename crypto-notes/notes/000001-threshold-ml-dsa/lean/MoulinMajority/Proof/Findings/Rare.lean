import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Proof.Packed.SizeForms
noncomputable section
namespace MoulinMajority.Find
open Classical Finset
open Common (mean)
open scoped ENNReal
variable {α : Type}

theorem lookup_some_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {p : α × β} (h : p ∈ l) :
    (l.lookup p.1).isSome := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [List.lookup]
    · simp only [List.lookup]
      split <;> simp_all

end MoulinMajority.Find
