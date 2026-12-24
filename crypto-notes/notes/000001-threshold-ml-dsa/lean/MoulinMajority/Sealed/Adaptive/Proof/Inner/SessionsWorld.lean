import MoulinMajority.Sealed.Adaptive.Proof.Inner.SessionsSys
/-! # Pairs of parties -/
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Function
variable {G : Setup} {α β : Type}
theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem lookup_keys [BEq α] [LawfulBEq α] (K : α → β) {l : List α} {p} (h : p ∈ l) : (l.map fun p => (p, K p)).lookup p = some (K p) := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    by_cases c : p = q
    · simp [c]
    · rw [List.map_cons, List.lookup_cons, beq_false_of_ne c]; exact ih ((List.mem_cons.1 h).resolve_left c)
end MoulinMajority.Adaptive.Sessions
