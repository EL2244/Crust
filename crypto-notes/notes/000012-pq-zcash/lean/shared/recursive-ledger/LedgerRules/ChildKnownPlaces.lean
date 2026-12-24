import LedgerRules.ChildPlaceTerms
/-! Every place is empty or one of those listed with the terms at each place. -/
namespace LedgerRules.ChainCircuits.ChildWeights
def Known (l q k : Nat) : Prop := (l < 13 ∧ q < 4 ∧ k < 4) ∨ (l < 14 ∧ q = 4 ∧ k < 4) ∨ (l < 14 ∧ q = 6 ∧ k = 0) ∨ (l = 14 ∧ q < 2 ∧ k < 4) ∨
  (l = 11 ∧ q = 7) ∨ (l = 15 ∧ q = 1 ∧ k < 5) ∨ (12 ≤ l ∧ q = 7 ∧ k < 4) ∨ (l < 8 ∧ q = 5 ∧ k < 5) ∨ (8 ≤ l ∧ q = 5 ∧ k = 0) ∨
  (l < 8 ∧ q = 7 ∧ k < 2) ∨ (8 ≤ l ∧ l < 11 ∧ q = 7) ∨ (l = 15 ∧ q = 6 ∧ k < 4) ∨ (l = 15 ∧ q = 3 ∧ k < 4) ∨
  (l = 15 ∧ q = 0 ∧ k < 5) ∨ (l = 15 ∧ q = 2 ∧ k = 0)
instance : Decidable (Known l q k) := by unfold Known; infer_instance
/-- B and C terms sit at known places; a place with an A term and Out has its four weights known -/
theorem known : ∀ e ∈ terms, if e.1 < 1024 then (e.1 / 8 % 8 ≤ 4 → ∀ k < 4, Known (e.1 / 64) (e.1 / 8 % 8) k)
    else Known (e.1 / 64 % 16) (e.1 / 8 % 8) (e.1 % 8) := by decide +kernel
theorem q9 : P3 15 2 0 [] [] [wd 275 2] := by decide +kernel
theorem pl_nil {t l q k} (h : ∀ e ∈ terms, e.1 ≠ ((t*16 + l)*8 + q)*8 + k) : pl t l q k = [] := by
  simp only [pl, List.map_eq_nil_iff, List.filter_eq_nil_iff, Nat.beq_eq]; exact h
theorem unknown {l q k} (hl : l < 16) (hq : q < 8) (hk : k < 8) (n : ¬ Known l q k) :
    pl 1 l q k = [] ∧ pl 2 l q k = [] ∧ (q ≤ 4 → k < 4 → pl 0 l q 0 = []) := by
  refine ⟨pl_nil fun e m z => n ?_, pl_nil fun e m z => n ?_, fun a b => pl_nil fun e m z => n ?_⟩ <;> have := known e m
  · rwa [if_neg (by omega), show e.1 / 64 % 16 = l by omega, show e.1 / 8 % 8 = q by omega, show e.1 % 8 = k by omega] at this
  · rwa [if_neg (by omega), show e.1 / 64 % 16 = l by omega, show e.1 / 8 % 8 = q by omega, show e.1 % 8 = k by omega] at this
  · rw [if_pos (by omega), show e.1 / 64 = l by omega, show e.1 / 8 % 8 = q by omega] at this; exact this a k b
end LedgerRules.ChainCircuits.ChildWeights
