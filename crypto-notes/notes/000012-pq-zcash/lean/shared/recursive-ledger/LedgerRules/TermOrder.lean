import LedgerRules.GameSyntax
/-! Term.lt (= Term.slt) is a strict total order. -/
namespace LedgerRules
theorem Term.slt_irrefl : ∀ a : Term, a.slt a = false := by
  intro a; induction a <;> simp_all [Term.slt, Term.rank]
theorem Term.slt_total : ∀ a b : Term, a.slt b = false → b.slt a = false → a = b := by
  intro a; induction a <;> intro b <;> cases b <;> simp [Term.slt, Term.rank] <;> grind
theorem Term.slt_rank : ∀ a b : Term, a.slt b = true → a.rank ≤ b.rank := by
  intro a b; cases a <;> cases b <;> simp [Term.slt, Term.rank]
theorem Term.slt_trans : ∀ a b c : Term, a.slt b = true → b.slt c = true → a.slt c = true := by
  intro a; induction a <;> intro b c <;> cases b <;> simp [Term.slt, Term.rank] <;> cases c <;> simp [Term.slt, Term.rank] <;> grind
end LedgerRules
