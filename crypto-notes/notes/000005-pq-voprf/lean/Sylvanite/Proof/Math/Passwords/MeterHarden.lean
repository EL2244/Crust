import Sylvanite.Proof.Math.Passwords.Meter
import Sylvanite.Proof.Math.Passwords.Thief
/-!
A counting lemma for the quota under each tag: if every tag occurs at most `c` times among the asks, those whose tag
lies in `ts` number at most `ts.length * c`.
-/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Sylvanite.Comp

theorem countP_tags_le {l : Asks} {c : ℕ} (h : ∀ t, l.countP (·.2.1 = t) ≤ c) (ts : List Bytes) :
    l.countP (·.2.1 ∈ ts) ≤ ts.length * c := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have := h t
    have e : ∀ l : Asks, l.countP (·.2.1 ∈ t :: ts) ≤ l.countP (·.2.1 = t) + l.countP (·.2.1 ∈ ts) := fun l => by
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.countP_cons, List.mem_cons, decide_eq_true_eq] at *; split_ifs <;> simp_all <;> omega
    rw [List.length_cons, Nat.succ_mul, add_comm]
    exact (e l).trans (add_le_add this ih)

end Sylvanite.Pw.Harden
