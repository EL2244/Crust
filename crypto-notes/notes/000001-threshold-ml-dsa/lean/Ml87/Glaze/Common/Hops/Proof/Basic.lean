import Ml87.Common.Dist
import Common.Hops.Statement.Boxes
import Common.OracleGames.Proof.CountLaw
-- A copy of `Common.Hops.Proof.Basic`, cut to what is used here, with no constant changed.
/-! # Small lemmas on counts of calls of programs -/
noncomputable section
namespace Common.Hop
open Classical Function
open scoped ENNReal
variable {Q Q' Z α β ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}

/-! ## Counts -/
theorem calls_add {p : Prog Q R α} {f : α → Prog Q R β} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) m) :
    Law.Calls c (p >>= f) (n + m) :=
  Law.calls_bind.2 (Law.spends_of_calls h (Nat.le_add_right _ _) fun a _ l => Law.calls_mono (h' a) (by omega))
theorem calls_le {p : Prog Q R α} {f : α → Prog Q R β} {k : ℕ} (h : Law.Calls c p n) (h' : ∀ a, Law.Calls c (f a) m)
    (l : n + m ≤ k) : Law.Calls c (p >>= f) k := Law.calls_mono (calls_add h h') l
end Common.Hop
