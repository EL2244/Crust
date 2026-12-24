import Ml87.Common.KeyOnly.Statement
import Common.Hops.Statement.Boxes
import Ml87.Common.KeyOnly.Proof.Swap
import Ml87.Common.Tools.Calls
-- A copy of `Common.KeyOnly.Proof.Count` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Counts of calls -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Hop
variable {Q Q' α β σ S : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}

theorem spends_mono {p : Prog Q R α} {n n' : ℕ} {P P' : α → ℕ → Prop} (h : Law.Spends c p n P) (le : n ≤ n')
    (up : ∀ a m m', m ≤ m' → P a m → P' a m') : Law.Spends c p n' P' := by
  induction p generalizing n n' with
  | ret a => exact up a _ _ le h
  | draw p k ih => exact fun b hb => ih b (h b hb) le
  | ask x k ih => exact ⟨h.1.trans le, fun r => ih r (h.2 r) (by omega)⟩
theorem spends_of {p : Prog Q R α} {a : ℕ} {P : α → Prop} (h : p.Calls c a) (l : Leaves P p) (n : ℕ) :
    Law.Spends c p (a + n) fun r m => n ≤ m ∧ P r := by
  induction p generalizing a with
  | ret x => exact ⟨by omega, l⟩
  | draw p k ih => exact fun b _ => ih b (h b) (l b)
  | ask x k ih =>
    have := h.1
    exact ⟨by omega, fun r => spends_mono (ih r (h.2 r) (l r)) (by omega) fun _ _ _ e y => ⟨y.1.trans e, y.2⟩⟩
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret x => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem spends_true {p : Prog Q R α} {a : ℕ} (h : p.Calls c a) : Law.Spends c p a fun _ _ => True :=
  spends_mono (spends_of h (leaves_true p) 0) le_rfl fun _ _ _ _ _ => trivial
theorem spends_lower {Z : Type} {V : Z → Type} {p : Prog Z V α} {n : ℕ} {P : α → ℕ → Prop}
    (h : Law.Spends (fun _ => true) p n P) : Law.Spends (onSide fun _ => true) (lower p) n P := by
  induction p generalizing n with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Common.KeyOnly
