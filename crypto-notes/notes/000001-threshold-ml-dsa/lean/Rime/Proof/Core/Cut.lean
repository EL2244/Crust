import Common.Hops.Proof.LawSim
import Rime.Proof.Core.Spec
open Common.Hop
noncomputable section
namespace Shared.Games.Roster.Core
open Classical Function Common
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}

abbrev tally (p : Q → Bool) : (x : Q) → ℕ → Prog Q R (R x × ℕ) := fun x n => (·, n + (p x).toNat) <$> call x
variable {h : (x : Q) → σ → PMF (R x × σ)} {fin : α × ℕ → σ → ℝ≥0∞} {p : Q → Bool} {N : ℕ}
theorem val_tally_ask (x : Q) (k : R x → Prog Q R α) (n : ℕ) (s : σ) :
    val h fin ((Prog.ask x k).serve (tally p) n) s =
      avg (h x s) fun r => val h fin ((k r.1).serve (tally p) (n + (p x).toNat)) r.2 := val_ask h fin x _ s
theorem val_over (zero : ∀ a n s, N < n → fin (a, n) s = 0) (A : Prog Q R α) :
    ∀ n s, N < n → val h fin (A.serve (tally p) n) s ≤ 0 := by
  induction A with
  | ret a => exact fun n s e => ((val_ret h fin _ s).trans (zero a n s e)).le
  | draw l k ih =>
    exact fun n s e => (val_draw h fin l _ s).le.trans ((avg_le_avg fun b _ => ih b n s e).trans (avg_const _ _).le)
  | ask x k ih =>
    intro n s e
    rw [val_tally_ask]
    exact (avg_le_avg fun r _ => ih r.1 _ r.2 (by omega)).trans (avg_const _ _).le
theorem val_cut (d : α) (zero : ∀ a n s, N < n → fin (a, n) s = 0) (less : ∀ a n s, fin (a, n) s ≤ fin (a, 0) s)
    (A : Prog Q R α) : ∀ n s, n ≤ N → val h fin (A.serve (tally p) n) s ≤ val h fin ((·, 0) <$> cut p d A (N - n)) s := by
  induction A with
  | ret a => exact fun n s _ => (val_ret h fin _ s).le.trans ((less a n s).trans (val_ret h fin _ s).ge)
  | draw l k ih =>
    exact fun n s e => (val_draw h fin l _ s).le.trans ((avg_le_avg fun b _ => ih b n s e).trans (val_draw h fin l _ s).ge)
  | ask x k ih =>
    intro n s e
    rw [val_tally_ask]
    unfold cut
    split_ifs with z
    · refine ((avg_le_avg fun r _ => val_over zero _ _ r.2 ?_).trans (avg_const _ _).le).trans bot_le
      rw [z.1]; have := z.2; simp; omega
    · have le : n + (p x).toNat ≤ N := by
        cases hp : p x
        · simpa using e
        · have : N - n ≠ 0 := fun y => z ⟨hp, y⟩
          simp; omega
      refine (avg_le_avg fun r _ => ih r.1 _ r.2 le).trans ?_
      rw [Nat.sub_add_eq]
      exact le_of_eq_of_le (by rfl) (Eq.ge (val_ask h fin x _ s))

end Shared.Games.Roster.Core
