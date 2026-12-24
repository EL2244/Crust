import Sylvanite.Proof.Defs.Rejects
import Sylvanite.Proof.Math.Oracle.Sim
/-! Budgets on the answers received. -/
open ENNReal
namespace Sylvanite.Comp
open Privacy
variable {Q Q' σ α β γ : Type} {R : Q → Type} {R' : Q' → Type} {w : ∀ q, R q → ℕ}

theorem Budget.mono {c : Comp Q R α} {n m} (h : c.Budget w n) (e : n ≤ m) : c.Budget w m := by
  induction c generalizing n m with
  | pure a => trivial
  | query q k ih => exact fun r => ⟨(h r).1.trans e, ih r (h r).2 (by omega)⟩
  | sample p k ih => exact fun b => ih b (h b) e

theorem Budget.of_cost {u : Q → ℕ} (hu : ∀ q r, w q r ≤ u q) {c : Comp Q R α} {n}
    (h : c.Cost u n) : c.Budget w n := by
  induction h with
  | pure a n => trivial
  | query q k n _ ih => exact fun r => by have := hu q r; exact ⟨by omega, (ih r).mono (by omega)⟩
  | sample p k n _ ih => exact ih

/-- `c` spends what `v` charges for its result. -/
def Pays (w : ∀ q, R q → ℕ) (c : Comp Q R α) (v : α → ℕ) : Prop :=
  ∀ (β : Type) (K : α → Comp Q R β) n, (∀ a, v a ≤ n ∧ (K a).Budget w (n - v a)) →
    (c >>= K).Budget w n

theorem Pays.ask (q : Q) : Pays w (ask q) (w q) := fun _ _ _ hK => hK

theorem Budget.subst {w' : ∀ q, R' q → ℕ} {k : ∀ q, Comp Q' R' (R q)}
    (hk : ∀ q, Pays w' (k q) (w q)) {c : Comp Q R α} {n} (h : c.Budget w n) :
    (c.subst k).Budget w' n := by
  induction c generalizing n with
  | pure a => trivial
  | query q f ih => exact hk q _ _ n fun r => ⟨(h r).1, ih _ (h r).2⟩
  | sample p f ih => exact fun b => ih b (h b)

end Sylvanite.Comp
