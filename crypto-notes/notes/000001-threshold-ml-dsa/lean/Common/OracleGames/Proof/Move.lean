import Common.OracleGames.Statement.Tools
import Common.OracleGames.Proof.Law
import Common.Laws
import Common.Oracle
import Common.Prog
import Common.Basic
/-! # A table that a host keeps is an oracle below, and law and Coin.law are cases of lazy -/
noncomputable section
namespace Common
open Classical Function
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

/-- Two tables as one. -/
def join (T : Tab V) (T' : Tab V') : Tab (Two V V') := fun | .inl z => T z | .inr z => T' z
theorem join_left {i : DecidableEq (Z ⊕ Z')} (T : Tab V) (T' : Tab V') (z : Z) (v : V z) :
    join (update T z (some v)) T' = @update _ _ i (join T T') (.inl z) (some v) := by
  funext c
  by_cases h : c = .inl z
  · subst h; simp [join]
  · rw [update_of_ne h]
    cases c with
    | inl z' => exact update_of_ne (fun e : z' = z => h (congrArg _ e)) ..
    | inr z' => rfl
theorem join_right {i : DecidableEq (Z ⊕ Z')} (T : Tab V) (T' : Tab V') (z : Z') (v : V' z) :
    join T (update T' z (some v)) = @update _ _ i (join T T') (.inr z) (some v) := by
  funext c
  by_cases h : c = .inr z
  · subst h; simp [join]
  · rw [update_of_ne h]
    cases c with
    | inl z' => rfl
    | inr z' => exact update_of_ne (fun e : z' = z => h (congrArg _ e)) ..
theorem moved : Moved := fun Z Z' α V V' ν ν' p T T' => by
  show lazy ν ((p.serve (keeps ν') T').bind fun r => .ret r.1) T = lazy _ p (join T T')
  induction p generalizing T T' with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b T T')
  | ask c k ih =>
    cases c with
    | inl z =>
      show lazy ν (.ask z fun v => ((k v).serve (keeps ν') T').bind fun r => .ret r.1) T = _
      cases h : T z with
      | some v => rw [lazy_ask_some _ h, lazy_ask_some (T := join T T') k h, ih]
      | none =>
        rw [lazy_ask_none _ h, lazy_ask_none (T := join T T') k h]
        exact congrArg (ν z).bind (funext fun v => (ih ..).trans (congrArg _ (join_left ..)))
    | inr z =>
      cases h : T' z with
      | some v =>
        rw [lazy_ask_some (T := join T T') k h, ← ih, Prog.serve, keeps, h]; rfl
      | none =>
        rw [lazy_ask_none (T := join T T') k h, Prog.serve, keeps, h]
        exact congrArg (ν' z).bind (funext fun v => (ih v T (update T' z (some v))).trans (congrArg _ (join_right ..)))
theorem older : Older := by
  refine ⟨fun α p => ?_, fun α p => ?_⟩
  · induction p with
    | ret a => intro T; rfl
    | draw q k ih => intro T; exact congrArg q.bind (funext fun b => ih b T)
    | ask x k ih =>
      intro T
      cases h : T x with
      | some v => rw [lazy_ask_some k h, law, h]; exact ih v T
      | none =>
        rw [lazy_ask_none k h, law, h]
        exact congrArg (unif Out).bind (funext fun v => (ih v _).trans (by congr!))
  · induction p with
    | ret a => intro T; rfl
    | coin n k ih => intro T; exact congrArg _ (funext fun b => ih b T)
    | ask x k ih =>
      intro T
      cases h : T x with
      | some v => rw [ofCoins, lazy_ask_some _ h, Coin.law, h]; exact ih v T
      | none =>
        rw [ofCoins, lazy_ask_none _ h, Coin.law, h]
        exact congrArg (unif Out).bind (funext fun v => (ih v _).trans (by congr!))
end Common
