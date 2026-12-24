import Stateless.Steps.Proof.Realizes.Claims
/-! # Tables that hold the coins of their chains -/
namespace Stateless.Steps.Ops
/-- Each first hash of a chain has its weights in the table, and each later hash its point. -/
structure Closed {P : Setup} (T : Table P) : Prop where
  start : ∀ s VP h, T (.pub (.start s VP)) = some h → T (.pub (.weights VP h)) ≠ none
  chain : ∀ s h m h', T (.pub (.chain s h m)) = some h' → T (.pub (.point h')) ≠ none
  zero : ∀ VP h, T (.hs VP 0) = some h → T (.pub (.weights VP h)) ≠ none
  succ : ∀ VP i h, i ≠ 0 → T (.hs VP i) = some h → T (.pub (.point h)) ≠ none
end Stateless.Steps.Ops
