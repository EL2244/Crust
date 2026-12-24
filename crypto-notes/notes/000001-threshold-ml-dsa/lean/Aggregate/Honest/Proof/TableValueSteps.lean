import Aggregate.Circuit.Statement.Fidelity.ListMeaning
import Aggregate.Honest.Statement.TableValue
/-! # The value by terms: statement -/
open Aggregate.Iop

open Finset

namespace Aggregate.Honest.Value

open Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

def Lists (S : Sys K E2 E4) (bytes : List UInt8) (L : Terms) : Prop :=
  Fidelity.Tie.read bytes = some L ∧ S.Ms = mats L ∧ L.stack = (S.MU, S.M, S.lty)

def EvalStmt : Prop :=
  ∀ (C : Type) [Add C] [Mul C] [Zero C] [One C] (val : Limbs → C) (φ : C → E4) (S : Sys K E2 E4)
    (bytes : List UInt8) (L : Terms) (P : ℕ → C), (∀ a b, φ (a + b) = φ a + φ b) →
    (∀ a b, φ (a * b) = φ a * φ b) → φ 0 = 0 → φ 1 = 1 → (∀ v, φ (val v) = val4 v) →
    Lists S bytes L → φ (eval val L P) = S.tab fun k => φ (P k)

end Aggregate.Honest.Value
