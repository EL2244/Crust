import Aggregate.Circuit.Statement.Fidelity.Context
import Aggregate.Kernel.Proof.RowsFast
import Aggregate.Outer.Statement.BaseField
import Aggregate.Outer.Statement.Rounds

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fidelity.Tie

def IsMul (mul : ℕ → ℕ → ℕ) : Prop := ∀ p q : Q, mul (pack p) (pack q) = pack (p * q)

def RowsStmt : Prop :=
  ∀ (D : Dat) (mul : ℕ → ℕ → ℕ) (L : Terms) (s : Sh Q), IsMul mul → D.ok = true →
    D.agrees L = true → Ok (D.chkK mul) s → s.pend = [] → check valQ L D.ly D.cert s = true

end Aggregate.Iop.Fidelity.Kernel
