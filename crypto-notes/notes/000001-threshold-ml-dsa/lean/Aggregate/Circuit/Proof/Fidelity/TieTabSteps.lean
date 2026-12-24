import Aggregate.Circuit.Statement.Fidelity.ListMeaning

namespace Aggregate.Iop.Fidelity.Tie

open Aggregate.Iop.Fields

variable (L : Terms) (P : ℕ → E4)

noncomputable def tv (p : ℕ × List (ℕ × ℕ)) : E4 :=
  (p.2.map fun x => L.value val4 x.2 * eqv 2 (drop (L.stack.1 + L.stack.2.1) P) (x.1 / 4096) *
    eqv p.1 (drop L.stack.1 P) (x.1 / 64 % 64) * eqv 6 P (x.1 % 64)).sum

noncomputable def listing : E4 :=
  (L.terms.map fun t =>
    let rb := (L.template t).1
    eqv L.stack.2.2 (drop (L.stack.1 + L.stack.2.1 + 2) P) t.ty * L.value val4 t.coef *
      tv L P (L.template t) * ((List.range t.len).map fun i =>
        eqv (L.stack.2.1 - rb) (drop (L.stack.1 + rb) P) (t.r0 + t.sr * i) *
          eqv (L.stack.1 - 6) (drop 6 P) (t.c0 + t.sc * i)).sum).sum

def ListingStmt : Prop :=
  ∀ (bytes : List UInt8) (L : Terms) (S : Sys K E2 E4) (P : ℕ → E4), read bytes = some L →
    S.Ms = mats L → L.stack = (S.MU, S.M, S.lty) → S.tab P = listing L P

end Aggregate.Iop.Fidelity.Tie
