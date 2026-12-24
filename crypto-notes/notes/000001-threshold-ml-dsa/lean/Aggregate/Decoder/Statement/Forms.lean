import Aggregate.More.Statement.Outer
import Aggregate.Outer.Statement.Solver
open Aggregate.Iop.KeyLists Aggregate.Iop.Mod.Compiled Aggregate.Iop.Mod.Scheme

/-! # The list decoder's price in the outer proofs -/

namespace Aggregate.Decode
open Aggregate.Iop

/-- **The outer proofs at 142 bits decode within 2^95 gates.** With the module digest and with the ring digest the bounds take
any solver that serves. At `Outer.koetter` the extractor is `listDecode`. The 40 further systems call it by definition, and
their counts meet its price. The other proofs state this as `Decoded`. -/
def AtForms : Prop :=
  (∀ b, ∀ kd ∈ kindOf own b, ∀ l ∈ kd.levels.head?, ∃ c, Priced kd.mu l c 95 ∧
    ∀ Nw (F : Mod.Scheme.Fixed Nw) ls m f, (closedForm F Outer.koetter).ext b ls m f =
      some (listDecode kd.mu l c 95 (Mod.Compiled.sysOf own (Mod.Scheme.reading F) b ls m).Witness f)) ∧
  (∀ b, ∀ kd ∈ CompileOuter.kindOf b, ∀ l ∈ kd.levels.head?, ∃ c, Priced kd.mu l c 95 ∧
    ∀ Nw (F : KeyLists.Fixed Nw) X ls m f, (pinned F X Outer.koetter).ext b ls m f =
      some (listDecode kd.mu l c 95 ((KeyLists.reading F X).sys b ls m).Witness f)) ∧
  ∀ b, ∀ kd ∈ kindOf More.pinned b, ∀ l ∈ kd.levels.head?, Priced kd.mu l (More.countsAt l) 95

end Aggregate.Decode
