import Aggregate.Circuit.Statement.Fidelity.Value
import Digest.Ring
import Refine.Aggregate.Proof.Check.ModMathParse
import Refine.Aggregate.Proof.Table.MathPoints
import Refine.Aggregate.Proof.Words
open Aggregate.Reader Aggregate.Reader.Mod

namespace Refine.Aggregate
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.KeyLists (Short207)

variable {F : Fixed Nw} {g : Cell Srt → Val} {id : Val}

theorem parse_some {o : Given Nw} (h : ((Mod.parse F id o).on g).isSome) :
    cv (g (.keys o.com)) = cv id ∧ Mod.Opens o.com ∧ o.call.Ok (KeyLists.listSize o.com) ∧ Short207 o.call := by
  rw [parse_on] at h
  split_ifs at h with c
  · exact ⟨c.1.1, c.1.2, c.2.1.2.2.2.2.2.1, c.2.1.2.2.2.2.2.2.1⟩
  · exact Bool.noConfusion h

end Refine.Aggregate
