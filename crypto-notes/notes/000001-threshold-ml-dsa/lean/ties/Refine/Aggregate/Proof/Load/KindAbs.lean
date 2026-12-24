import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Statement.Packed.Test
import Rust.AggregateVerify.Types.OuterParams
open aggregate_verify.outer.params

namespace Refine.Aggregate.Load
open Aeneas Aeneas.Std aggregate_verify Refine.Aggregate.Packed

def absLevel (l : outer.params.Level) : Packed.Level := ⟨l.k.val, l.n.val, l.depth.val, l.words.val, l.gq.val, l.t.val⟩

def absKind (k : outer.params.Params) : Packed.Params :=
  ⟨k.ix.val, k.lay.mu.val, k.lay.lu.val, k.lay.nn.val, k.lay.nb.val, k.lay.na.val, k.lay.mi.val, k.lay.sl.val,
    k.lay.cut.val, [0, 0, 0, 0], k.gm.val, k.acc_vars.val, k.payload.val, k.nonce_bits.val,
    k.levels.val.map absLevel⟩

end Refine.Aggregate.Load
