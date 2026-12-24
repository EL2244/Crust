import Meta.Simulate
import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
import Meta.Fwd
import Meta.Instrument
import Sylvanite.TCB.Traces.Marks
/-! The library's SHAKE256 shows lengths and the position in the block, as `idealTr` assumes. -/
open sylvanite_core Aeneas.Std Shipped
namespace Sylvanite.Leak.Shake
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false

sim_theorem absorb : SimulatesTo (X := sponge.Shake256 × Slice U8)
  (fun (h, x) => (h.n, lenS x))
  ((·.n))
  (fun (h, x) => sponge.Shake256.absorb h x)
  (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb.tr Of.sylvanite_core.Perm.keccak_rs.tr h x)
  (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim h x)

sim_theorem absorb_word : SimulatesTo (X := sponge.Shake256 × U64)
  (fun (h, x) => h.n)
  ((·.n))
  (fun (h, x) => sponge.Shake256.absorb_word h x)
  (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb_word.tr Of.sylvanite_core.Perm.keccak_rs.tr h x)
  (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb_word.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim h x)

sim_theorem finish : SimulatesTo (X := sponge.Shake256)
  (fun h => h.n)
  ((·.n))
  (fun h => sponge.Shake256.finish h)
  (fun h => Of.sylvanite_core.sponge.Shake256.finish.tr Of.sylvanite_core.Perm.keccak_rs.tr h)
  (fun h => Of.sylvanite_core.sponge.Shake256.finish.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim h)

sim_theorem block : Simulates (X := sponge.Shake256)
  (fun h => h.n)
  (fun h => sponge.Shake256.block h)
  (fun h => Of.sylvanite_core.sponge.Shake256.block.tr Of.sylvanite_core.Perm.keccak_rs.tr h)
  (fun h => Of.sylvanite_core.sponge.Shake256.block.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim h)

sim_theorem squeeze : SimulatesTo (X := sponge.Shake256Reader × Slice U8)
  (fun (h, x) => (h.n, lenS x))
  (fun r => (r.1.n, lenS r.2))
  (fun (h, x) => sponge.Shake256Reader.squeeze h x)
  (fun (h, x) => Of.sylvanite_core.sponge.Shake256Reader.squeeze.tr Of.sylvanite_core.Perm.keccak_rs.tr h x)
  (fun (h, x) => Of.sylvanite_core.sponge.Shake256Reader.squeeze.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim h x)

sim_theorem hash_block : Simulates (X := U64 × Slice U64 × Slice U64)
  (fun (t, a, b) => (lenS a, lenS b))
  (fun (t, a, b) => sponge.hash_block t a b)
  (fun (t, a, b) => Of.sylvanite_core.sponge.hash_block.tr Of.sylvanite_core.Perm.keccak_rs.tr t a b)
  (fun (t, a, b) => Of.sylvanite_core.sponge.hash_block.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim t a b)

sim_theorem hash4 : Simulates (X := Array U64 4#usize × Slice (Array U64 4#usize))
  (fun (t, m) => lenS m)
  (fun (t, m) => sponge.hash4 t m)
  (fun (t, m) => Of.sylvanite_core.sponge.hash4.tr Of.sylvanite_core.Perm.keccak_rs.tr t m)
  (fun (t, m) => Of.sylvanite_core.sponge.hash4.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim t m)

sim_theorem block4 : Simulates (X := U64 × Array U64 num(digestWords)#usize × Array U64 4#usize × Array U64 4#usize)
  (fun (t, s, a, b) => ())
  (fun (t, s, a, b) => sponge.block4 t s a b)
  (fun (t, s, a, b) => Of.sylvanite_core.sponge.block4.tr Of.sylvanite_core.Perm.keccak_rs.tr t s a b)
  (fun (t, s, a, b) => Of.sylvanite_core.sponge.block4.sim Of.sylvanite_core.Perm.keccak_rs.tr
    Of.sylvanite_core.Perm.keccak_rs.sim t s a b)

sim_theorem new : SimulatesTo (X := Unit) id (·.n) (fun _ => sponge.Shake256.new)
  (fun _ => Of.sylvanite_core.sponge.Shake256.new.tr) (fun _ => Of.sylvanite_core.sponge.Shake256.new.sim)

end Sylvanite.Leak.Shake
