import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Lemmas.Traced.FwdMore
import Sylvanite.TCB.Traces.Sims
/-! The calls of Proof/Leak/Shake.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_core Aeneas.Std Shipped
namespace Sylvanite.Leak.Shake

noncomputable def calls : List Claim.Calls := [
  -- absorb
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := sponge.Shake256 × Slice U8)
    (fun (h, x) => sponge.Shake256.absorb h x)
    (fun (h, x) => (h.n, lenS x))
    ((·.n))
    (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb.tr Of.sylvanite_core.Perm.keccak_rs.tr h x)
    (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim h x)
    (some fun (h, x) => [])⟩,
  -- absorb_word
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := sponge.Shake256 × U64)
    (fun (h, x) => sponge.Shake256.absorb_word h x)
    (fun (h, x) => h.n)
    ((·.n))
    (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb_word.tr Of.sylvanite_core.Perm.keccak_rs.tr h x)
    (fun (h, x) => Of.sylvanite_core.sponge.Shake256.absorb_word.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim h x)
    (some fun (h, x) => [])⟩,
  -- finish
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := sponge.Shake256)
    (fun h => sponge.Shake256.finish h)
    (fun h => h.n)
    ((·.n))
    (fun h => Of.sylvanite_core.sponge.Shake256.finish.tr Of.sylvanite_core.Perm.keccak_rs.tr h)
    (fun h => Of.sylvanite_core.sponge.Shake256.finish.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim h)
    (some fun h => [])⟩,
  -- block
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := sponge.Shake256)
    (fun h => sponge.Shake256.block h)
    (fun h => h.n)
    (fun _ => ())
    (fun h => Of.sylvanite_core.sponge.Shake256.block.tr Of.sylvanite_core.Perm.keccak_rs.tr h)
    (fun h => Of.sylvanite_core.sponge.Shake256.block.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim h)
    (some fun h => [])⟩,
  -- squeeze
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := sponge.Shake256Reader × Slice U8)
    (fun (h, x) => sponge.Shake256Reader.squeeze h x)
    (fun (h, x) => (h.n, lenS x))
    (fun r => (r.1.n, lenS r.2))
    (fun (h, x) => Of.sylvanite_core.sponge.Shake256Reader.squeeze.tr Of.sylvanite_core.Perm.keccak_rs.tr h x)
    (fun (h, x) => Of.sylvanite_core.sponge.Shake256Reader.squeeze.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim h x)
    (some fun (h, x) => [])⟩,
  -- hash_block
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U64 × Slice U64 × Slice U64)
    (fun (t, a, b) => sponge.hash_block t a b)
    (fun (t, a, b) => (lenS a, lenS b))
    (fun _ => ())
    (fun (t, a, b) => Of.sylvanite_core.sponge.hash_block.tr Of.sylvanite_core.Perm.keccak_rs.tr t a b)
    (fun (t, a, b) => Of.sylvanite_core.sponge.hash_block.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim t a b)
    (some fun (t, a, b) => [])⟩,
  -- hash4
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Array U64 4#usize × Slice (Array U64 4#usize))
    (fun (t, m) => sponge.hash4 t m)
    (fun (t, m) => lenS m)
    (fun _ => ())
    (fun (t, m) => Of.sylvanite_core.sponge.hash4.tr Of.sylvanite_core.Perm.keccak_rs.tr t m)
    (fun (t, m) => Of.sylvanite_core.sponge.hash4.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim t m)
    (some fun (t, m) => [])⟩,
  -- block4
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := U64 × Array U64 num(digestWords)#usize × Array U64 4#usize × Array U64 4#usize)
    (fun (t, s, a, b) => sponge.block4 t s a b)
    (fun (t, s, a, b) => ())
    (fun _ => ())
    (fun (t, s, a, b) => Of.sylvanite_core.sponge.block4.tr Of.sylvanite_core.Perm.keccak_rs.tr t s a b)
    (fun (t, s, a, b) => Of.sylvanite_core.sponge.block4.sim Of.sylvanite_core.Perm.keccak_rs.tr Of.sylvanite_core.Perm.keccak_rs.sim t s a b)
    (some fun (t, s, a, b) => [])⟩,
  -- new
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Unit)
    (fun _ => sponge.Shake256.new)
    id
    (·.n)
    (fun _ => Of.sylvanite_core.sponge.Shake256.new.tr)
    (fun _ => Of.sylvanite_core.sponge.Shake256.new.sim)
    (some fun _ => [])⟩]

end Sylvanite.Leak.Shake
