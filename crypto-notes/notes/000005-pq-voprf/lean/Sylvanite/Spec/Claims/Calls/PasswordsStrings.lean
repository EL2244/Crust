import Sylvanite.Spec.Claims.Call
import Sylvanite.Spec.Traced.Says.Forms
import Sylvanite.Spec.Traced.Passwords
/-! The calls of Proof/Leak/PasswordsStrings.lean under the claim ct. Written by tools/gen/claim_calls.py. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw

noncomputable def callsStrings : List Claim.Calls := [
  -- strings_same
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8 × Slice U8)
    (fun (a, b) => strings.same a b)
    (fun (a, b) => (lenS a, lenS b))
    (id)
    (fun (a, b) => Of.sylvanite_pw.strings.same.tr a b)
    (fun (a, b) => Of.sylvanite_pw.strings.same.sim a b)
    (some fun (a, b) => differ a.val b.val)⟩,
  -- frame
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := Slice U8)
    (fun a => hashing.frame a)
    (fun a => lenS a)
    (fun f => lenV f.m)
    (fun a => Of.sylvanite_pw.hashing.frame.tr a)
    (fun a => Of.sylvanite_pw.hashing.frame.sim a)
    (some fun a => [])⟩,
  -- frame_put
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := hashing.Frame × Slice U8)
    (fun (f, a) => hashing.Frame.put f a)
    (fun (f, a) => (lenV f.m, lenS a))
    (fun f => lenV f.m)
    (fun (f, a) => Of.sylvanite_pw.hashing.Frame.put.tr f a)
    (fun (f, a) => Of.sylvanite_pw.hashing.Frame.put.sim f a)
    (some fun (f, a) => [])⟩,
  -- frame_hash
  ⟨fun (_ : PUnit) => Claim.Call.mk (X := hashing.Frame × Usize)
    (fun (f, n) => hashing.Frame.hash f n)
    (fun (f, n) => (lenV f.m, n))
    (lenV)
    (fun (f, n) => Of.sylvanite_pw.hashing.Frame.hash.tr Of.shake.tr f n)
    (fun (f, n) => Of.sylvanite_pw.hashing.Frame.hash.sim Of.shake.tr Of.shake.sim f n)
    (some fun (f, n) => [])⟩]

end Sylvanite.Leak.Pw
