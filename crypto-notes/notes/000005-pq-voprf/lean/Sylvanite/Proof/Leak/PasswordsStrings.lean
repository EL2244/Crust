import Sylvanite.Proof.Leak.Passwords
/-! Helpers of code/pw that untranslated code calls directly. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas.Std
namespace Sylvanite.Leak.Pw
set_option maxHeartbeats 0
set_option maxRecDepth 100000
sim_theorem strings_same : SimulatesTo (X := Slice U8 × Slice U8)
  (fun (a, b) => (lenS a, lenS b))
  (id)
  (fun (a, b) => strings.same a b)
  (fun (a, b) => Of.sylvanite_pw.strings.same.tr a b)
  (fun (a, b) => Of.sylvanite_pw.strings.same.sim a b)
sim_theorem frame : SimulatesTo (X := Slice U8)
  (fun a => lenS a)
  (fun f => lenV f.m)
  (fun a => hashing.frame a)
  (fun a => Of.sylvanite_pw.hashing.frame.tr a)
  (fun a => Of.sylvanite_pw.hashing.frame.sim a)
sim_theorem frame_put : SimulatesTo (X := hashing.Frame × Slice U8)
  (fun (f, a) => (lenV f.m, lenS a))
  (fun f => lenV f.m)
  (fun (f, a) => hashing.Frame.put f a)
  (fun (f, a) => Of.sylvanite_pw.hashing.Frame.put.tr f a)
  (fun (f, a) => Of.sylvanite_pw.hashing.Frame.put.sim f a)
sim_theorem frame_hash : SimulatesTo (X := hashing.Frame × Usize)
  (fun (f, n) => (lenV f.m, n))
  (lenV)
  (fun (f, n) => hashing.Frame.hash f n)
  (fun (f, n) => Of.sylvanite_pw.hashing.Frame.hash.tr Of.shake.tr f n)
  (fun (f, n) => Of.sylvanite_pw.hashing.Frame.hash.sim Of.shake.tr Of.shake.sim f n)
end Sylvanite.Leak.Pw
