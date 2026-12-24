import Refine.Aggregate.Proof.Check.Open

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

def keyedOf (l : KeySlice) : Lst := l.val.map fun x => (bytes x.1.val, x.2.val.val)

open Classical in
theorem list_version_eq (a b : header.Version) :
    header.Version.Insts.CoreCmpPartialEqVersion.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [header.Version.Insts.CoreCmpPartialEqVersion.eq,
    read_discriminant, header.Version.read_discriminant]

theorem list_deref {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

end Refine.Aggregate.Check
