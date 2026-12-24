import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Outer.Proof.Reader.RefPure
import Refine.Aggregate.Proof.Check.MathOpen
import Refine.Aggregate.Proof.Table.MathPoints
import Rust.AggregateVerify.Funs.Signers
open aggregate_verify.header

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

@[simp] theorem get_n (c : Header) : Header.impl.n c = ok c.n := rfl
@[simp] theorem get_lc (c : Header) : Header.impl.lc c = ok c.lc := rfl
@[simp] theorem get_ln (c : Header) : Header.impl.ln c = ok c.ln := rfl
@[simp] theorem get_version (c : Header) : Header.impl.version c = ok c.version := rfl
@[simp] theorem get_total (c : Header) : Header.impl.total c = ok c.total := rfl
@[simp] theorem get_id (c : Header) : Header.impl.id c = ok c.id := rfl
@[simp] theorem get_id_ref (c : Header) : Header.id_ref c = ok c.id := rfl
@[simp] theorem get_id_words (x : header.Id) : Id.words x = ok x := rfl
@[simp] theorem get_signers_weight (s : Signers) : Signers.impl.weight s = ok s.weight := rfl
@[simp] theorem get_signers_id (s : Signers) : Signers.impl.id s = ok s.id := rfl
@[simp] theorem get_byte_each : Version.byte .Ring = ok 119#u8 := rfl

deriving instance DecidableEq for Version

@[simp] theorem get_version_eq (a b : Version) :
    Version.Insts.CoreCmpPartialEqVersion.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [Version.Insts.CoreCmpPartialEqVersion.eq, read_discriminant, Version.read_discriminant]

end Refine.Aggregate.Check
