import Aggregate.Flat3.Statement.Rounds
import Refine.Aggregate.Proof.Abs
import Refine.Flat.Proof.Points
import Rust.FlatVerify203.Types
/-! # The fields of this build, and the values of the code as their elements -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (Ext)

/-- The field E of the code, its count of words and its generator. -/
abbrev L : Type := Fields.E4
@[inherit_doc L]
abbrev nw : ℕ := 4
@[inherit_doc L]
abbrev gen : L := Fields.Y
/-- The element with these words. -/
def ofWords (w : ℕ → Word) : L := ∑ l ∈ Finset.range nw, algebraMap K L (Fields.word (w l)) * gen ^ l
@[inherit_doc ofWords]
def toL (x : e.E) : L := ofWords fun l => wd x.val[l]!
/-- An unreduced sum. -/
def accL (a : e.PlainAcc) : L :=
  ∑ l ∈ Finset.range nw, algebraMap K L (∑ k ∈ Finset.range 128, if a.val[l]!.val.testBit k then Aggregate.Circuit.xK ^ k else 0) * gen ^ l

/-- The fields F and F' of the code, with their readings. -/
abbrev Fq : Type := Aggregate.Flat3.F9
@[inherit_doc Fq]
abbrev A : Ext Fq := Aggregate.Flat3.nine
@[inherit_doc Fq]
abbrev Fp : Type := Aggregate.Flat3.G5
@[inherit_doc Fq]
abbrev B : Ext Fp := Aggregate.Flat3.five
/-- The degrees as numbers. -/
abbrev dq : ℕ := 9
@[inherit_doc dq]
abbrev dp : ℕ := 5
def toF (x : fq.F) : Fq := A.of fun t => x.val[t]!.val
def toG (x : fp.Fp) : Fp := B.of fun t => x.val[t]!.val
/-- The coordinates are least residues. -/
def RedF (x : fq.F) : Prop := ∀ t < dq, x.val[t]!.val < 8380417
@[inherit_doc RedF]
def RedG (x : fp.Fp) : Prop := ∀ t < dp, x.val[t]!.val < Aggregate.Flat.p
/-- The value stands for the element. -/
abbrev IsL (x : e.E) (y : L) : Prop := toL x = y
@[inherit_doc IsL]
def IsF (x : fq.F) (y : Fq) : Prop := toF x = y ∧ RedF x
@[inherit_doc IsL]
def IsG (x : fp.Fp) (y : Fp) : Prop := toG x = y ∧ RedG x

end Refine.Flat203.Code
