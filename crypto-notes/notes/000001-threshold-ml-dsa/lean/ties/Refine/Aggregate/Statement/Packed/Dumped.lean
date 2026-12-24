import Aggregate.Kernel.Statement.Lists
import Refine.Aggregate.Statement.Systems

/-! # The premise on the crate's files, at the files of a dump -/

open Aeneas Aeneas.Std aggregate_verify.pins.two_layer

/-- The number 500 + i names the prefix in row i of the crate's table of files, and 600 + i its packed list. The test passes for the system at each place i
of the twelve. So `Unpacks` holds for each pin of the crate, if the accessor of files gives these rows. The script test/aggregate-unpack-run.sh
proves this at the files of the crate and the lists of the build. -/
def Refine.Aggregate.Packed.Dumped (d : _root_.Aggregate.Kernel.Dump) : Prop :=
  (∀ x ∈ pinned.zipIdx, packedTest x.1.1 (d.list (500 + x.2)) (d.list (600 + x.2)) (d.listOf x.1.1) = true) ∧
  ∀ files : Usize → Slice U8 × Slice U8 × Slice U8,
    (∀ i, i.val < 12 → u8s (files i).1.val = d.list (500 + i.val) ∧ u8s (files i).2.1.val = d.list (600 + i.val)) →
    ∀ h, ∀ p ∈ TWO_LAYER.val, @Unpacks ⟨h, files⟩ d.listOf p
