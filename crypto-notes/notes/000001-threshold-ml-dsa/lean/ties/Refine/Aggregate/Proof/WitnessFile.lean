import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Outer.Proof.Decoder.Top
import Refine.Aggregate.Statement.Oracle
import Refine.Aggregate.Statement.Systems
import Rust.AggregateVerify.Funs.PinsFields
open aggregate_verify.pins.two_layer

namespace Refine.Aggregate.Small
open Aeneas Aeneas.Std Aggregate.Iop Refine.Aggregate.Packed aggregate_verify Aggregate.Reader
/-- One small list file, in its packed form and in its plain form. -/
def packed : List UInt8 := [0, 0, 0, 0, 0, 0, 5, 255, 252, 3, 4, 9, 109, 5, 0, 0, 0, 0, 0, 0, 0]
@[inherit_doc packed] def plain : List UInt8 := [84, 82, 87, 49, 6, 0, 0, 6, 0, 0, 0, 0, 0]

theorem decodes : (match Fidelity.Tie.read plain with | some L => decide (dec packed = ofPlain L) | none => false) = true := by
  decide +kernel

def head (b : ℕ) : Entries.Bytes :=
  ((pinned.lookup b).map fun p => (headWords b p).flatMap (le 8)).getD []
def files (i : Usize) : Slice U8 × Slice U8 × Slice U8 :=
  (slice (head ((pinned.map (·.1)).getD i.val 0)), slice (packed.map (.ofNat _ ·.toNat)), slice [])

theorem heads : ∀ p ∈ TWO_LAYER.val,
    prefixTest p.class.val (u8s (files p.pin.files).1.val) = true := by
  unfold TWO_LAYER
  decide +kernel

theorem packed_ok (h : Sha) : ∀ p ∈ TWO_LAYER.val, @Unpacks ⟨h, files⟩ (fun _ => plain) p := by
  intro p hp
  have e : u8s (files p.pin.files).2.1.val = packed := by
    show u8s (slice (packed.map (.ofNat _ ·.toNat))).val = packed
    decide +kernel
  show packedTest _ (u8s (files p.pin.files).1.val) (u8s (files p.pin.files).2.1.val) plain = true
  rw [e, packedTest, heads p hp]
  exact decodes

end Refine.Aggregate.Small
