import NistP.Small.Aeneas.Extra.SecretApi
import NistP.Small.Extra.Decompress
/-! # What decompress promises (statement) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable [Routines] (C : Curve) {L : Usize}

/-- count strings of the length of a compressed point -/
def cutUp (b : Bytes) (count : ℕ) : List Bytes := (List.range count).map (part (C.bytes + 1) b)

/-- For any number of points whose bytes can be counted -/
def Decompresses (e : curve.public.Extra L) : Prop := ∀ w (points : Slice (curve.Point L)) (compressed : Slice U8), 2 * C.bytes * points.length ≤ Usize.max →
  curve.public.Extra.decompress e w points compressed ⦃ y => let r := status y.1 :: shown (bl (flat (flat y.2.2.val)))
    if compressed.length = (C.bytes + 1) * points.length then Extra.Decompressed C (cutUp C (bl compressed.val) points.length) r else r = refusal (2 * C.bytes * points.length) ⦄

end NistP.Small.Aeneas
