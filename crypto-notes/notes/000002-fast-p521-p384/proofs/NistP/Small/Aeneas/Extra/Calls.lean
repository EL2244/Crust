import NistP.Small.Aeneas.Extra.Api
import NistP.Small.Aeneas.Extra.SecretApi
import NistP.Small.Aeneas.Extra.DecompressApi
import NistP.Small.Aeneas.Extra.HalfApi
import NistP.Small.Aeneas.Extra.BatchApi
import NistP.Small.Aeneas.Fields
/-! # What the further calls promise, together (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
variable {C : Curve} (K : Kit C) {L : Usize}

structure Replies (e : curve.public.Extra L) : Prop where
  multiplies : Multiplies C e
  decompresses : Decompresses C e
  verifies : Verifies (C := C) e
  check_claims : ∀ w room claims random, curve.public.Extra.check_claims e w room claims random ⦃ y => Checked C room claims.val random.val y.1 ⦄

/-- A curve that was made can be extended, and then the further calls answer. -/
def Extensible (L : Usize) : Prop := (∀ c : curve.Curve L, Made K c → Extends K c) ∧ ∀ e : curve.public.Extra L, Extended K e → Replies (C := C) e

/-- What is asked of the assembly for the further runs, if the field has one. -/
def ServedMore : Prop := K.f.kind ≠ .P384 → K.f.kind ≠ .P521 → Further C K.D K.X (arch.assembly.machine K.f.kind) K.free

end NistP.Small.Aeneas
