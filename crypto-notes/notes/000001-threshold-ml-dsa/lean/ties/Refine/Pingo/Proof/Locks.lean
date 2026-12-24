import Refine.Pingo.Proof.Locks.Keys
import Refine.Pingo.Proof.Locks.BitSums
import Refine.Pingo.Proof.Locks.BitPoints
import Refine.Pingo.Proof.Locks.Views
/-! # Locks, bits, the list and the view -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem locks : Laws → Locks := fun hx hw _ _ _ _ _ _ _ _ h =>
  ⟨locks_spec hx hw h, fun x hi => ⟨bit_sums_spec hx hw h x hi, bit_points_spec hx hw h x hi⟩⟩

end Refine.Pingo
