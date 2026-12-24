import Refine.GlazeLasting.Proof.Argue.Plain.Setup
import Refine.GlazeLasting.Proof.Argue.Plain.Arg.Check
/-! # The verifier after the combinations -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Plain
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)

theorem check_runs (w64 : Words64) {su S pairs} (h : SetupIs su S pairs) (c : Slice U8) (hc : c.length ≤ 136) (root : Digest) (x : Bytes)
    (hr : Padded root x ∧ x.length = S.hash) (test offsets : Slice Fp) (V : List F) (hv : Holds test.val V ∧ V.length = S.tests * S.span)
    (off : ℕ → F) (ho : Holds offsets.val ((List.range (25 * S.rows)).map off)) (sums : Slice argument.Sum) (laws : List Law)
    (hs : SumsAre sums.val laws S pairs) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) {B : Bytes} (hB : B.length < 2 ^ 32) {s}
    (r : glaze_proof.pack.Reader) (hat : At B r s) :
    Runs (argument.check su c root test offsets sums t r) (check cshake S (bytes c.val) pairs x V off laws l T B s) fun r y =>
      r.1.map (·.val) = y.map (·.1) ∧ ∀ z ∈ y, At B r.2 z.2 ∧ z.1 ≤ S.mostNodes :=
  check_runs' w64 h hB c hc root x hr test offsets V hv off ho sums laws hs t ht r hat

end Refine.GlazeLasting.Argue.Plain
