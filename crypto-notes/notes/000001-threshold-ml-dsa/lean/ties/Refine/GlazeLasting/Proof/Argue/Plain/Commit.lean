import Refine.GlazeLasting.Proof.Argue.Plain.Commit.Finish
import Refine.GlazeLasting.Proof.Argue.Plain.Cap
import Refine.GlazeJoined.Proof.Writer
import Refine.GlazeLasting.Proof.Argue.Plain.Wanted
/-! # The commitment of a prover, and its steps after the combinations -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Plain
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs

variable (w64 : Words64) {su S pairs} (h : SetupIs su S pairs) (c : Slice U8) (hc : c.length ≤ 130)
include w64 h hc
theorem commit_runs (values : Slice Fp) (w : List F) (hw : Holds values.val w ∧ w.length = 25 * S.rows) {f i} (s : mldsa.keccak.Stream) (hs : Gives s f i) :
    Runs (argument.commit su c values s) (commit cshake S (bytes c.val) w f i) fun r y =>
      Padded r.1.1 (y.digest cshake S (bytes c.val)) ∧ text r.1.2 = y.cap ∧ y.cap.length = 512 * S.hash := commits' h w64 c hc values w hw s hs
theorem reopen_runs (values : Slice Fp) (w : List F) (hw : Holds values.val w ∧ w.length = 25 * S.rows) {f i} (s : mldsa.keccak.Stream) (hs : Gives s f i)
    (cap : Slice U8) (hl : cap.length = 512 * S.hash) :
    Runs (argument.reopen su c values s cap) (reopen cshake S (bytes c.val) w f i (bytes cap.val)) fun r y => ∃ x ∈ r.1, HeldIs x S y :=
  reopens h c hc values w hw s hs cap hl
theorem finish_runs (x : argument.Committed) (y : Held) (hx : HeldIs x S y) (offsets : Slice Fp) (off : ℕ → F)
    (ho : Holds offsets.val ((List.range (25 * S.rows)).map off)) (sums : Slice argument.Sum) (laws : List Law) (hs : SumsAre sums.val laws S pairs)
    {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (out : argument.Writer) (b : List Bool) (hb : Wrote out b ∧ b.length < 2 ^ 30) :
    Runs (argument.finish su c x offsets sums t out) (finish cshake S (bytes c.val) pairs y off laws l T) fun r (z : Option (List Bool)) =>
      (r.1 = true ↔ z ≠ none) ∧ ∀ u, z = some u → Wrote r.2 (b ++ u) := finishes w64 h x y hx c hc offsets off ho sums laws hs t ht out b hb
omit w64 h hc in
/-- The bits that finish adds. -/
theorem finish_length {H S ctx pairs y off laws l T u} (f : Fine S) (h : finish H S ctx pairs y off laws l T = some (some u)) :
    u.length + 8 * S.hash + 44 * (S.tests * S.span) ≤ S.fixedBits + 8 * (S.mostNodes * S.hash) := finish_size f h

end Refine.GlazeLasting.Argue.Plain
