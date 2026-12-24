import Refine.SeedEngine.Proof.Bundle.SendBits
import Refine.SeedEngine.Proof.Bundle.SendS
import Refine.SeedEngine.Proof.Bundle.Model
import Refine.SeedEngine.Proof.Bundle.Rings
/-! # The bundles that a holder sends -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof

theorem slotsShort_holds : SlotsShort := by
  intro t h
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  obtain ⟨π, hπ⟩ := fieldP_holds.2.2.2 t.n.val (by omega)
  refine ⟨π, ⟨fun s => slotS s, fun s j => ?_, fun s u ne => ?_⟩, hπ, fun _ => rfl⟩
  · have := Rabin.isUnit_sub_p (a := 0) (b := s.val + (j.val + 1)) (by omega) (by omega) (by omega)
    rw [hπ, slotS, pointS]
    convert this using 1
    push_cast; ring
  · have := Rabin.isUnit_sub_p (a := u.val) (b := s.val) (by omega) (by omega) (Fin.val_ne_of_ne ne).symm
    rw [slotS, slotS]
    convert this using 1
    ring

theorem sendsBundles_holds : SendsBundles := by
  intro W P k s x r g out h h1 h2
  have bits : (planeBytes (deg P) ((List.range (bundle P r.val .Bit)).map (bitPoint k P x r.val (bytes g.val)))).length =
      deg P * bundle P r.val .Bit / 8 := planeBytes_length Framed.eight_dvd _ (by simp)
  refine ⟨RingBundle.send_rings_spec W k r g out h h1 h2, ⟨?_, RingBundle.bytes_length k _⟩, fun hk ht hs hp hd hd' ho => ?_⟩
  · simp [bundles, bundledFirst, bits, pack, ringBytes, Nat.add_assoc]
  · have small := h.bundledFirst_lt h1 h2
    unfold bundle.send
    refine spec_bind (send_bits_spec W r g out h h1 h2 hk ht hs hp ho) fun a ha => ?_
    have la := congrArg List.length ha
    rw [List.length_append, bits, bytes_length, bytes_length] at la
    refine spec_bind (send_residues_spec W r g a h h1 h2 hk ht hs hp hd (by rw [bundledFirst] at small; omega)) fun b hb => ?_
    have lb := congrArg List.length hb
    simp only [List.length_append, bytes_length, pack, le_length, List.length_map, List.length_range] at lb
    refine spec_mono (send_shorts_spec W r g b h h1 h2 hk ht hs hp hd' (by simp only [bundledFirst, ringBytes] at small; omega)) fun c hc => ?_
    rw [hc, hb, ha, bundles, List.append_assoc, List.append_assoc, List.append_assoc]

end Refine.SeedEngine.Batch.Proof
