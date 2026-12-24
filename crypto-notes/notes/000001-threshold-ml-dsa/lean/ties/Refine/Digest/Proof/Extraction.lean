import Refine.Digest.Proof.Decode
import Digest.Proof.Decode

/-! # The claims on the trapdoor, and extraction on the code -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

theorem trapdoors : Trapdoors :=
  ⟨from_coins_spec, fun k K m G c marked hk hm => encrypt_spec k K m G c marked hk hm,
    fun k K m G marked hk hm => fits_spec k K m G marked hk hm, fun k K m G d hk hm => decode_spec k K m G d hk hm⟩

theorem extraction : Extraction := by
  intro n c k m G j sum d X hn hk hm hfit hsum hop
  obtain ⟨k', e, hK⟩ := spec_imp_exists (from_coins_spec c)
  obtain rfl : k = k' := by rw [hk] at e; simpa using e
  refine spec_mono (decode_spec k _ sum _ d hK hsum) fun x hx => hx.trans ?_
  refine _root_.Digest.decoding G univ j _ _ X ⟨mem_univ _, by simpa using hn, fun r t => ?_, fun i _ => ?_⟩ hop
  · simpa using small_within (coins 1 c.val (16 * r.val + t.val))
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (fits_spec k _ (m i) (G i) (decide (i = j)) hK (hm i))
    obtain rfl : b = true := by rw [hfit i] at e; simpa using e.symm
    obtain ⟨E, hE, h⟩ := hb.1 rfl
    exact ⟨E, hE, by simpa [mark] using h⟩

end Refine.Digest
