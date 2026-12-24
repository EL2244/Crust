import Refine.MoulinUnaided.Proof.DealCode
/-! # Premises of the claims, proved of the translated code -/
namespace Refine.MoulinUnaided.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP Rust moulin_unaided moulin_mpc Refine.MoulinUnaided.Wire

/-- A share keeps, for each other party, 32 bytes of the PRF under the pair key of the session, at the label stored. This label
differs from the other 14 labels of the PRF in moulin-mpc and moulin-unaided. -/
theorem stored_apart [Ext] : (Wide → ∀ n ch, ChannelIs n ch → ch.party → ∀ s, ch.place ∈ ch.parties.places (sideOf s) →
      deal.stored_keys n s ⦃ y => bytes y.val = (ch.parties.places (sideOf s)).flatMap fun j => if j = ch.place then List.replicate 32 0 else
        (calls.prf (ch.key j) (bytes labels.STORED.val) [ch.parties.number (min ch.place j), ch.parties.number (max ch.place j), ch.sid]).first 32 ⦄) ∧
    labels.STORED ∉ [labels.ECHO, labels.ENCRYPT, labels.PREP, labels.REVEAL, labels.CHECK, labels.COINS, labels.DRAW, labels.NONCE, labels.PAIR,
      labels.LOAD, labels.SHARE, labels.NONCE_PAD, labels.ONLINE, labels.MARK] := by
  have lab : bytes labels.STORED.val = purpose "stored" := by unfold labels.STORED; rw [toStr_bytes _ (by decide)]; decide
  refine ⟨fun w n ch hn hp s hs => spec_mono (stored_keys_spec w hn hp s hs) fun y h => lab ▸ h.1, fun h => ?_⟩
  have := List.mem_map_of_mem (f := fun l : Str => bytes l.val) h
  simp (disch := decide) only [List.map, global_simps, toStr_bytes] at this
  revert this; decide
end Refine.MoulinUnaided.Laws
