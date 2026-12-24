import Refine.MoulinMajorityFull.KeyOnly.Proof.Code
import Refine.MoulinMajorityFull.KeyOnly.Proof.Values
import Refine.MoulinMajorityFull.Main.Keys
import Refine.MoulinMajorityFull.Main.Disks
import Refine.MoulinMajorityFull.Main.Unsigned
/-! # The bound over key-only forgery: the theorems -/
namespace Refine.MoulinMajorityFull
open MoulinMajority
theorem key_only_values : KeyOnlyValues := KeyOnly.values
variable (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
  (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ)
include hw hE laws
theorem KeyOnly.transfers : ForEachVerdict fun win => KeyOnly.Transfer win N fun G => signerProgram (G := G) E := by
  have t {win : Verdict} (hK : ∀ (G : Setup) (k : Kit G), k.Ok → k.Takes → ∀ r M, Reach k M → Keeps k N (signerProgram E) r M
      (besideFedCombined k (relayPlain k N (finEnd (G := G))) outEnd) fun g o w => win k g o w) : KeyOnly.Transfer win N fun G => signerProgram (G := G) E :=
    fun G k ok tk r => transfer_besideCombined k N (signerProgram E) r (relayPlain k N finEnd) outEnd (relayPlain_passes k N _) (hK G k ok tk r)
      (besideProgCombined_sc k _ outEnd (beside_sourced k ok N))
  exact ⟨fun _ k ok tk => transfer_signer hw E hE laws k ok tk N,
    t fun G k ok tk r M hR => keeps_of_refines (signerProgram_refines hw E hE laws) (fun _ s => keyFits hw k tk s)
      (fun _ a _ _ hs h => (lostKeys_same k a hs).1 h)
      (keeps_lostKeys k N (qParts E) r M ok.1 ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR),
    t fun G k ok tk r M hR => keeps_signer_disks hw E hE laws k ok tk N r M hR,
    t fun G k ok tk r M hR => keeps_of_refines (signerProgram_refines hw E hE laws) (fun _ s => keyFits hw k tk s)
      (fun _ a _ _ hs h => (lostUnsigned_same k a hs).1 h)
      (keeps_lostUnsigned k N (qParts E) r M ok.1 ok (fun y h => (tk.1 y).2 h) hw (partyQParts_sound hw E hE laws) hR)⟩
/-- For classical attackers the bounds over key-only forgery and EUF-CMA hold on the translated Signer, under the premises of Main.Signer on words and on
the outside class. -/
theorem bound_signer_key_only : ForEachVerdict fun win => KeyOnlyOnCode win N fun G => signerProgram (G := G) E :=
  let ⟨a, b, c, d⟩ := KeyOnly.transfers hw E hE laws N
  ⟨KeyOnly.of_transfer a, KeyOnly.of_transfer b, KeyOnly.of_transfer c, KeyOnly.of_transfer d⟩
/-- The same at circuits, for quantum and for classical attackers. -/
theorem bound_signer_key_only_at_circuits : ForEachVerdict fun win => KeyOnlyAtCircuits win N fun G => signerProgram (G := G) E :=
  let ⟨a, b, c, d⟩ := KeyOnly.transfers hw E hE laws N
  ⟨KeyOnly.at_circuits a, KeyOnly.at_circuits b, KeyOnly.at_circuits c, KeyOnly.at_circuits d⟩
end Refine.MoulinMajorityFull
