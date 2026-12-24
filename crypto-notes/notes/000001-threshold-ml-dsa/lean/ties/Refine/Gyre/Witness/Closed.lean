import Refine.Gyre.Main
import Refine.Gyre.Witness.Run
/-! # The witnesses of honest runs, with their hypotheses met by the top theorems -/
namespace Refine.Gyre.Witness
/-- On 64-bit words, the conclusion of `signs_once` rests on the premise on signing alone. -/
theorem signs_closed (w : Words64) {vk sk} (h : Signers vk sk) {k : _root_.Gyre.Circuit.KeyDraw} (hE : Ends k.2.2) (ctx m) (hc) (hm) :
    type_of% (signs_once (fun O a => Main.runSigns O w a) h hE ctx m hc hm) :=
  signs_once (fun O a => Main.runSigns O w a) h hE ctx m hc hm
/-- The same for `stores_once`. -/
theorem stores_closed (w : Words64) {vk sk} (h : Signers vk sk) : type_of% (stores_once w (fun O a => Main.members O w a) h) :=
  stores_once w (fun O a => Main.members O w a) h
/-- The hashes of hash.rs meet `Sound`, if the KEM's keys are valid and signatures are no longer than ML-DSA-87's. -/
theorem sound_real (κ : _root_.Gyre.Party.Fixed) (h : ∀ s, s.length = 64 → κ.validKey (κ.kemKey s) ∧ (κ.kemKey s).length = 1568)
    (hs : ∀ sk m rnd, (κ.sign sk m rnd).length ≤ 4627) : _root_.Gyre.Party.Sound (Hash.real κ) :=
  ⟨by simp [Hash.real, _root_.Gyre.Party.oracles], by simp [Hash.real, _root_.Gyre.Party.oracles, Refine.Mldsa.read], h, fun _ _ _ _ => by
    simp only [Hash.real, _root_.Gyre.Party.oracles]; split_ifs; exacts [hs .., (List.length_replicate ..).le]⟩
end Refine.Gyre.Witness
