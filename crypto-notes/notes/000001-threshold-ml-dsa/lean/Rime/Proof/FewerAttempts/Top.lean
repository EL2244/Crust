import Rime.Proof.FewerAttempts.Spec
namespace Rime.Fewer
open Shared.Games Rime.Encoding
theorem written : Written := fun _ w p => ⟨fun e => by simp [paramsBytes, Wire.attemptBytes, e],
  fun K e => by simp [paramsBytes, Wire.attemptBytes, e, le16]⟩
theorem apart : Apart := fun ρ h ρ' h' W W' w w' p p' e => by
  have a := allowed_sizes ρ h; have b := allowed_sizes ρ' h'
  rw [(written _ _ p).2 _ rfl, (written _ _ p').2 _ rfl] at e
  simp only [List.cons_append, List.nil_append, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat] at e
  omega
theorem wires : Wires := fun _ _ w => ⟨fun h => ⟨⟨h.1.vk, h.1.ek, h.1.ct, h.1.vkLen, h.1.ekLen⟩, h.2⟩,
  fun _ h => ⟨⟨h.1.vk, h.1.ek, h.1.ct, h.1.vkLen, h.1.ekLen⟩, h.2⟩, fun h => by
    have := w.suite.2; show (w.suite.val + 32) % 256 = _; omega⟩
theorem claims : Claims := ⟨⟨fun _ => mem_allowed, fun _ => allowed_of_listed⟩, written,
  wires, apart, by unfold Needed; decide +kernel⟩
end Rime.Fewer
