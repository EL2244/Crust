import Graupel.Keygen.Links.Bytes.Statement
/-! # A writing for the digest of key generation, built -/
noncomputable section
namespace Graupel.Keygen.Links.Built
open Common

/-- **The premise on bytes is met by all tools**: the writing that keeps each input whole takes every history as formed, and the hash of the
tools reads it. This is not the specified encoding. -/
theorem written (T N C R) (J : Joint (Program.setup T N C R)) : ∃ (B : Type) (W : Bytes.Writing J.late.Name (J.late.Past ⊕ Part) B)
    (H : B ⊕ Digest × B → Digest), W.Takes J.late.hash H ∧ ∀ x, W.Formed x := by
  refine ⟨J.late.Name ⊕ J.late.Past ⊕ Part, ⟨fun x => (.inl x.1, x.2.map .inr), fun _ => True, fun x x' _ _ e =>
    Prod.ext (Sum.inl.inj (congrArg Prod.fst e)) (Sum.inr_injective.list_map (congrArg Prod.snd e))⟩,
    fun | .inl (.inl s) => J.late.hash (.inl s) | .inr (d, .inr c) => J.late.hash (.inr (d, c)) | _ => 0, fun x _ => ?_, fun _ => trivial⟩
  obtain ⟨s, l⟩ := x
  dsimp only
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.map_cons, Channels.chain, Channels.chain, ih trivial]
end Graupel.Keygen.Links.Built
