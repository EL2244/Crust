import Refine.MoulinHelpedSealed.ChosenMoves.Statement
/-! # The test on strings in the sealed games on the code

World.move and lift both stop a bid that is not Short, so the bounds would also hold if Short barred a kind of task or request. It reads lengths alone.
The other refusals of these games (a corrupt party, an unknown key, a request that is not approved) are not read here. -/
namespace Refine.MoulinHelpedSealed
open Common Common.Threshold MoulinHelped MoulinHelped.Sealed.OnBytes
open MoulinHelped.Sessions (types)
open Refine.Helped (part)

/-- In the games on sealed batches and with key generation, each command, copy and stop passes, and so does each bid on a string under 2^60 bytes. -/
def ByLength : Prop := ∀ (G : Setup) (V : Type), let S := Short (G := G) (V := V)
  (∀ c, S (.inl c)) ∧ (∀ p p', S (.inr (.copy p p')) ∧ S (.inr (.feed p .stop))) ∧ ∀ y : Bytes, y.length < 2 ^ 60 → (∀ p t u, S (.inr (.open p y t u))) ∧
    ∀ p k, S (.inr (.feed p (.reply y))) ∧ S (.inr (.feed p (.handed y))) ∧ S (.inr (.feed p (.sign k y))) ∧ S (.inr (.feed p (.online k y)))
/-- The same with resharing, where a new party needs a name of 64 bytes and the strings of a key file stay under 2^58 bytes. -/
def ChosenMoves.ByLength : Prop := ∀ G : Setup, let S := ChosenMoves.Short (G := G)
  (∀ c, S (.inl c)) ∧ (∀ p p', S (.inr (.copy p p'))) ∧ (∀ p y, MoulinHelpedSealed.Short (G := G) (V := Unit) (.inr (.feed p y)) → S (.inr (.feed p y))) ∧
  (∀ p (y old new : Bytes) t u joins, y.length < 2 ^ 60 → old.length < 2 ^ 60 → new.length < 2 ^ 60 → (joins ≠ none → (part y 5).length = 64) →
    S (.inr (.open p y t u joins old new))) ∧ ∀ p k (r y : Bytes), r.length < 2 ^ 58 → y.length < 2 ^ 58 → S (.inr (.file p k r y))
theorem by_length : ByLength ∧ ChosenMoves.ByLength :=
  ⟨fun _ _ => ⟨fun _ => trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ h => ⟨fun _ _ _ => h, fun _ _ => ⟨h, h, h, h⟩⟩⟩,
    fun _ => ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ h => h, fun _ _ _ _ _ _ _ a b c d => ⟨a, fun e => d (Option.isSome_iff_ne_none.1 e), b, c⟩,
      fun _ _ _ _ a b => ⟨a, b⟩⟩⟩
end Refine.MoulinHelpedSealed
