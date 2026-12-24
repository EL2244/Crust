import Refine.MoulinSealedBound.Chosen.Statement
import Refine.MoulinSealedBound.ChosenMoves.Statement
import Refine.MoulinSealedBound.Moves.Statement
/-! # The test on bids in the sealed games on the code reads lengths alone

World.move and lift both stop a bid that is not Short, so the bounds would also hold if Short barred a kind of task or request. It reads lengths alone. Past this test, the claims same_words tie each game to its game on bytes. -/
namespace Refine.MoulinSealedBound
open Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes
open MoulinMajority.Sessions (types)
open Refine.Moulin (part)

/-- In the games on sealed batches, with key generation and with falls, each command, copy and stop passes, and so does each bid on a string under 2^60 bytes. -/
def ByLength : Prop := ∀ (G : Setup) (V : Type), let S := Short (G := G) (V := V)
  (∀ c, S (.inl c)) ∧ (∀ p p', S (.inr (.copy p p')) ∧ S (.inr (.feed p .stop))) ∧ ∀ y : Bytes, y.length < 2 ^ 60 → (∀ p t u, S (.inr (.open p y t u))) ∧
    ∀ p k, S (.inr (.feed p (.reply y))) ∧ S (.inr (.feed p (.handed y))) ∧ S (.inr (.feed p (.sign k y))) ∧ S (.inr (.feed p (.online k y)))
/-- The same with chosen keys. -/
def Chosen.ByLength : Prop := ∀ G : Setup, let S := Chosen.Brief (G := G)
  (∀ c, S (.inl c)) ∧ (∀ p p', S (.inr (.copy p p'))) ∧ (∀ p y, MoulinSealedBound.Short (G := G) (V := Unit) (.inr (.feed p y)) → S (.inr (.feed p y))) ∧
  ∀ p (y about : Bytes) t u, y.length < 2 ^ 60 → about.length < 2 ^ 60 → S (.inr (.open p y t u about))
/-- The same with resharing, also beside falls, where a task for a new party names its sharing by 64 bytes and the strings of a key file stay under 2^58 bytes. -/
def Moves.ByLength : Prop := ∀ G : Setup, let S := Moves.Short (G := G)
  (∀ c, S (.inl c)) ∧ (∀ p p', S (.inr (.copy p p'))) ∧ (∀ p y, MoulinSealedBound.Short (G := G) (V := Unit) (.inr (.feed p y)) → S (.inr (.feed p y))) ∧
  (∀ p (y : Bytes) t u joins, y.length < 2 ^ 60 → (joins ≠ none → (part y 5).length = 64) → S (.inr (.open p y t u joins))) ∧
  ∀ p k (r y : Bytes), r.length < 2 ^ 58 → y.length < 2 ^ 58 → S (.inr (.file p k r y))
/-- The same with resharing and chosen keys. -/
def ChosenMoves.ByLength : Prop := ∀ G : Setup, let S := ChosenMoves.Short (G := G)
  (∀ c, S (.inl c)) ∧ (∀ p p', S (.inr (.copy p p'))) ∧ (∀ p y, MoulinSealedBound.Short (G := G) (V := Unit) (.inr (.feed p y)) → S (.inr (.feed p y))) ∧
  (∀ p (y old new : Bytes) t u joins, y.length < 2 ^ 60 → old.length < 2 ^ 60 → new.length < 2 ^ 60 → (joins ≠ none → (part y 5).length = 64) →
    S (.inr (.open p y t u joins old new))) ∧ ∀ p k (r y : Bytes), r.length < 2 ^ 58 → y.length < 2 ^ 58 → S (.inr (.file p k r y))
theorem by_length : ByLength ∧ Chosen.ByLength ∧ Moves.ByLength ∧ ChosenMoves.ByLength :=
  ⟨fun _ _ => ⟨fun _ => trivial, fun _ _ => ⟨trivial, trivial⟩, fun _ h => ⟨fun _ _ _ => h, fun _ _ => ⟨h, h, h, h⟩⟩⟩,
    fun _ => ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ h => h, fun _ _ _ _ _ a b => ⟨a, b⟩⟩,
    fun _ => ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ h => h, fun _ _ _ _ _ a d => ⟨a, fun e => d (Option.isSome_iff_ne_none.1 e)⟩, fun _ _ _ _ a b => ⟨a, b⟩⟩,
    fun _ => ⟨fun _ => trivial, fun _ _ => trivial, fun _ _ h => h, fun _ _ _ _ _ _ _ a b c d => ⟨a, fun e => d (Option.isSome_iff_ne_none.1 e), b, c⟩,
      fun _ _ _ _ a b => ⟨a, b⟩⟩⟩
end Refine.MoulinSealedBound
