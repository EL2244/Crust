import MoulinCores.Witness.Tiny

/-! # Items of other preparers -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical

/-- The small profile with two crews: one signer set, with two sets of preparers. -/
abbrev twoCrews : Profile := { tiny 0 with Crew := Bool, signers := fun _ => univ, openers := fun _ _ => univ }
theorem twoCrews_ok : twoCrews.Ok :=
  have h := tiny_ok 0
  ⟨h.scale, ⟨h.sizes.1, h.sizes.2.1, fun _ => h.sizes.2.2 ()⟩, h.widths, h.stages, fun _ => h.openers (), fun _ => h.places (), h.range⟩
/-- A request for one attempt under a crew, on the nonce of batch 0. -/
def attemptBy (c : Bool) (carried : Option Name) : Request twoCrews := ⟨.attempts, c, 1, fun _ => (0, 0), fun _ _ => carried⟩
/-- Batch 0 made a nonce and batch 1 a block, both under the first crew, and the signer holds both as free. Batch 2 has the request `r`. -/
def holding (k : Public) (r : Request twoCrews) : Book twoCrews where
  key := some k
  keyed := True
  requests := [⟨.nonces, false, 1, 0, fun _ _ => none⟩, attemptBy false none, r]
  status _ n := if n < 2 then .passed else .idle
  held _ y := if y = .nonce (0, 0) ∨ y = .block ((1, 0), 0) then some .free else none
/-- The signer's join of batch 2 is accepted. -/
def Joins (k : Public) (r : Request twoCrews) : Prop :=
  ∃ B, Book.step ∅ ⟨1, 1⟩ (.act 2 (.join 0)) (holding k r) = pure (some (), B)

theorem joins_iff (k : Public) (c : Bool) (carried : Option Name) :
    Joins k (attemptBy c carried) ↔ ∀ y, (attemptBy c carried).Carries y → (holding k (attemptBy c carried)).Free 0 c y := by
  have e : Book.step ∅ ⟨1, 1⟩ (.act 2 (.join 0)) (holding k (attemptBy c carried)) =
      (holding k (attemptBy c carried)).act ∅ ⟨1, 1⟩ k.pk 2 (attemptBy c carried) (.join 0) := rfl
  rw [Joins, e]
  simp only [Book.act]
  split_ifs with h
  · exact ⟨fun _ => h.2.2.2, fun _ => ⟨_, rfl⟩⟩
  · refine ⟨fun ⟨_, e⟩ => (by cases e), fun f => (h ⟨by simp, by simp [holding], fun i i' y a b => ?_, f⟩).elim⟩
    have : i < 1 := a.1
    have : i' < 1 := b.1
    omega

/-- **A nonce serves under other preparers, and a block does not.** A signer joins an attempt of the second crew on a nonce of the first. It joins on
the block under the first crew alone. -/
theorem other_preparers (k : Public) : twoCrews.Ok ∧ Joins k (attemptBy true none) ∧ Joins k (attemptBy false (some (1, 0))) ∧
    ¬ Joins k (attemptBy true (some (1, 0))) := by
  have nonce (c r) : (holding k r).Free 0 c (.nonce (0, 0)) := ⟨by simp [holding], _, rfl, rfl, fun _ e => by cases e⟩
  simp only [joins_iff]
  refine ⟨twoCrews_ok, ?_, ?_, fun h => ?_⟩
  · rintro y ⟨-, i, -, rfl | ⟨_, _, e, -⟩⟩
    · exact nonce _ _
    · cases e
  · rintro y ⟨-, i, -, rfl | ⟨b, a, e, rfl⟩⟩
    · exact nonce _ _
    · cases e
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact ⟨by simp [holding], _, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨-, r, e, -, c⟩ := h (.block ((1, 0), 0)) ⟨rfl, 0, one_pos, .inr ⟨0, _, rfl, rfl⟩⟩
    cases e
    cases c _ rfl

end MoulinCores.Witness
