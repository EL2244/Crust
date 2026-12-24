import Common.Threshold.Coordinated
/-! # Courses of the game at fixed oracles

A witness chooses the oracles and the draws. A *course* is a state of the game that some moves reach, where each answer is one that
the game can give. A course shows that an event is possible at these oracles. It bounds no chance from below, beyond 0, and under
random oracles the chosen answers can be as rare as any others. So a course is no claim of `Model.Reaches`. -/
noncomputable section
namespace Common.Threshold
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The states that moves can reach at the oracles g, with the machines of C corrupt from the start. -/
inductive Model.Course (M : Model S) (g : (x : O) → RO x) (C : Finset τ.Id) : Config S → Prop
  | first {y} : y ∈ (fixed g S.setup).support → Course M g C ⟨⟨y.1, C.toList.map .corrupt⟩, y.2.1, y.2.2⟩
  | step {x c y c'} : Course M g C c → (y, c') ∈ (fixed g (M.answer x c)).support → Course M g C c'
/-- If a course ends where a goal is met, some adversary meets the goal at these oracles with a chance above 0. -/
def CourseHasChance : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) g C c (win : Goal S α) (a : α),
  M.Course g C c → fixed g (win a c) = .pure True → ∃ A, 0 < M.adv (.fixed g) C win A
/-- The newest event is the coordinator's last step of the session p on the input x, and σ is the one note of the session. -/
def Log.EndsIn {X : Type} {F : S.Forming X} (w : Log F.scheme) (p : Session τ) (x : X) (σ : τ.Sig) : Prop :=
  w.events.head? = some (.step p.i p.run (.inr (.inr x)) F.quiet [.signature σ]) ∧ w.notes p.i p.run = [.signature σ]
end Common.Threshold
