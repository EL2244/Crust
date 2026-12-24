import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.KeyGeneration.EndShapeTop
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop
noncomputable section
namespace Rime.Estimates.Wide
open Classical Function Common Rime.Estimates.Keygen
section
variable {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (L : Layer I R α I' R' α')
  {L' : Layer I' R' α' I'' R'' α''} {P : L'.σ → Prop} (h : ∀ x s, P s → Leaves (P ·.2) (L'.host x s))
include h
theorem inner_keeps : ∀ y t, P t → Leaves (P ·.2) (L'.inner L.V y t)
  | .inl y, t, u => Shape.leaves_right (h y t u)
  | .inr _, _, u => fun _ => u
theorem comp_first {i} (f : Leaves (P ·.2) (L'.first i)) : Leaves (P ·.2.2) ((L.comp L').first i) :=
  leaves_bind (Shape.leaves_right f) fun _ u => leaves_bind (Shape.leaves_serve (inner_keeps L h) _ u) fun _ e => e
theorem comp_host (x) (s : (L.comp L').σ) (u : P s.2) : Leaves (P ·.2.2) ((L.comp L').host x s) :=
  leaves_bind (Shape.leaves_serve (inner_keeps L h) _ u) fun _ e => e
end
end Rime.Estimates.Wide
