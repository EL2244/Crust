import Aggregate.Circuit.Proof.Gates.Linear
import Aggregate.Circuit.Statement.BallBase

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

theorem foldl_inv {α σ : Type} (P : σ → Prop) (f : σ → α → σ) (h : ∀ s a, P s → P (f s a)) :
    ∀ (l : List α) (s : σ), P s → P (l.foldl f s)
  | [], _, hs => hs
  | a :: l, s, hs => foldl_inv P f h l (f s a) (h s a hs)

variable (L : SibLayout)

theorem step4_masked : ∀ x ∈ step4 L, x.Masked := by
  unfold step4
  refine foldl_inv (fun l : List AndW => ∀ x ∈ l, x.Masked) _ ?_ _ _ ?_
  · intro s bin hs
    unfold binRows
    simp only []
    refine push_masked _ (push_masked _ (push_masked _ (push_masked _ ?_ _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _
    exact foldl_inv (fun l : List AndW => ∀ x ∈ l, x.Masked) _
      (fun s a hs => push_masked _ hs _ _ _ _) _ _ hs
  · unfold step4Planes
    exact foldl_inv (fun l : List AndW => ∀ x ∈ l, x.Masked) _
      (fun s a hs => push_masked _ hs _ _ _ _) _ _ (by simp)

theorem foldl_length_add {α σ : Type} (k : ℕ) (f : List σ → α → List σ) (h : ∀ s a, (f s a).length = s.length + k) :
    ∀ (l : List α) (s : List σ), (l.foldl f s).length = s.length + k * l.length
  | [], s => by simp
  | a :: l, s => by rw [List.foldl_cons, foldl_length_add k f h l, h]; simp; ring

end Aggregate.Circuit.Rounds.Circ
