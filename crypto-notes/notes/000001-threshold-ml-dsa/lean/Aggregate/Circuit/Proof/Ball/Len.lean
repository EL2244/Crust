import Aggregate.Circuit.Proof.BallBase.Len
import Aggregate.Circuit.Statement.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout8)

theorem step1_masked8 : ∀ x ∈ step1 L, x.Masked := by
  unfold step1
  refine foldl_inv (fun l : List AndW => ∀ x ∈ l, x.Masked) _ ?_ _ _ (by simp)
  intro s v hs
  unfold step1Word
  exact push_masked _ (push_masked _ hs _ _ _ _) _ _ _ _

theorem step2_masked8 : ∀ x ∈ step2 L, x.Masked := by
  unfold step2
  exact foldl_inv (fun l : List AndW => ∀ x ∈ l, x.Masked) _
    (fun s a hs => push_masked _ hs _ _ _ _) _ _ (by simp)

theorem stage_masked8 (acc : List AndW) (x : List WordExpr) (l : ℕ) (hacc : ∀ y ∈ acc, y.Masked) :
    ∀ y ∈ (stage L acc x l).1, y.Masked := by
  unfold stage
  dsimp only
  split_ifs
  · refine foldl_inv (fun st : List AndW × List WordExpr => ∀ y ∈ st.1, y.Masked) _ ?_ _ _ hacc
    intro s v hs
    exact push_masked _ hs _ _ _ _
  · refine foldl_inv (fun st : List AndW × List WordExpr => ∀ y ∈ st.1, y.Masked) _ ?_ _ _ hacc
    intro s v hs
    exact push_masked _ hs _ _ _ _
  · refine foldl_inv (fun st : List AndW × List WordExpr => ∀ y ∈ st.1, y.Masked) _ ?_ _ _ hacc
    intro s v hs
    split_ifs
    · exact push_masked _ hs _ _ _ _
    · exact hs

theorem step3_masked8 : ∀ x ∈ step3 L, x.Masked := by
  unfold step3
  refine foldl_inv (fun st : List AndW × List WordExpr => ∀ y ∈ st.1, y.Masked) _ ?_ _ _ (by simp)
  intro s l hs
  exact stage_masked8 L s.1 s.2 l hs

theorem sibAnds8_masked : ∀ x ∈ sibAnds8 L, x.Masked := by
  intro x hx
  simp only [sibAnds8, List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact step1_masked8 L x h
  · exact step2_masked8 L x h
  · exact step3_masked8 L x h
  · exact step4_masked L.proj x h

theorem step1_length8 : (step1 L).length = 64 := by
  unfold step1
  rw [foldl_length_add 2 _ (fun s a => by simp [step1Word, push])]
  simp

end Aggregate.Circuit.Rounds.Circ.Ball8
