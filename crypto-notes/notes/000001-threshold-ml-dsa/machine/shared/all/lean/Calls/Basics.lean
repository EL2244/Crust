import Lean.Elab.Tactic.ElabTerm
/-! Conventions of the proofs about calls and games, and some facts on lists. -/
attribute [instance low] Classical.propDecidable
attribute [refl] Nat.le_refl Int.le_refl Rat.le_refl

open Lean Elab Tactic in
/-- Puts the arguments into the bodies of the functions that the goal applies. -/
elab "beta_goal" : tactic =>
  liftMetaTactic1 fun g => do some <$> g.replaceTargetDefEq (← Core.betaReduce (← instantiateMVars (← g.getType)))

namespace Basics
variable {α β : Type}

theorem flatMap_congr {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g :=
  congrArg List.flatten (List.map_congr_left h) |> (List.flatMap_def.trans · |>.trans List.flatMap_def.symm)
theorem at_idxOf [BEq α] [LawfulBEq α] {l : List α} {a : α} (h : a ∈ l) : l[l.idxOf a]? = some a := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]
theorem nodup_map {l : List α} {f : α → β} (d : l.Nodup) (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.2 (d.imp_of_mem fun ma mb n e => n (h _ ma _ mb e))
theorem getD_append (l l' : List α) (d : α) (n : Nat) (h : n < l.length) : (l ++ l').getD n d = l.getD n d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_map (l : List α) (d : α) {n : Nat} (f : α → β) : (l.map f).getD n (f d) = f (l.getD n d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[n]? <;> rfl
theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] {a b : α} (h : p ↔ q) : (if p then a else b) = if q then a else b := by
  by_cases c : p
  · rw [if_pos c, if_pos (h.1 c)]
  · rw [if_neg c, if_neg (c ∘ h.2)]
end Basics
