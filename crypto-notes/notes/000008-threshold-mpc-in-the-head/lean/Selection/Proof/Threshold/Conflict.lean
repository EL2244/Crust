import Selection.Spec.ThresholdStatement
import Selection.Proof.Threshold.Votes
/-! The search in one pass finds two values under one key exactly if there are such. -/
namespace Selection.Thr
open Protocol
variable {κ β : Type} [DecidableEq κ] [DecidableEq β]

omit [DecidableEq β] in
theorem mem_of_lookup {seen : List (κ × β)} {k y} (h : seen.lookup k = some y) : (k, y) ∈ seen := by
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.1 h
  simp

theorem conflict_some {entries seen : List (κ × β)} {x y} (h : conflict entries seen = some (x, y)) :
    x ≠ y ∧ ∃ k, (k, x) ∈ entries ++ seen ∧ (k, y) ∈ entries ++ seen := by
  fun_induction conflict entries seen with
  | case1 => cases h
  | case2 k a entries seen _ ih =>
    obtain ⟨ne, j, p, q⟩ := ih h
    exact ⟨ne, j, by grind, by grind⟩
  | case3 k entries seen a _ ih =>
    obtain ⟨ne, j, p, q⟩ := ih h
    exact ⟨ne, j, by grind, by grind⟩
  | case4 k a entries seen b e ne =>
    cases h
    exact ⟨ne, k, by simp, by simp [mem_of_lookup e]⟩

def OneValue (l : List (κ × β)) : Prop := ∀ k x y, (k, x) ∈ l → (k, y) ∈ l → x = y

theorem conflict_none {entries seen : List (κ × β)} (h : conflict entries seen = none) (hs : OneValue seen) :
    OneValue (entries ++ seen) := by
  fun_induction conflict entries seen with
  | case1 => exact hs
  | case2 k a entries seen e ih =>
    have fresh (y) (m : (k, y) ∈ seen) : False := by simpa using List.lookup_eq_none_iff.1 e _ m
    have := ih h fun j x y p q => by have := hs j x y; grind
    exact fun j x y p q => this j x y (by grind) (by grind)
  | case3 k entries seen a e ih =>
    have := mem_of_lookup e
    exact fun j x y p q => ih h hs j x y (by grind) (by grind)
  | case4 => cases h

theorem conflict_eq_none {entries : List (κ × β)} : conflict entries [] = none ↔ OneValue entries := by
  refine ⟨fun h => by simpa using conflict_none h nofun, fun h => ?_⟩
  cases e : conflict entries [] with
  | none => rfl
  | some p =>
    obtain ⟨ne, k, a, b⟩ := conflict_some (x := p.1) (y := p.2) e
    exact absurd (h k _ _ (by simpa using a) (by simpa using b)) ne

/-- The search of the collision finder, over messages with two keys each. -/
theorem either_key {κ' : Type} [DecidableEq κ'] (f : β → κ) (g : β → κ') (l : List β) {hit}
    (hf : (conflict (l.map fun m => (f m, m)) []).or (conflict (l.map fun m => (g m, m)) []) = hit) :
    (hit = none → ∀ a ∈ l, ∀ b ∈ l, f a = f b ∨ g a = g b → a = b) ∧
    ∀ a b, hit = some (a, b) → a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ (f a = f b ∨ g a = g b) := by
  subst hf
  refine ⟨fun h a ha b hb e => ?_, fun a b h => ?_⟩
  · obtain ⟨h1, h2⟩ := Option.or_eq_none_iff.1 h
    rcases e with e | e
    · exact conflict_eq_none.1 h1 (f a) a b (List.mem_map.2 ⟨a, ha, rfl⟩) (List.mem_map.2 ⟨b, hb, by rw [e]⟩)
    · exact conflict_eq_none.1 h2 (g a) a b (List.mem_map.2 ⟨a, ha, rfl⟩) (List.mem_map.2 ⟨b, hb, by rw [e]⟩)
  · rcases Option.or_eq_some_iff.1 h with h | ⟨-, h⟩ <;> obtain ⟨ne, k, p, q⟩ := conflict_some h <;> grind

end Selection.Thr

namespace Selection.Protocol
open Thr

theorem singleUseInOnePass : SingleUseInOnePass := fun G votes => by
  rw [Bool.eq_iff_iff, singleUse_iff, Option.isNone_iff_eq_none, conflict_eq_none]
  simp only [OneValue, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro h _ _ _ ⟨u, ⟨hu, cu⟩, rfl, rfl⟩ ⟨v, ⟨hv, cv⟩, e, rfl⟩
    exact h u hu v hv cu cv e.symm
  · exact fun h u hu v hv cu cv e => h _ _ _ ⟨u, ⟨hu, cu⟩, rfl, rfl⟩ ⟨v, ⟨hv, cv⟩, e.symm, rfl⟩

end Selection.Protocol
