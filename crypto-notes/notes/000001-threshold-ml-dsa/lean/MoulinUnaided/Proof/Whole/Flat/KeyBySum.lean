import Moulin.Proof.Majority.Roster.FlatSum
import MoulinUnaided.Proof.Whole.Flat.KeyBySumBase
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
variable {G : Setup} (O : (z : Ora) → z.Ans)

theorem pure_le {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) : fixed O (pure (decide p) : X Bool) true ≤ fixed O (pure (decide q) : X Bool) true := by
  by_cases e : p
  · simp [e, h e]
  · simp [e, Hop.fixed_pure, show ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b from fun _ => rfl]
theorem ends_key {p : Prop} {q : (Bool → State G) → List ℕ → Prop} {_ : Decidable p} {_ : ∀ t L, Decidable (q t L)} {z : State G}
    {A B : Gates G → List ℕ → ℕ → Prop} (h : p → ∃ of, ∀ gs x t L, Seven gs x z t → (∃ g ∈ gs, g.key = of) ∧ (A gs L of → B gs L of → q t L)) :
    ∃ of, ∀ gs x t L, Seven gs x z t → (fixed O (pure (decide p) : X Bool) true = 0 ∨ ∃ g ∈ gs, g.key = of) ∧
      (A gs L of → B gs L of → fixed O (pure (decide p) : X Bool) true ≤ fixed O (pure (decide (q t L)) : X Bool) true) := by
  by_cases e : p
  · obtain ⟨of, k⟩ := h e
    exact ⟨of, fun gs x t L s => ⟨.inr (k gs x t L s).1, fun c c' => pure_le O fun _ => (k gs x t L s).2 c c'⟩⟩
  · exact ⟨0, fun _ _ _ _ _ => ⟨.inl (by simp [e, show ∀ b : Bool, (pure b : PMF Bool) = PMF.pure b from fun _ => rfl]), fun _ _ => pure_le O fun c => absurd c e⟩⟩
theorem ends_broken : Ends (brokenAt (G := G)) := fun O z => by
  simp only [brokenAt, fixed_list]
  refine ends_key O ?_
  rintro (⟨_, n, -, c⟩ | ⟨_, n, _, n', o, -, -, a, a', c⟩)
  · obtain ⟨y, m, rfl⟩ := List.mem_map.1 n
    refine ⟨y.2.of, fun gs x t L ⟨M, H⟩ => ⟨?_, fun e n => ?_⟩⟩
    · obtain ⟨g, a, b⟩ := M.reports y m
      exact ⟨g, List.mem_of_getElem? a, b⟩
    have w := M.on (M.reports y m) e
    exact .inl ⟨_, List.mem_map_of_mem ((H true).mem_reports w m), w.but rfl n (.inr ((H true).mem_reports w m)),
      c.imp (fun ⟨j, hj, n⟩ => ⟨j, hj, fun e => n (((H true).recs_on w).1 e)⟩)
        fun c => ⟨c.1, fun e => c.2 (((H true).whole w).1 ((H true).keyAt w ▸ e))⟩⟩
  · obtain ⟨y, m, rfl⟩ := List.mem_map.1 n
    obtain ⟨y', m', rfl⟩ := List.mem_map.1 n'
    refine ⟨y.2.of, fun gs x t L ⟨M, H⟩ => ⟨?_, fun e n => ?_⟩⟩
    · obtain ⟨g, a, b⟩ := M.reports y m
      exact ⟨g, List.mem_of_getElem? a, b⟩
    have w := M.on (M.reports y m) e
    have w' := M.on (M.reports y' m') ((show y.2.of = y'.2.of from o) ▸ e)
    exact .inr ⟨_, List.mem_map_of_mem ((H true).mem_reports w m), _, List.mem_map_of_mem ((H true).mem_reports w' m'),
      M.of w.1 w'.1 o, w.but rfl n (.inr ((H true).mem_reports w m)), w'.but o.symm n (.inr ((H true).mem_reports w' m')), a, a', fun q => c (((H true).keyAt w).symm.trans (q.trans ((H true).keyAt w')))⟩
theorem ends_unfit : Ends (unfitAt (G := G)) := fun O z => by
  simp only [unfitAt, fixed_list]
  refine ends_key O ?_
  rintro (⟨_, n, _, n', o, c⟩ | ⟨_, n, -, a, c⟩ | ⟨_, n, _, n', o, -, -, a, a', c⟩)
  · obtain ⟨y, m, rfl⟩ := List.mem_map.1 n
    obtain ⟨y', m', rfl⟩ := List.mem_map.1 n'
    refine ⟨y.2.of, fun gs x t L ⟨M, H⟩ => ⟨?_, fun e n => ?_⟩⟩
    · obtain ⟨g, a, b⟩ := M.recs y m
      exact ⟨g, List.mem_of_getElem? a, b⟩
    have w := M.on (M.recs y m) e
    have w' := M.on (M.recs y' m') ((show y.2.of = y'.2.of from o) ▸ e)
    exact .inl ⟨_, List.mem_map_of_mem (((H true).recs_on w).2 m), _, List.mem_map_of_mem (((H true).recs_on w').2 m'),
      M.of w.1 w'.1 o, c⟩
  · obtain ⟨y, m, rfl⟩ := List.mem_map.1 n
    refine ⟨y.2.of, fun gs x t L ⟨M, H⟩ => ⟨?_, fun e n => ?_⟩⟩
    · obtain ⟨g, a, b⟩ := M.recs y m
      exact ⟨g, List.mem_of_getElem? a, b⟩
    have w := M.on (M.recs y m) e
    exact .inr (.inl ⟨_, List.mem_map_of_mem (((H true).recs_on w).2 m), w.but rfl n (.inl (((H true).recs_on w).2 m)), a,
      fun e => c (((H true).fit w).1 ((H true).keyAt w ▸ e))⟩)
  · obtain ⟨y, m, rfl⟩ := List.mem_map.1 n
    obtain ⟨y', m', rfl⟩ := List.mem_map.1 n'
    refine ⟨y.2.of, fun gs x t L ⟨M, H⟩ => ⟨?_, fun e n => ?_⟩⟩
    · obtain ⟨g, a, b⟩ := M.recs y m
      exact ⟨g, List.mem_of_getElem? a, b⟩
    have w := M.on (M.recs y m) e
    have w' := M.on (M.recs y' m') ((show y.2.of = y'.2.of from o) ▸ e)
    exact .inr (.inr ⟨_, List.mem_map_of_mem (((H true).recs_on w).2 m), _, List.mem_map_of_mem (((H true).recs_on w').2 m'),
      M.of w.1 w'.1 o, w.but rfl n (.inl (((H true).recs_on w).2 m)), w'.but o.symm n (.inl (((H true).recs_on w').2 m')), a, a', fun q => c (((H true).keyAt w).symm.trans (q.trans ((H true).keyAt w')))⟩)
theorem sum : Sum := fun _ => ⟨ends_broken, ends_unfit⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
