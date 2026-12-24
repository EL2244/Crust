import MoulinMajority.Sealed.Adaptive.OnBytes.Witness.Base
/-! # What a fall shows -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Witness
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {N : Setting G V} {o : Tables G}

theorem pair_swap (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem owners (l : Shares G) (i) : (mine l i).map (·.1) = l.map (·.1) := by
  rw [mine, List.map_map]; exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
theorem noDraw_rerun (i s l) : NoDraw (rerun N i s l) := by
  unfold rerun; generalize (s, ({} : Desk G V)) = d
  induction l generalizing d with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact noDraw_bind (noDraw_map _ (noDraw_machine ..)) ih
theorem stepped_store (g : Config (onBytes N)) (i run x j) : ((stepped o g i run x).state j).1 = (g.state j).1 := by
  by_cases u : j = i
  · subst u; exact (congrArg Prod.fst (update_self (β := fun _ => Store G × Desk G V) ..)).trans (stepOf_store ..)
  · exact congrArg Prod.fst (update_of_ne u ..)
theorem inputs_stepped (g : Config (onBytes N)) (i run x j) : inputs (stepped o g i run x) j = inputs g j ++ if i = j then [x] else [] := by
  by_cases u : i = j <;> simp [inputs, stepped, Log.add, u]
theorem inputs_fell (g : Config (onBytes N)) (i j) : inputs { g with log := g.log.add (.corrupt i) } j = inputs g j := by simp [inputs, Log.add]
/-- On each path the pair keys agree, all machines list the same holders, and the inputs give the state again. -/
theorem on_path {A : Threshold.Adversary (onBytes N) α} {y} (m : y ∈ (fixed o (play N A)).support) : (∀ i j, (y.2.state i).1.2.1 j = (y.2.state j).1.2.1 i) ∧
    (∀ i j, (y.2.state i).1.1.map (·.1) = (y.2.state j).1.1.map (·.1)) ∧ ∀ i, eval o (rerun N i (y.2.state i).1 (inputs y.2 i)) = y.2.state i := by
  obtain ⟨r, -, K, h, m⟩ := mem_play.1 m
  refine kept_path (o := o) (N := N) (I := fun g => (∀ i j, (g.state i).1.2.1 j = (g.state j).1.2.1 i) ∧
      (∀ i j, (g.state i).1.1.map (·.1) = (g.state j).1.1.map (·.1)) ∧ ∀ i, eval o (rerun N i (g.state i).1 (inputs g i)) = g.state i)
    (fun g i h => ⟨h.1, h.2.1, fun j => by rw [inputs_fell]; exact h.2.2 j⟩) (fun g i run x h _ => ?_) _ _ ?_ y m
  · refine ⟨fun a b => by simp only [stepped_store]; exact h.1 a b, fun a b => by simp only [stepped_store]; exact h.2.1 a b, fun j => ?_⟩
    rw [stepped_store, inputs_stepped]
    by_cases u : i = j
    · subst u
      rw [if_pos rfl, rerun, List.foldlM_append, eval_bind, ← rerun, h.2.2]
      simp only [List.foldlM_cons, List.foldlM_nil, eval_bind, eval_map, eval_pure]
      exact (update_self (β := fun _ => Store G × Desk G V) ..).symm
    · rw [if_neg u, List.append_nil, h.2.2]; exact (update_of_ne (Ne.symm u) ..).symm
  · generalize r.2.s.stored.filter _ = l
    have own (i) : (if i ∈ r.2.falls then l.map fun y => (y.1, y.2.1, (0 : Vals)) else mine l i).map (·.1) = l.map (·.1) := by
      split_ifs
      exacts [by rw [List.map_map]; rfl, owners ..]
    refine ⟨fun i j => congrArg K (pair_swap i j), fun i j => (own i).trans (own j).symm, fun i => ?_⟩
    have : inputs (begun N r.1.1 r.2 l K h) i = [] := by simp [inputs, begun, List.filterMap_map]
    exact (congrArg (fun l => eval o (rerun N i _ l)) this).trans rfl
theorem fallShows : FallShows := by
  refine fun G V N => ⟨fun g i => answer_fall, fun g i run x h => by rw [Model.answer, if_neg fun u => u.1 h], fun α o A y m i => ?_⟩
  obtain ⟨keys, names, again⟩ := on_path m
  refine ⟨fun j => ⟨keys i j, fun rid => ?_⟩, by rw [fixed_eval o (noDraw_rerun ..), again], ?_⟩
  · exact congrArg₂ (fun k p => (at' (.keyed k (.run rid p))).via N.oracle) (keys i j) (pair_swap i j)
  rintro c no P ⟨z, mz, ez⟩ ⟨j, hj, z', mz', ez', -⟩
  have e := congrArg (·[no]?) (names i j)
  have mz' : (y.2.state j).1.1[no]? = some z' := mz'
  simp only [List.getElem?_map, Option.mem_def.1 mz, mz', Option.map_some, Option.some.injEq] at e
  exact hj ((asRead_bad ..).2 ((ez.symm.trans (e.trans ez')) ▸ c))
end MoulinMajority.Adaptive.Sealed.OnBytes.Witness
