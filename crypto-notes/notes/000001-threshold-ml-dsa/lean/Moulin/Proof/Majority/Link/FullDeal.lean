import Moulin.Proof.Majority.End.Stay
import Moulin.Proof.Majority.Link.FullHost
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Maj.Full
open Classical Finset Function
variable {G : Setup} {ρ : Rules G}

theorem flat_refit {β : Type} (j : Party G) (P : Party G → Prop) (hP : ∀ i, P i → i ≠ j) (g : Table G → β) :
    ((unif (Table G)).bind fun T => (unif (Party G → Arc × Arc)).map fun π =>
      g (T.refit j fun i => if P i then some (π i) else none)) = (unif (Table G)).map g := by
  have i : Involutive fun p : Table G × (Party G → Arc × Arc) => (p.1.refit j fun i => if P i then some (p.2 i) else none,
      fun i => if P i then (p.1 j i, p.1 i j) else p.2 i) := fun p => by
    refine Prod.ext (funext₂ fun a b => ?_) (funext fun i => ?_)
    · by_cases ha : a = j
      · by_cases hb : P b <;> simp [Table.refit, ha, hb]
      · by_cases hb : b = j <;> by_cases h : P a <;> simp [Table.refit, ha, hb, h]
    · by_cases h : P i
      · simp [Table.refit, h, hP i h]
      · simp [h]
  have e := congrArg (PMF.map (g ∘ Prod.fst)) (flat_map_equiv i.toPerm)
  rw [PMF.map_comp, flat_prod, PMF.map_bind, PMF.map_bind] at e
  simp only [PMF.map_comp] at e
  exact e.trans (congrArg _ (funext fun a => PMF.map_const _ (g a)))
theorem refit_refit (T : Table G) (j : Party G) (π π' : Keys.Arcs G) :
    (T.refit j π).refit j π' = T.refit j fun i => (π' i).or (π i) := funext₂ fun a b => by
  simp only [Table.refit]
  split_ifs
  · cases π' b <;> rfl
  · cases π' a <;> rfl
  · rfl
theorem redeal_redeal (w : World G) (c a) (ha : w.runs[c]? = some a) (h1 : a.dg.past.length = 1) (hl : a.log ≠ [])
    (π π' : Keys.Arcs G) : (w.redeal ρ c π).2.redeal ρ c π' = w.redeal ρ c fun i => (π' i).or (π i) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.isSome_head?.2 hl)
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.1 (End.rid_isSome (List.ne_nil_of_length_pos (h1 ▸ Nat.one_pos) : a.dg.past ≠ []))
  have hc := (List.getElem?_eq_some_iff.1 ha).1
  have hT : (w.tables.map fun e => if e.1 = R then (R, e.2.refit a.seat π) else e).map
      (fun e => if e.1 = R then (R, e.2.refit a.seat π') else e) =
      w.tables.map fun e => if e.1 = R then (R, e.2.refit a.seat fun i => (π' i).or (π i)) else e := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    by_cases h : e.1 = R <;> simp only [comp_apply, h, if_true, if_false, refit_refit]
  simp only [World.redeal, ha, hR, hy, Option.bind_some, Option.map_some, Option.getD_some, List.getElem?_set_self hc,
    List.head?_cons, List.tail_cons, List.set_set, hT, World.own, World.before, World.table, h1, Nat.reduceLeDiff, if_false]
theorem arcs_refit (w : World G) (a : Run G) (T : Table G) (P : Party G → Prop) (π : Party G → Arc × Arc) (hP : ∀ i, P i → w.Fresh a i) :
    arcs w a (T.refit a.seat fun i => if P i then some (π i) else none) =
      fun i => (if P i then some (π i) else none).or (arcs w a T i) := funext fun i => by
  by_cases h : P i
  · simp [arcs, Table.refit, h, hP i h, (mem_erase.1 (hP i h).2.1).1]
  · by_cases f : w.Fresh a i
    · simp [arcs, Table.refit, h, f, (mem_erase.1 f.2.1).1]
    · simp [arcs, h, f]
end Moulin.Engine.Maj.Full
