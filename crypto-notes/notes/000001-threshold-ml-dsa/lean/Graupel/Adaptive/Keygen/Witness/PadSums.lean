import Graupel.Adaptive.Keygen.Witness.PadSpec
import Graupel.Adaptive.Keygen.Proof.Back.Mirrors.Match
import Graupel.Adaptive.Keygen.Witness.SmallFalls
/-! # Sums of pads, and the offset that they carry -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control.Padding
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names View Padded honest lead pairOf)
open Graupel.Keygen.Whole.Relay (mem_honest)
variable {N : ℕ} {U : Pads.Edge → Padded} {k : Pads.Cover} {ι : ℕ} {v : View} {i j : Party} {C : Finset Party} {o : Padded}

/-- The signed sum of party i over a table on pairs. -/
def side (N : ℕ) (σ : ℤ) (W : Party × Party → Padded) (i : Party) : Padded :=
  ∑ j with j.val < N ∧ j ≠ i, (if i < j then 1 else σ) • W (min i j, max i j)
theorem side_add (σ W W') : side N σ (W + W') i = side N σ W i + side N σ W' i := by
  simp only [side, Pi.add_apply, smul_add, sum_add_distrib]
theorem value_eq (σ) : value N σ U k ι v i =
    side N σ (fun p => U (p, ι, v) + if ι = 23 then k.moved p else 0) i + if ι = 23 then k.adds k.fallen i else 0 := rfl
theorem side_cancel (W) : ∑ i : Party with i.val < N, side N (-1) W i = 0 := by
  simp only [side]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun p m => ?_) (fun p m _ e => ?_) (fun p m => ?_) fun _ _ => rfl
  · obtain ⟨i, j⟩ := p
    have n : j ≠ i := by simp only [mem_sigma, mem_filter] at m; exact m.2.2.2
    simp only [min_comm j i, max_comm j i]
    rcases n.lt_or_gt with h | h <;> simp [h, h.not_gt]
  · simp only [mem_sigma, mem_filter] at m
    exact m.2.2.2 (congrArg Sigma.fst e)
  · simp only [mem_sigma, mem_filter, mem_univ, true_and] at m ⊢
    exact ⟨m.2.1, m.1, m.2.2.symm⟩
/-- A table that holds y at one pair. -/
theorem side_single (σ y) {a b : Party} (ab : a < b) (hb : b.val < N) :
    side N σ (Pi.single (a, b) y) i = if i = a then y else if i = b then σ • y else 0 := by
  have ha : a.val < N := lt_trans ab hb
  unfold side
  split_ifs with e e'
  · subst e
    rw [sum_eq_single_of_mem b (by simp [hb, ab.ne']) fun j _ n => ?_]
    · simp [ab, ab.le]
    · rw [Pi.single_eq_of_ne, smul_zero]
      intro c
      rcases le_total i j with h | h <;> simp [h] at c
      exacts [n c, ab.ne c.2]
  · subst e'
    rw [sum_eq_single_of_mem a (by simp [ha, ab.ne]) fun j _ n => ?_]
    · simp [ab.le, ab.not_gt]
    · rw [Pi.single_eq_of_ne, smul_zero]
      intro c
      rcases le_total i j with h | h <;> simp [h] at c
      exacts [e c.1, n c]
  · refine sum_eq_zero fun j _ => ?_
    rw [Pi.single_eq_of_ne, smul_zero]
    intro c
    rcases le_total i j with h | h <;> simp [h] at c
    exacts [e c.1, e' c.2]

theorem total_via {T D E} {F : Primitives E} : (Pads.total T N D F k i ι v).via (table T N D F U) =
    pure (side N (-1) (fun p => U (p, ι, v) + if ι = 23 then k.moved p else 0) i) := by
  have one (j : Party) : ((if j.val < N ∧ j ≠ i then (fun u => if i < j then u else -u) <$> Pads.pad T N D F k ((min i j, max i j), ι, v)
      else pure 0 : Pads.Under T N D F Padded)).via (table T N D F U) = pure (if j.val < N ∧ j ≠ i then
        (if i < j then 1 else -1 : ℤ) • (U ((min i j, max i j), ι, v) + if ι = 23 then k.moved (min i j, max i j) else 0) else 0) := by
    split_ifs with h g <;> first | rfl | simp [Pads.pad, table, add_comm, *]
  simp only [Pads.total, via_map, via_each, one, each_pure, map_pure, side, sum_filter]
theorem reads : Reads := fun T N D E F U k i ι v m a b c => by
  rw [via_map, total_via, map_pure, value_eq, Pads.covered, if_neg (by omega), if_neg c]
theorem cancels : Cancels := fun N U ι v => by
  simp only [value_eq, Pads.Cover.start, Pi.zero_apply, ite_self, add_zero, side_cancel]
theorem unsigned : Unsigned := fun N U ι v y two => by
  have e : (fun p => update U ((0, 1), ι, v) (U ((0, 1), ι, v) + y) (p, ι, v)) = (fun p => U (p, ι, v)) + Pi.single (0, 1) y := by
    funext p
    by_cases h : p = (0, 1)
    · subst h; simp
    · simp [h]
  simp only [value_eq, Pads.Cover.start, Pi.zero_apply, ite_self, add_zero, e, side_add, sum_add_distrib,
    side_single 1 y (show (0 : Party) < 1 by decide) (show (1 : Party).val < N from two), one_smul]
  refine congrArg _ ?_
  rw [sum_eq_add_of_mem 0 1 (by simp; omega) (mem_filter.2 ⟨mem_univ _, two⟩) (by decide) fun c _ n => by rw [if_neg n.1, if_neg n.2], two_smul]
  rfl

/-! ## The carrier -/
theorem lead_le (h : j ∈ honest N C) : lead N C ≤ j := by rw [lead, dif_pos ⟨j, h⟩]; exact min'_le _ _ h
theorem honest_insert (h : j ∈ honest N (insert i C)) : j ∈ honest N C :=
  mem_honest.2 ⟨(mem_honest.1 h).1, fun m => (mem_honest.1 h).2 (mem_insert_of_mem m)⟩
theorem after_parts (L : List Party) (k : Pads.Cover) : (L.foldl (fun k i => Back.carry N o i k) k).adds = k.adds ∧
    (L.foldl (fun k i => Back.carry N o i k) k).fallen = L.toFinset ∪ k.fallen := by
  induction L generalizing k with
  | nil => simp
  | cons a L ih => exact ⟨(ih _).1, (ih _).2.trans (by ext; simp [Back.carry])⟩
theorem carries : Carries := fun N o U v L i _ lt new ⟨z, hz⟩ => by
  obtain ⟨adds, fell⟩ := after_parts (N := N) (o := o) L (.start (Back.carrier N o))
  rw [show (Pads.Cover.start (Back.carrier N o)).fallen = ∅ from rfl, union_empty] at fell
  intro k k'
  replace adds : k.adds = Back.carrier N o := adds
  replace fell : k.fallen = L.toFinset := fell
  rw [← fell] at hz
  have clean : i ∈ honest N k.fallen := mem_honest.2 ⟨lt, by rw [fell]; simpa using new⟩
  have next := Small.lead_mem hz
  have now := Small.lead_mem clean
  refine ⟨?_, fun j m => (congrFun₂ adds ..).trans (if_neg fun (e : j = lead N (insert i k.fallen)) => (mem_honest.1 next).2 (e ▸ m)), fun j _ => ?_⟩
  · simp only [value_eq, sum_add_distrib, side_cancel, zero_add, if_pos, adds, Back.carrier, sum_ite_eq']
    exact if_pos (by simpa using (mem_honest.1 now).1)
  simp only [value_eq, if_pos, k', Back.carry, adds, Back.carrier]
  by_cases e : i = lead N k.fallen
  · have up : i < lead N (insert i k.fallen) := (e.trans_le (lead_le (honest_insert next))).lt_of_ne fun c =>
      (mem_honest.1 next).2 (c ▸ mem_insert_self ..)
    have t : (fun p => U (p, 23, v) + update k.moved (i, lead N (insert i k.fallen)) (k.moved (i, lead N (insert i k.fallen)) + o) p) =
        (fun p => U (p, 23, v) + k.moved p) + Pi.single (i, lead N (insert i k.fallen)) o := by
      funext p
      by_cases h : p = (i, lead N (insert i k.fallen))
      · subst h; simp [add_assoc]
      · simp [h]
    rw [if_pos e, t, side_add, side_single _ _ up (mem_honest.1 next).1, ← e, add_assoc]
    refine congrArg _ ?_
    by_cases a : j = i
    · rw [if_pos a, if_neg (a ▸ up.ne), if_pos a, add_zero]
    · rw [if_neg a, if_neg a]; split_ifs <;> simp
  · have same : lead N (insert i k.fallen) = lead N k.fallen := le_antisymm
      (lead_le (mem_honest.2 ⟨(mem_honest.1 now).1, fun m => (mem_insert.1 m).elim (fun c => e c.symm) (mem_honest.1 now).2⟩))
      (lead_le (honest_insert next))
    rw [if_neg e, same]
theorem uncarried : Uncarried := fun N o U v two _ => by
  have first : lead N ∅ = 0 := le_antisymm (lead_le (mem_honest.2 ⟨show 0 < N by omega, notMem_empty _⟩)) (Fin.zero_le _)
  have next : (0 : Party) ≠ lead N {0} := fun e =>
    (mem_honest.1 (Small.lead_mem (C := {0}) (j := 1) (mem_honest.2 ⟨two, by decide⟩))).2 (mem_singleton.2 e.symm)
  simp [value_eq, Pads.Cover.start, Pads.Cover.fell, Back.carrier, first, next]

/-! ## The vector t -/
theorem image_sub (A : Mat) (x : Keygen.Whole.Place → ℤ) (S : Finset Party) (m : Party → Keygen.Whole.Place → ℤ) :
    image A (pairOf (x - ∑ j ∈ S, m j)) + ∑ j ∈ S, image A (pairOf (m j)) = image A (pairOf x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S n ih =>
    have e : pairOf (x - ∑ j ∈ S, m j) = pairOf (x - (m a + ∑ j ∈ S, m j)) + pairOf (m a) := by
      refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_) <;> simp [pairOf] <;> ring
    rw [sum_insert n, sum_insert n, ← add_assoc, ← Common.image_add, ← e, ih]
theorem targets : Targets := fun T P d f t v => ⟨fun p => by
    simp [Keygen.Whole.Drawn.whole, Keygen.Whole.Drawn.value, Back.offset, Keygen.Whole.Draw.own],
  fun a e _ _ => ⟨_, rfl, by
    simp only [Keygen.Whole.Draw.rows, a, e]
    rw [image_sub, Back.Mirror.image_target]⟩⟩
end Graupel.Adaptive.Keygen.Control.Padding
