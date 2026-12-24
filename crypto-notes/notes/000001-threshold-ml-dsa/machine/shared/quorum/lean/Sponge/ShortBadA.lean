import Sponge.ShortDef
import Sponge.Count
/-! Parts of uniform states. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)

/-- Bytes 136 to 167. -/
def mid (s : St) : List (Fin 256) := (wide s).take 32
/-- The chances to hit 32 and 168 bytes. -/
def e32 : Rat := ((256 : Rat) ^ 32)⁻¹
def e168 : Rat := ((256 : Rat) ^ 168)⁻¹
theorem e32_nonneg : 0 ≤ e32 := by unfold e32; decide +kernel
theorem e168_nonneg : 0 ≤ e168 := by unfold e168; decide +kernel

theorem part_one (l : List (Fin 200)) (h : l.Nodup) (x : List (Fin 256)) :
    (unifT St).E (fun u => if l.map u = x then 1 else 0) ≤ ((256 : Rat) ^ l.length)⁻¹ := by
  have p : (0 : Rat) < 256 ^ l.length := Rat.pow_pos (by decide)
  by_cases c : ∃ y : St, l.map y = x
  · obtain ⟨y, rfl⟩ := c
    have a := Rat.mul_le_mul_of_nonneg_right (agree_on l h y) (inv_nonneg' (Rat.le_of_lt p))
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt p), Rat.mul_one, Rat.one_mul] at a
    refine Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_)) a
    dsimp only
    by_cases z : l.map u = l.map y
    · rw [if_pos z, @decide_eq_true _ (_) (List.map_inj_left.1 z)]; rfl
    · rw [if_neg z, @decide_eq_false _ (_) fun k => z (List.map_inj_left.2 k)]; rfl
  · exact Rat.le_trans (le_of_eq' ((E_congr _ fun u => if_neg fun e => c ⟨u, e⟩).trans (E_zero _))) (inv_nonneg' (Rat.le_of_lt p))
theorem drop_nodup (k : Nat) : ((List.finRange 200).drop k).Nodup := (List.nodup_finRange 200).sublist (List.drop_sublist ..)
theorem inner_e (x : List (Fin 256)) : (unifT St).E (fun u => if inner u = x then 1 else 0) ≤ e32 := by
  have := part_one _ (drop_nodup 168) x
  rwa [show ((List.finRange 200).drop 168).length = 32 by simp] at this
theorem wide_e (x : List (Fin 256)) : (unifT St).E (fun u => if wide u = x then 1 else 0) ≤ e32 * e32 := by
  have := part_one _ (drop_nodup 136) x
  rwa [show ((List.finRange 200).drop 136).length = 64 by simp, show ((256 : Rat) ^ 64)⁻¹ = e32 * e32 by unfold e32; decide +kernel] at this
theorem mid_e (x : List (Fin 256)) : (unifT St).E (fun u => if mid u = x then 1 else 0) ≤ e32 := by
  have := part_one _ ((drop_nodup 136).sublist (List.take_sublist 32 _)) x
  rw [show (((List.finRange 200).drop 136).take 32).length = 32 by simp] at this
  exact Rat.le_trans (le_of_eq' (E_congr _ fun u => by rw [mid, wide, ← List.map_take])) this
theorem front_e (y : St) : (unifT St).E (fun u => if front 168 u = front 168 y then 1 else 0) ≤ e168 := by
  have := part_one _ ((List.nodup_finRange 200).sublist (List.take_sublist 168 _)) (((List.finRange 200).take 168).map y)
  rw [show ((List.finRange 200).take 168).length = 168 by simp] at this
  refine Rat.le_trans (le_of_eq' (E_congr _ fun u => ?_)) this
  have : front 168 u = front 168 y ↔ ((List.finRange 200).take 168).map u = ((List.finRange 200).take 168).map y := by
    unfold front
    rw [List.map_inj_left, List.map_inj_left]
    exact forall_congr' fun _ => forall_congr' fun _ => Fin.val_inj
  simp only [this]

theorem inner_wide (s : St) : inner s = (wide s).drop 32 := by rw [inner, wide, ← List.map_drop, List.drop_drop]
theorem over_out {b : Bytes} {u : St} {i : Fin 200} (h : b.length ≤ i.val) : over b u i = u i := by
  unfold over
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
theorem mem_drop {k : Nat} {i : Fin 200} (h : i ∈ (List.finRange 200).drop k) : k ≤ i.val := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  simp only [List.getElem_drop, List.getElem_finRange]
  exact Nat.le_add_right ..
theorem mem_take {k : Nat} {i : Fin 200} (h : i ∈ (List.finRange 200).take k) : i.val < k := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  simp only [List.getElem_take, List.getElem_finRange]
  rw [List.length_take] at hj
  exact Nat.lt_of_lt_of_le hj (Nat.min_le_left ..)
theorem wide_over {b : Bytes} (h : b.length ≤ 136) (u : St) : wide (over b u) = wide u :=
  List.map_congr_left fun _ hi => over_out (Nat.le_trans h (mem_drop hi))
theorem length_front {r : Nat} (h : r ≤ 200) (v : St) : (front r v).length = r := by
  rw [front, List.length_map, List.length_take, List.length_finRange]; omega
theorem over_front {r : Nat} (v u : St) {i : Fin 200} (h : i.val < r) : over (front r v) u i = v i := by
  have l : i.val < ((List.finRange 200).take r).length := by rw [List.length_take, List.length_finRange]; have := i.isLt; omega
  unfold over front
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem l, List.getElem_take, List.getElem_finRange]
  exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
theorem front_over (v u : St) : front 168 (over (front 168 v) u) = front 168 v :=
  List.map_congr_left fun _ hi => congrArg Fin.val (over_front v u (mem_take hi))
theorem mid_over (v u : St) : mid (over (front 168 v) u) = mid v := by
  rw [mid, mid, wide, wide, ← List.map_take, ← List.map_take]
  refine List.map_congr_left fun i hi => over_front v u ?_
  rw [List.take_drop] at hi
  exact mem_take (List.mem_of_mem_drop hi)

/-- The chance that one of the events of a list takes place. -/
theorem union_le {α ι : Type} (d : Dist α) (l : List ι) (P : α → Prop) (Q : ι → α → Prop) {_ : ∀ u, Decidable (P u)}
    {_ : ∀ x u, Decidable (Q x u)} (c : ι → Rat) (h : ∀ u, P u → ∃ x ∈ l, Q x u) (hc : ∀ x ∈ l, d.E (fun u => if Q x u then 1 else 0) ≤ c x) : d.E (fun u => if P u then 1 else 0) ≤ lsum l c := by
  have z : ∀ x u, (0 : Rat) ≤ if Q x u then 1 else 0 := fun x u => by split <;> decide
  refine Rat.le_trans (E_mono _ fun u => ?_) (Rat.le_trans (le_of_eq' (E_lsum d l fun x u => if Q x u then 1 else 0)) (lsum_le hc))
  split
  · obtain ⟨x, hx, q⟩ := h u ‹_›
    have := le_lsum_of_mem (f := fun x => if Q x u then (1 : Rat) else 0) (fun x _ => z x u) hx
    rwa [if_pos q] at this
  · exact lsum_nonneg fun x _ => z x u
theorem lsum_drop {ι : Type} {l : List ι} {f g : ι → Rat} {e : ι} (he : e ∈ l) (h : ∀ x ∈ l, g x ≤ f x) {c : Rat} (hc : g e + c ≤ f e) :
    lsum l g + c ≤ lsum l f := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    rw [lsum_cons, lsum_cons]
    rcases List.mem_cons.1 he with rfl | he
    · have := lsum_le (fun y hy => h y (List.mem_cons_of_mem _ hy))
      grind
    · have := ih he fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      grind
theorem lsum_le_length {ι : Type} (l : List ι) {f : ι → Rat} {c : Rat} (h : ∀ x ∈ l, f x ≤ c) : lsum l f ≤ l.length * c :=
  Rat.le_trans (lsum_le h) (le_of_eq' (lsum_const l c))
end Threshold.Sponge
