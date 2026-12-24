import Refine.MoulinMajorityFull.Proof.PackedDealRunMath
import Refine.MoulinMajorityFull.Proof.PackedSumsNat2
open Common Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

def othersS (t : MoulinMajority.Task G) (b : Bool) (i : Party G) : List (Party G) := (holders t b).filter (· ≠ i)
def fixingS (t : MoulinMajority.Task G) (b : Bool) (i : Party G) (g : ℕ) : List (Party G) := (othersS t b i).filter (· ∉ toldParties t b i g)

theorem othersN_point (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) :
    othersN ((holders t b).map G.point) (G.point i) = (othersS t b i).map G.point := by
  unfold othersN othersS
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro j hj
  simp only [Function.comp, decide_eq_decide, ne_eq]
  constructor
  · intro h e; exact h (e ▸ rfl)
  · intro h e; exact h (point_injOn_old ht (seats_sub b (List.mem_toFinset.2 hj)) hi e)

theorem fixingN_point (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (g : ℕ) :
    fixingN ((holders t b).map G.point) (degree t b) (G.point i) g = (fixingS t b i g).map G.point := by
  unfold fixingN fixingS
  rw [othersN_point ht b hi, toldN_point ht b hi g, List.filter_map]
  congr 1
  apply List.filter_congr
  intro j hj
  have hjo : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 (List.mem_of_mem_filter hj))
  simp only [Function.comp, decide_eq_decide]
  constructor
  · intro h e; exact h (List.mem_map.2 ⟨j, e, rfl⟩)
  · intro h e
    obtain ⟨j', hj', e'⟩ := List.mem_map.1 e
    have : j' ∈ t.parties := seats_sub b (List.mem_toFinset.2 (List.mem_rotate.1 (List.mem_of_mem_take (told_sub b i g hj'))))
    exact h (point_injOn_old ht this hjo e' ▸ hj')

theorem othersS_nodup (b : Bool) (i : Party G) : (othersS t b i).Nodup := (Packed.seats_nodup b).filter _
theorem fixingS_nodup (b : Bool) (i : Party G) (g : ℕ) : (fixingS t b i g).Nodup := (othersS_nodup b i).filter _

theorem fixingS_toFinset (b : Bool) (i : Party G) (g : ℕ) :
    (fixingS t b i g).toFinset = (holders t b).toFinset.erase i \ (toldParties t b i g).toFinset := by
  ext j; simp [fixingS, othersS]; tauto

theorem lagZ_congr {m : ℕ} (pts : List ℕ) {v v' : ℕ → ZMod m} (h : ∀ k < pts.length, v k = v' k) (x : ZMod m) :
    lagZ pts v x = lagZ pts v' x := by
  unfold lagZ
  exact Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem runIdxOf_map_point (ht : Ok t) {l : List (Party G)} (hl : ∀ j ∈ l, j ∈ t.parties) {a : Party G} (ha : a ∈ t.parties) :
    (l.map G.point).idxOf (G.point a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (List.mem_cons_self ..)
    have ih' := ih fun j hj => hl j (List.mem_cons_of_mem _ hj)
    by_cases e : c = a
    · subst e; simp
    · have e' : G.point c ≠ G.point a := fun h => e (point_injOn_old ht hc ha h)
      rw [List.map_cons, List.idxOf_cons_ne _ e', List.idxOf_cons_ne _ e, ih']

theorem polyZ_parties {m : ℕ} (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (V : Party G → ℕ → ZMod m)
    (z : ℕ → ℕ → ZMod m) (g : ℕ) (hz : ∀ o < (othersS t b i).length, z o g = V ((othersS t b i).getD o i) g) (x : ZMod m) :
    polyZ ((holders t b).map G.point) (degree t b) (G.point i) z g x =
      lagZ ((fixingS t b i g).map G.point) (fun k => V ((fixingS t b i g).getD k i) g) x := by
  unfold polyZ
  rw [fixingN_point ht b hi g]
  refine lagZ_congr _ (fun k hk => ?_) x
  rw [List.length_map] at hk
  · have hmem : (fixingS t b i g).getD k i ∈ othersS t b i := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.mem_of_mem_filter (List.getElem_mem _)
    set j := (fixingS t b i g).getD k i
    have hpj : ((fixingS t b i g).map G.point).getD k 0 = G.point j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk]; simp [j, List.getElem?_eq_getElem hk]
    rw [hpj, othersN_point ht b hi]
    have hjo : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 (List.mem_of_mem_filter hmem))
    have hidx : ((othersS t b i).map G.point).idxOf (G.point j) = (othersS t b i).idxOf j :=
      runIdxOf_map_point ht (fun j' hj' => seats_sub b (List.mem_toFinset.2 (List.mem_of_mem_filter hj'))) hjo
    rw [hidx, hz _ (List.idxOf_lt_length_of_mem hmem), List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hmem),
      List.getElem_idxOf]

open Moulin.Engine (nth) in
theorem poly_lagZ (b : Bool) (i : Party G) (o : PartyState G) (x g : ℕ) :
    (Packed.poly t i o b x g).1 = lagZ (m := Moulin.P) ((fixingS t b i g).map G.point)
      (fun k => (nth ((o.streams ((fixingS t b i g).getD k i)).1 (.point b)) g).1) (x : ZMod Moulin.P) ∧
    (Packed.poly t i o b x g).2 = lagZ (m := q) ((fixingS t b i g).map G.point)
      (fun k => (nth ((o.streams ((fixingS t b i g).getD k i)).1 (.point b)) g).2) (x : ZMod q) := by
  rw [show Packed.poly t i o b x g = through G.point ((holders t b).toFinset.erase i \ (toldParties t b i g).toFinset)
    (fun j => nth ((o.streams j).1 (.point b)) g) x from rfl, ← fixingS_toFinset]
  exact ⟨by convert through_fst G.point (fixingS t b i g) (fixingS_nodup b i g) (fun j => nth ((o.streams j).1 (.point b)) g) i x,
    by convert through_snd G.point (fixingS t b i g) (fixingS_nodup b i g) (fun j => nth ((o.streams j).1 (.point b)) g) i x⟩
end Refine.MoulinMajorityFull.Packed
