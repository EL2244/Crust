import Refine.MoulinMajorityFull.Proof.PackedDealRunPts
open Common Moulin MoulinMajority.Check MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem div_lt_per {w c n : ℕ} (hw : 0 < w) (hn : n < c) : n / w < ceilDiv c w := by
  rw [per_def]; exact (Nat.div_lt_iff_lt_mul hw).2 (by have := Nat.lt_div_mul_add (a := c + w - 1) hw; omega)

theorem words_points_fst (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (y : Bool → Vals)
    (v : List field.Fp) (own strm sums : ℕ → ZMod Moulin.P)
    (hl : v.length = (count t b).1)
    (hv : ∀ n < (count t b).1, (v.map fpLaws.val).getD n 0 = if G.point i ∈ (holders t b).map G.point then
        (∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod Moulin.P) ^ (n % Packed.width t)) *
          (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
            strm (ceilDiv (count t b).1 (Packed.width t) * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t))) +
        (if n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).1 (Packed.width t)) (G.point i) then
          sums ((((openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).1 (Packed.width t)) (G.point i)).filter
            (· < n / Packed.width t)).map (servedN (Packed.width t) (count t b).1)).sum + n % Packed.width t) else 0)
      else 0)
    (hh : ∀ n < (count t b).1, (o.received b i n).1 = if n ∈ gotAt t i 2 (b, false, (count t b).1) then (y b n).1 else 0)
    (hsums : i ∈ holders t b → ∀ k < (gotAt t i 2 (b, false, (count t b).1)).length,
      sums k = (y b ((gotAt t i 2 (b, false, (count t b).1)).getD k 0)).1)
    (hown : i ∈ holders t b → ∀ g < ceilDiv (count t b).1 (Packed.width t), own g = (Packed.poly t i o b (G.point i) g).1)
    (hstrm : i ∈ holders t b → ∀ k' (hk' : k' < (othersS t false i).length), ∀ g < ceilDiv (count t b).1 (Packed.width t),
      strm (ceilDiv (count t b).1 (Packed.width t) * k' + g) = (nth ((o.streams ((othersS t false i)[k'])).2 (.point b)) g).1) :
    v.map fpOf = (List.range (count t b).1).map fun n => (Packed.points t i o b n).1 := by
  have hw := width_pos ht
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h2
  have e := hv n h2
  rw [List.getD_eq_getElem _ _ (by simp; omega)] at e
  simp only [List.getElem_map, List.getElem_range]
  have e2 : fpLaws.val v[n] = (v.map fpLaws.val)[n]'(by simp; omega) := by simp
  rw [show fpOf v[n] = fpLaws.val v[n] from rfl, e2, e]
  have hg : n / Packed.width t < ceilDiv (count t b).1 (Packed.width t) := by
    rw [per_def]; exact (Nat.div_lt_iff_lt_mul hw).2 (by have := Nat.lt_div_mul_add (a := (count t b).1 + Packed.width t - 1) hw; omega)
  by_cases hib : i ∈ holders t b
  · rw [if_pos (List.mem_map_of_mem hib)]
    exact points_fst ht b hib o y own strm sums h2 (hh n h2) (hsums hib) (hown hib _ hg) (fun k' hk' => hstrm hib k' hk' _ hg)
  · rw [if_neg (fun h => hib ((point_mem_iff ht b hi).1 h))]
    unfold Packed.points; rw [if_neg hib]; rfl
theorem words_points_snd (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (y : Bool → Vals)
    (v : List field.Fq) (own strm sums : ℕ → ZMod q)
    (hl : v.length = (count t b).2)
    (hv : ∀ n < (count t b).2, (v.map fqLaws.val).getD n 0 = if G.point i ∈ (holders t b).map G.point then
        (∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod q) ^ (n % Packed.width t)) *
          (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
            strm (ceilDiv (count t b).2 (Packed.width t) * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t))) +
        (if n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).2 (Packed.width t)) (G.point i) then
          sums ((((openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).2 (Packed.width t)) (G.point i)).filter
            (· < n / Packed.width t)).map (servedN (Packed.width t) (count t b).2)).sum + n % Packed.width t) else 0)
      else 0)
    (hh : ∀ n < (count t b).2, (o.received b i n).2 = if n ∈ gotAt t i 2 (b, true, (count t b).2) then (y b n).2 else 0)
    (hsums : i ∈ holders t b → ∀ k < (gotAt t i 2 (b, true, (count t b).2)).length,
      sums k = (y b ((gotAt t i 2 (b, true, (count t b).2)).getD k 0)).2)
    (hown : i ∈ holders t b → ∀ g < ceilDiv (count t b).2 (Packed.width t), own g = (Packed.poly t i o b (G.point i) g).2)
    (hstrm : i ∈ holders t b → ∀ k' (hk' : k' < (othersS t false i).length), ∀ g < ceilDiv (count t b).2 (Packed.width t),
      strm (ceilDiv (count t b).2 (Packed.width t) * k' + g) = (nth ((o.streams ((othersS t false i)[k'])).2 (.point b)) g).2) :
    v.map fqOf = (List.range (count t b).2).map fun n => (Packed.points t i o b n).2 := by
  have hw := width_pos ht
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  simp only [List.length_map, List.length_range] at h2
  have e := hv n h2
  rw [List.getD_eq_getElem _ _ (by simp; omega)] at e
  simp only [List.getElem_map, List.getElem_range]
  have e2 : fqLaws.val v[n] = (v.map fqLaws.val)[n]'(by simp; omega) := by simp
  rw [show fqOf v[n] = fqLaws.val v[n] from rfl, e2, e]
  have hg : n / Packed.width t < ceilDiv (count t b).2 (Packed.width t) := by
    rw [per_def]; exact (Nat.div_lt_iff_lt_mul hw).2 (by have := Nat.lt_div_mul_add (a := (count t b).2 + Packed.width t - 1) hw; omega)
  by_cases hib : i ∈ holders t b
  · rw [if_pos (List.mem_map_of_mem hib)]
    exact points_snd ht b hib o y own strm sums h2 (hh n h2) (hsums hib) (hown hib _ hg) (fun k' hk' => hstrm hib k' hk' _ hg)
  · rw [if_neg (fun h => hib ((point_mem_iff ht b hi).1 h))]
    unfold Packed.points; rw [if_neg hib]; rfl

theorem words_covers (ht : Ok t) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (v : List field.Fp)
    (own strm : ℕ → ZMod Moulin.P) (hl : v.length = coverCount t)
    (hv : ∀ n < coverCount t, (v.map fpLaws.val).getD n 0 =
        ∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod Moulin.P) ^ (n % Packed.width t)) *
          (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
            strm (coverDealings t * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t)))
    (hown : ∀ g < coverDealings t, own g = (Packed.cover t i o i g).1)
    (hstrm : ∀ k' (hk' : k' < (othersS t false i).length), ∀ g < coverDealings t,
      strm (coverDealings t * k' + g) = (nth ((o.streams ((othersS t false i)[k'])).2 (.deal false)) g).1) :
    v.map fpOf = (List.range (coverCount t)).map (covers t i o) := by
  have hw := width_pos ht
  apply List.ext_getElem (by simp [hl])
  intro n h1 h2
  have hn : n < coverCount t := by simp only [List.length_map, List.length_range] at h2; exact h2
  have hg : n / Packed.width t < coverDealings t := by rw [coverings_eq t hw]; exact div_lt_per hw hn
  have hne : ∀ k' (hk' : k' < (othersS t false i).length), (othersS t false i)[k'] ≠ i := fun k' hk' =>
    by simpa using (List.mem_filter.1 (List.getElem_mem hk')).2
  have e := hv n hn
  rw [List.getD_eq_getElem _ _ (by simp; omega),
    held_sum_fst ht hi (fun j => if j = i then Packed.cover t i o i else nth ((o.streams j).2 (.deal false))) own strm _ n
      (by rw [if_pos rfl]; exact hown _ hg) (fun k' hk' => by rw [if_neg (hne k' hk')]; exact hstrm k' hk' _ hg)] at e
  rw [List.getElem_map] at e
  simp only [List.getElem_map, List.getElem_range]
  exact e
end Refine.MoulinMajorityFull.Packed
