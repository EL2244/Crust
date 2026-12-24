import Refine.MoulinMajorityFull.Proof.QuorumParties
import MoulinMajority.Proof.AlgSeats
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset
variable {G : Setup} {t : MoulinMajority.Task G}

theorem olds_length_ge (ok : G.Ok) (ht : t.Ok) : 2 * t.f + 1 ≤ t.partyList.length := by
  have ne : (G.members t.committee).Nonempty := ht.2.1.mono ht.1
  have := roster_bounds ok ne
  have e : t.partyList.length = #t.parties := Finset.length_sort _
  have := ht.2.2.1
  unfold Task.f; omega

theorem reshare_new (ht : t.Ok) (h : ∃ S k ρ, t = .reshare S k ρ) : t.receivers ≠ ∅ := by
  obtain ⟨S, k, ρ, rfl⟩ := h
  exact Finset.nonempty_iff_ne_empty.1 ht.2.2.2.2.2

theorem width_ge (ok : G.Ok) (ht : t.Ok) (b : Bool) :
    degreeOf t (dealSide t b) + 1 ≤ (placesOf t (circleSide (dealSide t b))).2 - (placesOf t (circleSide (dealSide t b))).1 := by
  have h1 := olds_length_ge ok ht
  cases t with
  | reshare S k ρ =>
    cases b
    · simp [dealSide, circleSide, placesOf, dealersEnd, degreeOf]; omega
    · have hn := reshare_new ht ⟨S, k, ρ, rfl⟩
      have := roster_bounds ok (ht.2.2.2.2.2)
      have e : (Task.reshare S k ρ).receiverList.length = #(G.members ρ) := Finset.length_sort _
      simp only [dealSide, if_true, if_neg hn, circleSide, placesOf, degreeOf, newF]
      omega
  | keygen ρ => cases b <;> simp [dealSide, circleSide, placesOf, dealersEnd, degreeOf, Task.receivers] <;> omega
  | batch S k K => cases b <;> simp [dealSide, circleSide, placesOf, dealersEnd, degreeOf, Task.receivers] <;> omega

theorem rotate_take_map {α} (L : List α) (i n : ℕ) (hn : n ≤ L.length) :
    ((L.rotate (i + 1)).take n).map some = (List.range' 1 n).map (fun k => L[(i + k) % L.length]?) := by
  apply List.ext_getElem (by simp; omega)
  intro m h1 h2
  simp only [List.length_map, List.length_take, List.length_rotate] at h1
  have hw : 0 < L.length := by omega
  simp only [List.getElem_map, List.getElem_take, List.getElem_rotate, List.getElem_range']
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hw), show i + (1 + 1 * m) = m + (i + 1) by omega]

theorem allParties_old {i : ℕ} (h : i < t.partyList.length) :
    (allParties t)[i]'(by simp [allParties]; omega) = t.partyList[i] := by
  simp [allParties, List.getElem_append_left h]

theorem degree_dealSide (ht : t.Ok) (b : Bool) : t.degree b = degreeOf t (dealSide t b) := by
  cases t with
  | reshare S k ρ =>
    cases b
    · rfl
    · simp [dealSide, reshare_new ht ⟨S, k, ρ, rfl⟩, degreeOf, newF, Task.degree]
  | keygen ρ => cases b <;> simp [dealSide, degreeOf, Task.degree, Task.receivers]
  | batch S k K => cases b <;> simp [dealSide, degreeOf, Task.degree, Task.receivers]

theorem seededOf_parties (ok : G.Ok) (ht : t.Ok) (b : Bool) {i : ℕ} (hi : i < dealersEnd t) (hi' : i < (allParties t).length) :
    (seededOf t (dealSide t b) i).map ((allParties t)[·]?) = (t.seeded b (allParties t)[i]).map some := by
  have hio : i < t.partyList.length := lt_of_lt_of_le hi (dealersEnd_le t)
  have ea := allParties_old (t := t) hio
  have hdeal : (allParties t)[i] ∈ t.dealers := (dealersEnd_parties ht hi').1 hi
  have hw := width_ge ok ht b
  set s := circleSide (dealSide t b) with hs
  have hcut : ((allParties t).drop (placesOf t s).1).take ((placesOf t s).2 - (placesOf t s).1) = sideParties t s :=
    placesOf_parties t s
  have hlen : (sideParties t s).length = (placesOf t s).2 - (placesOf t s).1 := by
    rw [← hcut]; have := placesOf_le_length t s; simp; omega
  have gl : (if (allParties t)[i] ∈ t.holders b then t.dealers else t.holders b) = sideParties t s := by
    cases b
    · simp [Task.holders, hdeal, hs, dealSide, circleSide, sideParties]
    · by_cases hn : t.receivers = ∅
      · have : (allParties t)[i] ∈ t.holders true := by
          simp only [Task.holders, if_true, if_pos hn]; rw [ea]; exact List.getElem_mem _
        simp [this, hs, dealSide, hn, circleSide, sideParties]
      · have : (allParties t)[i] ∉ t.holders true := by
          simp only [Task.holders, if_true, if_neg hn]; rw [ea]
          exact olds_news_disjoint ht (List.getElem_mem _)
        rw [if_neg this]; simp [hs, dealSide, hn, circleSide, sideParties, Task.holders, Task.receiverList]
  have gi : t.dealers.idxOf (allParties t)[i] = i := by
    have hd : i < t.dealers.length := by rw [dealers_eq]; simp; omega
    have : (allParties t)[i] = t.dealers[i] := by
      rw [ea]; simp only [dealers_eq, List.getElem_take]
    have nd : t.dealers.Nodup := by rw [dealers_eq]; exact (olds_nodup' t).sublist (List.take_sublist _ _)
    rw [this]; exact nd.idxOf_getElem i hd
  unfold Task.seeded seededOf
  rw [gl, gi, degree_dealSide ht, rotate_take_map _ _ _ (hlen ▸ hw), List.map_map, ← hs]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range'_1] at hk
  have hpos : 0 < (placesOf t s).2 - (placesOf t s).1 := by omega
  have hm := Nat.mod_lt (i + k) hpos
  simp only [Function.comp, hlen]
  rw [← hcut, List.getElem?_take_of_lt hm, List.getElem?_drop]

theorem mem_map_getElem {α} {L : List α} (hL : L.Nodup) {l : List ℕ} (hb : ∀ y ∈ l, y < L.length) {x : ℕ}
    (hx : x < L.length) : x ∈ l ↔ some L[x] ∈ l.map (L[·]?) := by
  constructor
  · intro m; exact List.mem_map.2 ⟨x, m, List.getElem?_eq_getElem hx⟩
  · intro m
    obtain ⟨y, hy, e⟩ := List.mem_map.1 m
    rw [List.getElem?_eq_getElem (hb y hy), Option.some.injEq] at e
    exact (hL.getElem_inj_iff.1 e) ▸ hy

theorem seededOf_lt (ok : G.Ok) (ht : t.Ok) (b : Bool) (i : ℕ) : ∀ y ∈ seededOf t (dealSide t b) i, y < (allParties t).length := by
  intro y hy
  have hw := width_ge ok ht b
  have := placesOf_le_length t (circleSide (dealSide t b))
  simp only [seededOf, List.mem_map] at hy
  obtain ⟨k, -, rfl⟩ := hy
  have := Nat.mod_lt (i + k) (show 0 < (placesOf t (circleSide (dealSide t b))).2 - (placesOf t (circleSide (dealSide t b))).1 by omega)
  omega

theorem deals_unseeded (ok : G.Ok) (ht : t.Ok) (b : Bool) {i j : ℕ} (hi : i < (allParties t).length)
    (hj : j < (allParties t).length) :
    (i < dealersEnd t ∧ inSide t (dealSide t b) j ∧ i ≠ j ∧ j ∉ seededOf t (dealSide t b) i) ↔
      t.Unseeded b (allParties t)[i] (allParties t)[j] := by
  have nd := allParties_nodup ht
  unfold Task.Unseeded
  rw [dealersEnd_parties ht hi, inSide_iff ht _ hj, dealSide_parties]
  refine and_congr_right fun hd => and_congr_right fun _ => ?_
  have hid := (dealersEnd_parties ht hi).2 hd
  rw [mem_map_getElem nd (seededOf_lt ok ht b i) hj, seededOf_parties ok ht b hid hi, List.mem_map_of_injective (Option.some_injective _)]
  exact and_congr_left' ⟨fun h e => h ((nd.getElem_inj_iff).1 e).symm, fun h e => h (by subst e; rfl)⟩

end Refine.MoulinMajorityFull
