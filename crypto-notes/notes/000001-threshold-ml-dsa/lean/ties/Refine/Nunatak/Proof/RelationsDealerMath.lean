import Refine.Nunatak.Proof.RelationsProduct
/-! # The dealer's relations of one coordinate, entry by entry -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Adder
open _root_.Nunatak.Engine.Adder (dealerRel₁ dealerRel₂ carryRel₁ carryRel₂ prodRel₁ prodRel₂ firstTriples stepTriples)
open Classical

/-- The dealer's relations of one coordinate, as the first (v false) or the second (v true) verifier holds them. -/
def dealerRels (S : Shape) (v : Bool) (L : Local S.n) : List (List Bit × Bit) := if v then dealerRel₂ S L else dealerRel₁ S L
def prodRelOf (v : Bool) (t : Bit × Bit × Bit) : List Bit × Bit := if v then prodRel₂ t else prodRel₁ t
variable {S : Shape} (v : Bool) (L : Local S.n)
theorem firstTriples_three : firstTriples L 3 = [(L.a 0, L.a 1, L.half (.first 0)), (L.a 0, L.a 2, L.half (.first 1)),
    (L.a 1, L.a 2, L.half (.first 2)), (L.half (.first 0), L.a 2, L.half (.first 3))] := by
  simp [firstTriples]
theorem dealerRels_eq (hw : S.w = 3) : dealerRels S v L = (List.range (S.n - 1)).map (fun i => if v then carryRel₂ L i
    else carryRel₁ L i) ++ (firstTriples L 3 ++ stepTriples S L).map (prodRelOf v) := by
  unfold dealerRels prodRelOf dealerRel₁ dealerRel₂
  rw [hw]; cases v <;> simp
theorem dealerRels_length (hw : S.w = 3) : (dealerRels S v L).length = S.n - 1 + 4 + (S.b - 3) := by
  rw [dealerRels_eq v L hw]; simp [firstTriples_three, stepTriples, hw]; omega
theorem dealerRels_mem_two (hw : S.w = 3) : ∀ x ∈ dealerRels S v L, x.1.length = 2 := by
  rw [dealerRels_eq v L hw]
  intro x hx
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with ⟨i, -, rfl⟩ | ⟨y, -, rfl⟩
  · cases v <;> simp [carryRel₁, carryRel₂]
  · cases v <;> simp [prodRelOf, prodRel₁, prodRel₂]
theorem dealerRels_two (hw : S.w = 3) : (dealerRels S v L).map (·.1.length) = List.replicate (S.n - 1 + 4 + (S.b - 3)) 2 := by
  refine List.eq_replicate_iff.2 ⟨by simp [dealerRels_length v L hw], fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact dealerRels_mem_two v L hw y hy
theorem slotOf_two {n j e : ℕ} (hj : j < n) : slotOf (List.replicate n 2) j e = 2 * j + e := by
  simp [slotOf, List.take_replicate, List.sum_replicate, Nat.min_eq_left hj.le]; ring
theorem dealerRels_carry (hw : S.w = 3) {j : ℕ} (hj : j < S.n - 1) (h : j < (dealerRels S v L).length) :
    (dealerRels S v L)[j] = if v then carryRel₂ L j else carryRel₁ L j := by
  have : (dealerRels S v L)[j]? = some (if v then carryRel₂ L j else carryRel₁ L j) := by
    rw [dealerRels_eq v L hw, List.getElem?_append_left (by simpa using hj)]; simp [hj]
  rw [List.getElem?_eq_getElem h] at this; exact Option.some.inj this
theorem dealerRels_first (hw : S.w = 3) {q : ℕ} (hq : q < 4) (h : S.n - 1 + q < (dealerRels S v L).length) :
    (dealerRels S v L)[S.n - 1 + q] = prodRelOf v ((firstTriples L 3)[q]'(by simp [firstTriples_three]; omega)) := by
  have : (dealerRels S v L)[S.n - 1 + q]? = some (prodRelOf v ((firstTriples L 3)[q]'(by simp [firstTriples_three]; omega))) := by
    rw [dealerRels_eq v L hw, List.getElem?_append_right (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem?_map]
    rw [List.getElem?_append_left (by simp [firstTriples_three]; omega), List.getElem?_eq_getElem]; rfl
  rw [List.getElem?_eq_getElem h] at this; exact Option.some.inj this
theorem dealerRels_step (hw : S.w = 3) {q : ℕ} (hq : q < S.b - 3) (h : S.n + 3 + q < (dealerRels S v L).length) (hn : 1 ≤ S.n) :
    (dealerRels S v L)[S.n + 3 + q] = prodRelOf v (maskAt L.half (3 + q), L.a (3 + q), prodAt L.half (3 + q)) := by
  have : (dealerRels S v L)[S.n + 3 + q]? = some (prodRelOf v (maskAt L.half (3 + q), L.a (3 + q), prodAt L.half (3 + q))) := by
    rw [dealerRels_eq v L hw, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map]
    rw [List.getElem?_append_right (by simp [firstTriples_three]; omega)]
    have e : S.n + 3 + q - (S.n - 1) - 4 = q := by omega
    simp only [firstTriples_three, List.length_cons, List.length_nil, stepTriples, hw, List.getElem?_map, zero_add,
      Nat.reduceAdd, e, List.getElem?_range hq, Option.map_some]
  rw [List.getElem?_eq_getElem h] at this; exact Option.some.inj this
/-- Factor e of dealer relation j stands at 2 j + e. -/
theorem dealerRels_slot (hw : S.w = 3) {j e : ℕ} (hj : j < (dealerRels S v L).length) (he : e < 2) :
    (factorsOf (dealerRels S v L)).getD (2 * j + e) 0 = ((dealerRels S v L)[j]).1[e]'(by
      rw [dealerRels_mem_two v L hw _ (List.getElem_mem hj)]; exact he) := by
  have := factorsOf_slot (dealerRels S v L) hj (t := e) (by rw [dealerRels_mem_two v L hw _ (List.getElem_mem hj)]; exact he)
  rwa [dealerRels_two v L hw, slotOf_two (by simpa [dealerRels_length v L hw] using hj)] at this
theorem dealerRels_beyondF (hw : S.w = 3) {s : ℕ} (hs : 2 * (S.n - 1 + 4 + (S.b - 3)) ≤ s) :
    (factorsOf (dealerRels S v L)).getD s 0 = 0 :=
  factorsOf_beyond _ (by rw [dealerRels_two v L hw, List.sum_replicate]; simpa [mul_comm] using hs)
theorem dealerRels_const (hw : S.w = 3) {j : ℕ} (hj : j < (dealerRels S v L).length) :
    (constsOf (dealerRels S v L)).getD j 0 = ((dealerRels S v L)[j]).2 := constsOf_get _ hj
theorem dealerRels_beyondL (hw : S.w = 3) {j : ℕ} (hj : S.n - 1 + 4 + (S.b - 3) ≤ j) :
    (constsOf (dealerRels S v L)).getD j 0 = 0 := constsOf_beyond _ (by rw [dealerRels_length v L hw]; exact hj)

end Refine.Nunatak
