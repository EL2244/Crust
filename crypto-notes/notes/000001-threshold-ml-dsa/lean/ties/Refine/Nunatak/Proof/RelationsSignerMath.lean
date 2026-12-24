import Refine.Nunatak.Proof.RelationsDealer
/-! # A signer's relations of one coordinate, entry by entry -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Adder
open _root_.Nunatak.Engine.Adder (signerRel₁ signerRel₂ firstHalves firstCoeffs alphaBeta oneOf)
open Classical

/-- The numbers of products of a signer's relations, for a first digit of three places. -/
def signerProducts (S : Shape) : List ℕ := 7 :: List.replicate (S.b - 4) 2 ++ List.replicate (S.n - S.b) 3
variable {S : Shape}
theorem firstHalves_three (L : Local S.n) : firstHalves L 3 =
    [L.a 0, L.a 1, L.half (.first 0), L.a 2, L.half (.first 1), L.half (.first 2), L.half (.first 3)] := by
  simp [firstHalves]
theorem firstCoeffs_three (r : ℕ → Bit) : firstCoeffs r 3 = [r 0 * r 1 * r 2, r 1 * r 2, r 0 * r 2, r 2, r 0 * r 1, r 1, r 0] := by
  simp [firstCoeffs]
theorem signerRel₁_eq (hw : S.w = 3) (ε : Fin 2) (L : Local S.n) : signerRel₁ S ε L =
    (firstHalves L 3, maskAt L.half 3) :: ((List.range (S.b - 4)).map fun j =>
      (([L.a (3 + j), maskAt L.half (3 + j)], prodAt L.half (3 + j) + maskAt L.half (3 + j + 1)) : List Bit × Bit)) ++
    (List.range (S.n - S.b)).map fun j =>
      (([L.a (S.b - 1), maskAt L.half (S.b - 1), prodAt L.half (S.b - 1)], L.a (S.b + j)) : List Bit × Bit) := by
  simp only [signerRel₁, hw, show S.b - 3 - 1 = S.b - 4 by omega]
theorem signerRel₂_eq (hw : S.w = 3) (ε : Fin 2) (r e t : ℕ → Bit) : signerRel₂ S ε r e t =
    (firstCoeffs r 3, t 3) :: ((List.range (S.b - 4)).map fun j =>
      (([r (3 + j) + e (3 + j), r (3 + j)], t (3 + j + 1) + oneOf ε * (r (3 + j) * e (3 + j))) : List Bit × Bit)) ++
    (List.range (S.n - S.b)).map fun j =>
      (([(alphaBeta S r e j).2 * (r (S.b - 1) + e (S.b - 1)), (alphaBeta S r e j).2 * r (S.b - 1), (alphaBeta S r e j).2],
        t (S.b + j) + oneOf ε * (r (S.b + j) + (alphaBeta S r e j).1 +
          (alphaBeta S r e j).2 * r (S.b - 1) * e (S.b - 1))) : List Bit × Bit) := by
  simp only [signerRel₂, hw, show S.b - 3 - 1 = S.b - 4 by omega]

theorem signerRel₁_products (hw : S.w = 3) (ε : Fin 2) (L : Local S.n) :
    (signerRel₁ S ε L).map (·.1.length) = signerProducts S := by
  rw [signerRel₁_eq hw]; simp only [signerProducts, List.map_append, List.map_cons, firstHalves_three, List.map_map]
  congr 2 <;> exact List.eq_replicate_iff.2 ⟨by simp, by simp⟩
theorem signerRel₂_products (hw : S.w = 3) (ε : Fin 2) (r e t : ℕ → Bit) :
    (signerRel₂ S ε r e t).map (·.1.length) = signerProducts S := by
  rw [signerRel₂_eq hw]; simp only [signerProducts, List.map_append, List.map_cons, firstCoeffs_three, List.map_map]
  congr 2 <;> exact List.eq_replicate_iff.2 ⟨by simp, by simp⟩
/-- Factor t of the entry x at place j stands at slotOf. -/
theorem factorsOf_at (l : List (List Bit × Bit)) {j t : ℕ} {x : List Bit × Bit} (e : l[j]? = some x) (ht : t < x.1.length) :
    (factorsOf l).getD (slotOf (l.map (·.1.length)) j t) 0 = x.1[t] := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact factorsOf_slot l hj ht
theorem constsOf_at (l : List (List Bit × Bit)) {j : ℕ} {x : List Bit × Bit} (e : l[j]? = some x) :
    (constsOf l).getD j 0 = x.2 := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact constsOf_get l hj
theorem slot_first {t : ℕ} : slotOf (signerProducts S) 0 t = t := by simp [slotOf]
theorem take_head_sum {a k m : ℕ} (hk : k ≤ m) : (List.take (k + 1) (a :: List.replicate m 2)).sum = a + 2 * k := by
  rw [List.take_succ_cons, List.sum_cons, List.take_replicate, List.sum_replicate, Nat.min_eq_left hk, smul_eq_mul, mul_comm]
theorem slot_step {q t : ℕ} (hq : q < S.b - 4) : slotOf (signerProducts S) (1 + q) t = 7 + 2 * q + t := by
  simp only [slotOf, signerProducts, add_comm 1 q]
  rw [List.take_append_of_le_length (by simp; omega), take_head_sum hq.le]
theorem slot_top {q t : ℕ} (hb : 4 ≤ S.b) (hq : q < S.n - S.b) :
    slotOf (signerProducts S) (1 + (S.b - 4) + q) t = 7 + 2 * (S.b - 4) + 3 * q + t := by
  simp only [slotOf, signerProducts]
  rw [List.take_append, List.sum_append, List.take_of_length_le (by simp; omega), List.length_cons, List.length_replicate,
    show 1 + (S.b - 4) + q - (S.b - 4 + 1) = q by omega, List.take_replicate, List.sum_replicate, Nat.min_eq_left hq.le,
    List.sum_cons, List.sum_replicate]
  simp; ring
theorem signerRel₁_first (hw : S.w = 3) (ε : Fin 2) (L : Local S.n) :
    (signerRel₁ S ε L)[0]? = some (firstHalves L 3, maskAt L.half 3) := by
  rw [signerRel₁_eq hw]; rfl
theorem signerRel₁_step (hw : S.w = 3) (ε : Fin 2) (L : Local S.n) {q : ℕ} (hq : q < S.b - 4) :
    (signerRel₁ S ε L)[1 + q]? = some ([L.a (3 + q), maskAt L.half (3 + q)], prodAt L.half (3 + q) + maskAt L.half (3 + q + 1)) := by
  rw [signerRel₁_eq hw, List.getElem?_append_left (by simp; omega), add_comm 1 q, List.getElem?_cons_succ]
  simp [hq]
theorem signerRel₁_top (hw : S.w = 3) (ε : Fin 2) (L : Local S.n) {q : ℕ} (hq : q < S.n - S.b) :
    (signerRel₁ S ε L)[1 + (S.b - 4) + q]? =
      some ([L.a (S.b - 1), maskAt L.half (S.b - 1), prodAt L.half (S.b - 1)], L.a (S.b + q)) := by
  rw [signerRel₁_eq hw, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_map, List.length_range, show 1 + (S.b - 4) + q - (S.b - 4 + 1) = q by omega]
  simp [hq]
theorem signerRel₂_first (hw : S.w = 3) (ε : Fin 2) (r e t : ℕ → Bit) :
    (signerRel₂ S ε r e t)[0]? = some (firstCoeffs r 3, t 3) := by
  rw [signerRel₂_eq hw]; rfl
theorem signerRel₂_step (hw : S.w = 3) (ε : Fin 2) (r e t : ℕ → Bit) {q : ℕ} (hq : q < S.b - 4) :
    (signerRel₂ S ε r e t)[1 + q]? = some ([r (3 + q) + e (3 + q), r (3 + q)], t (3 + q + 1) + oneOf ε * (r (3 + q) * e (3 + q))) := by
  rw [signerRel₂_eq hw, List.getElem?_append_left (by simp; omega), add_comm 1 q, List.getElem?_cons_succ]
  simp [hq]
theorem signerRel₂_top (hw : S.w = 3) (ε : Fin 2) (r e t : ℕ → Bit) {q : ℕ} (hq : q < S.n - S.b) :
    (signerRel₂ S ε r e t)[1 + (S.b - 4) + q]? =
      some ([(alphaBeta S r e q).2 * (r (S.b - 1) + e (S.b - 1)), (alphaBeta S r e q).2 * r (S.b - 1), (alphaBeta S r e q).2],
        t (S.b + q) + oneOf ε * (r (S.b + q) + (alphaBeta S r e q).1 + (alphaBeta S r e q).2 * r (S.b - 1) * e (S.b - 1))) := by
  rw [signerRel₂_eq hw, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_cons, List.length_map, List.length_range, show 1 + (S.b - 4) + q - (S.b - 4 + 1) = q by omega]
  simp [hq]
theorem signerProducts_sum (hb : 4 ≤ S.b) (hn : S.b ≤ S.n) : (signerProducts S).sum = 7 + 2 * (S.b - 4) + 3 * (S.n - S.b) := by
  simp [signerProducts, List.sum_replicate]; ring
theorem signerProducts_length : (signerProducts S).length = 1 + (S.b - 4) + (S.n - S.b) := by
  simp [signerProducts]; omega

end Refine.Nunatak
