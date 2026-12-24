import Ml87.Fips204.Proof.Bits
-- A copy of `Fips204.Proof.HintPack` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # HintBitPack as a list of places and their counts -/
namespace Fips204
variable {p : Params}

/-- The places of the ones in row i. -/
def places (w : R2) : Bytes := (List.finRange 256).filter fun j => w[j]
theorem filter_length {n : ℕ} (w : Vector Bool n) : ((List.finRange n).filter fun j => w[j]).length = w.count true := by
  have e : w.toList = (List.finRange n).map fun j => w[j] := List.ext_getElem (by simp) fun i a b => by simp
  rw [← List.countP_eq_length_filter, ← Vector.count_toList, e, List.count, List.countP_map]
  exact List.countP_congr fun j _ => by simp
theorem places_length (w : R2) : (places w).length = w.count true := filter_length w
theorem forIn_id {ι σ : Type} (g : σ → ι → σ) (f : ι → σ → Id (ForInStep σ)) (h : ∀ a s, f a s = pure (.yield (g s a)))
    (l : List ι) (s : σ) : forIn l s f = pure (l.foldl g s) := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => rw [List.forIn_cons, List.foldl_cons, h]; exact ih _
def put (s : Bytes × ℕ) (j : Fin 256) : Bytes × ℕ := (s.1.set s.2 j, s.2 + 1)
def rowStep (h : Vector R2 p.k) (s : Bytes × ℕ) (i : Fin p.k) : Bytes × ℕ :=
  let t := (places h[i]).foldl put s
  (t.1.set (p.omega + i) (.ofNat 256 t.2), t.2)
theorem hintBitPack_fold (h : Vector R2 p.k) (hw : (h.toList.map (·.count true)).sum ≤ p.omega) :
    hintBitPack p h = ((List.finRange p.k).foldl (rowStep h) (List.replicate (p.omega + p.k) 0, 0)).1 := by
  rewrite [hintBitPack_form p h hw]
  dsimp only
  rw [forIn_id (rowStep h) _ fun i s => ?_]
  · rfl
  · rw [forIn_id (fun s j => if h[i][j] = true then put s j else s) _ fun j s => by split <;> rfl, rowStep, places, List.foldl_filter]
    rfl
theorem put_length (l : Bytes) (s : Bytes × ℕ) : (l.foldl put s).1.length = s.1.length := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; simp [put]
theorem hintBitPack_length (h : Vector R2 p.k) : (hintBitPack p h).length = p.omega + p.k := by
  have (l : List (Fin p.k)) (s : Bytes × ℕ) : (l.foldl (rowStep h) s).1.length = s.1.length := by
    induction l generalizing s with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih]; simp [rowStep, put_length]
  by_cases hw : (h.toList.map (·.count true)).sum ≤ p.omega
  · rw [hintBitPack_fold h hw, this]; simp
  · rw [hintBitPack_over p hw]; simp
theorem put_many (l A B : Bytes) (n : ℕ) (h : l.length ≤ n) : l.foldl put (A ++ List.replicate n 0 ++ B, A.length) =
    (A ++ l ++ List.replicate (n - l.length) 0 ++ B, (A ++ l).length) := by
  induction l generalizing A n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    have e : put (A ++ List.replicate (n + 1) 0 ++ B, A.length) a = ((A ++ [a]) ++ List.replicate n 0 ++ B, (A ++ [a]).length) := by
      simp [put, List.replicate_succ]
    rw [List.foldl_cons, e, ih _ _ (by simpa using h)]
    simp
theorem places_sum (l : List R2) : (l.flatMap places).length = (l.map (·.count true)).sum := by
  simp [List.length_flatMap, places_length]
theorem rows_put (h : Vector R2 p.k) (hw : (h.toList.map (·.count true)).sum ≤ p.omega) (m : ℕ) (hm : m ≤ p.k) :
    ((List.finRange p.k).take m).foldl (rowStep h) (List.replicate (p.omega + p.k) 0, 0) =
      ((h.toList.take m).flatMap places ++ List.replicate (p.omega - ((h.toList.take m).flatMap places).length) 0 ++
        (((List.range m).map fun i => .ofNat 256 ((h.toList.take (i + 1)).map (·.count true)).sum) ++ List.replicate (p.k - m) 0),
        ((h.toList.take m).flatMap places).length) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have t : h.toList.take (m + 1) = h.toList.take m ++ [h[m]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hm), Vector.getElem_toList]
    have le : ((h.toList.take (m + 1)).flatMap places).length ≤ p.omega := by
      refine le_trans ?_ hw
      rw [← places_sum]
      conv_rhs => rw [← List.take_append_drop (m + 1) h.toList, List.flatMap_append, List.length_append]
      omega
    have s := places_sum (h.toList.take (m + 1))
    rw [List.take_succ_eq_append_getElem (by simpa using hm), List.foldl_append, ih (by omega), List.range_succ, List.map_append,
      List.map_singleton, ← s]
    rw [t, List.flatMap_append, List.flatMap_singleton] at le ⊢
    simp only [List.foldl_cons, List.foldl_nil, rowStep, List.getElem_finRange, Fin.getElem_fin, Fin.val_cast]
    rw [put_many _ _ _ _ (by rw [List.length_append] at le; omega), show p.k - m = p.k - (m + 1) + 1 by omega, List.replicate_succ]
    refine Prod.ext ?_ rfl
    dsimp only
    rw [List.set_append_right _ _ (by simp at le ⊢; omega), List.set_append_right _ _ (by simp at le ⊢; omega)]
    have z : p.omega + m - ((h.toList.take m).flatMap places ++ places h[m] ++ List.replicate
        (p.omega - ((h.toList.take m).flatMap places).length - (places h[m]).length) 0).length -
        ((List.range m).map fun i => (Fin.ofNat 256 ((h.toList.take (i + 1)).map (·.count true)).sum : Fin 256)).length = 0 := by
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_range] at le ⊢; omega
    rw [z, List.set_cons_zero, List.length_append, Nat.sub_sub]
    simp only [List.append_assoc, List.singleton_append]
theorem hintBitPack_eq (h : Vector R2 p.k) (hw : (h.toList.map (·.count true)).sum ≤ p.omega) : hintBitPack p h =
    h.toList.flatMap places ++ List.replicate (p.omega - (h.toList.map (·.count true)).sum) 0 ++
      (List.range p.k).map fun i => .ofNat 256 ((h.toList.take (i + 1)).map (·.count true)).sum := by
  have e := rows_put h hw p.k le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le (l := h.toList) (by simp), places_sum] at e
  rw [hintBitPack_fold h hw, e]; simp
end Fips204
