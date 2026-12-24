import Refine.Seed.Proof.Session.Orders

/-! # Layouts: values of the model as lists, and back -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)

/-! ## Lists of coordinates -/

section Vals
variable {M : Type} [AddCommGroup M] [Module F M]

theorem vals_length (fs : List (M →ₗ[F] F)) (y : M) : (vals fs y).length = fs.length := List.length_map _

theorem vals_getD (fs : List (M →ₗ[F] F)) (y : M) (i : ℕ) : (vals fs y).getD i 0 = fs.getD i 0 y := by
  simp only [vals, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fs[i]? <;> rfl

theorem vals_append (fs gs : List (M →ₗ[F] F)) (y : M) : vals (fs ++ gs) y = vals fs y ++ vals gs y := List.map_append

theorem vals_add (fs : List (M →ₗ[F] F)) (y z : M) :
    vals fs (y + z) = List.zipWith (· + ·) (vals fs y) (vals fs z) := by
  simp [vals, List.zipWith_map, List.zipWith_self]

theorem vals_sub (fs : List (M →ₗ[F] F)) (y z : M) :
    vals fs (y - z) = List.zipWith (· - ·) (vals fs y) (vals fs z) := by
  simp [vals, List.zipWith_map, List.zipWith_self]

theorem vals_comp {N : Type} [AddCommGroup N] [Module F N] (fs : List (N →ₗ[F] F)) (g : M →ₗ[F] N) (y : M) :
    vals (fs.map (· ∘ₗ g)) y = vals fs (g y) := by simp [vals, List.map_map, Function.comp_def]

theorem vals_flatMap {α : Type} (l : List α) (g : α → List (M →ₗ[F] F)) (y : M) :
    vals (l.flatMap g) y = l.flatMap fun a => vals (g a) y := by simp [vals, List.map_flatMap]

theorem vals_ofFn {n : ℕ} (g : Fin n → M →ₗ[F] F) (y : M) : vals (List.ofFn g) y = List.ofFn fun i => g i y := by
  simp [vals, List.map_ofFn, Function.comp_def]

/-- The weights of Lagrange on the values at the points xs give the values of the polynomial through them. -/
theorem mix_vals (fs : List (M →ₗ[F] F)) {xs : List F} (hn : xs.Nodup) (y : F → M) (x : F) {n : ℕ} (h : n ≤ fs.length) :
    mix (lagrange xs x) (xs.map fun j => vals fs (y j)) n = (vals fs (through xs.toFinset y x)).take n := by
  apply List.ext_getElem (by simp [mix, vals_length, h])
  intro i h1 h2
  have hi : i < n := by simpa [mix] using h1
  rw [List.getElem_take, ← List.getD_eq_getElem (vals _ _) 0, vals_getD, ← lagrange_through xs hn y x, map_sum]
  simp only [mix, List.getElem_ofFn]
  refine Fintype.sum_equiv (finCongr (List.length_map _)) _ _ fun k => ?_
  simp only [Fin.getElem_fin, List.getElem_map, finCongr_apply, Fin.val_cast, vals_getD, map_smul, smul_eq_mul]
  rw [List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]; rfl
end Vals

/-! ## Chunks side by side -/

theorem flatMap_length {α β : Type} (g : α → List β) (a : ℕ → α) (A : ℕ → ℕ) (n : ℕ) (h0 : A 0 = 0)
    (h : ∀ k < n, A (k + 1) = A k + (g (a k)).length) : (((List.range n).map a).flatMap g).length = A n := by
  induction n with
  | zero => simpa using h0.symm
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatMap_append, List.length_append, ih fun k hk => h k (by omega), h n (by omega)]
    simp

theorem flatMap_drop {α β : Type} (g : α → List β) (a : ℕ → α) (A : ℕ → ℕ) (n : ℕ) (h0 : A 0 = 0)
    (h : ∀ k < n, A (k + 1) = A k + (g (a k)).length) {k : ℕ} (hk : k < n) (Q : List β) :
    ∃ R, (((List.range n).map a).flatMap g ++ Q).drop (A k) = g (a k) ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - k - 1, by omega⟩
  rw [List.range_add, List.range_succ, List.map_append, List.map_append, List.flatMap_append, List.flatMap_append,
    List.append_assoc, List.append_assoc, List.drop_left' (flatMap_length g a A k h0 fun j hj => h j (by omega))]
  exact ⟨_, by simp; rfl⟩

theorem flatMap_slices {β : Type} (l : List β) (A L : ℕ → ℕ) (n : ℕ) (h : ∀ k < n, A (k + 1) = A k + L k) :
    ((List.range n).flatMap fun k => (l.drop (A k)).take (L k)) = (l.drop (A 0)).take (A n - A 0) ∧ A 0 ≤ A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨e, le⟩ := ih fun k hk => h k (by omega)
    have := h n (by omega)
    rw [List.range_succ, List.flatMap_append, e, show A (n + 1) - A 0 = (A n - A 0) + L n by omega, List.take_add,
      List.drop_drop, show A 0 + (A n - A 0) = A n by omega]
    exact ⟨by simp, by omega⟩

theorem getD_drop (l : List F) (a i : ℕ) : (l.drop a).getD i 0 = l.getD (a + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem ofFn_getD (l : List F) (a n : ℕ) (h : a + n ≤ l.length) :
    (List.ofFn fun i : Fin n => l.getD (a + i.val) 0) = (l.drop a).take n := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
  exact List.getD_eq_getElem _ _ _

theorem getD_ofFn' {n : ℕ} (g : Fin n → F) (R : List F) (i : Fin n) : (List.ofFn g ++ R).getD i.val 0 = g i := by
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-! ## The rows and their places -/

variable {st : setup.Setup}

def rowAt (st : setup.Setup) (k : ℕ) : Rows st := .ofNat _ k

theorem rows_pos (h : PlanOk st.plan) : 1 ≤ rowsOf st.plan := by have := h.1; unfold rowsOf; omega
theorem row_lt (h : PlanOk st.plan) (v : Rows st) : v.val < rowsOf st.plan := by have := rows_pos h; have := v.isLt; omega
theorem rowAt_val (h : PlanOk st.plan) {k : ℕ} (hk : k < rowsOf st.plan) : (rowAt st k).val = k := by
  have := rows_pos h
  exact Nat.mod_eq_of_lt (by omega)
theorem rowAt_self (v : Rows st) : rowAt st v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
theorem rows_eq (h : PlanOk st.plan) : rows st = (List.range (rowsOf st.plan)).map (rowAt st) := by
  have := rows_pos h
  apply List.ext_getElem (by simp [rows]; omega)
  intro i h1 h2
  simp only [rows, List.getElem_finRange, List.getElem_map, List.getElem_range]
  exact Fin.ext (by rw [rowAt_val h (by simpa using h2)]; rfl)
theorem rows_length (h : PlanOk st.plan) : (rows st).length = rowsOf st.plan := by simp [rows_eq h]

theorem pad_ge (pl : setup.Plan) (u : ℕ) : 21 ≤ padLen pl u := by unfold padLen; split_ifs <;> omega
theorem pad_le (pl : setup.Plan) (u : ℕ) : padLen pl u ≤ 226 := by unfold padLen; split_ifs <;> omega
theorem padAt_one (h : PlanOk st.plan) : padAt st.plan 1 = 0 := (layout _ h).2.2.2.2.1
theorem padAt_succ (h : PlanOk st.plan) (k : ℕ) : padAt st.plan (k + 1 + 1) = padAt st.plan (k + 1) + padLen st.plan (k + 1) :=
  (layout _ h).2.2.2.2.2.1 _ (by omega)
theorem padAt_mono (h : PlanOk st.plan) {k l : ℕ} (hk : k ≤ l) : padAt st.plan (k + 1) ≤ padAt st.plan (l + 1) := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => rw [padAt_succ h]; omega
theorem pairsLen_eq (st : setup.Setup) : pairsLen st.plan = padAt st.plan (rowsOf st.plan + 1) + 21 * rowsOf st.plan := by
  simp [pairsLen, maskAt]
theorem pairsLen_le (h : PlanOk st.plan) : pairsLen st.plan ≤ 2 ^ 26 := by
  rw [(layout _ h).2.2.2.2.2.2]; obtain ⟨-, a, b, c, -⟩ := h; unfold rowsOf; omega
theorem rows_le (h : PlanOk st.plan) : rowsOf st.plan ≤ 2 ^ 21 := by obtain ⟨-, a, b, c, -⟩ := h; unfold rowsOf; omega

theorem vals_pad (v : Rows st) (y : (model st).Pair v) : vals (padAxes st v) y = padList y.1 :=
  (vals_append _ _ y).trans (congrArg₂ _ (vals_ofFn _ y) (vals_ofFn _ y))
theorem vals_mask (v : Rows st) (y : (model st).Pair v) : vals (maskAxes st v) y = List.ofFn (n := 21) y.2 :=
  vals_ofFn _ y
theorem tag_length (y : (model st).Tag) : (List.ofFn (n := 21) y).length = 21 := List.length_ofFn
theorem coin_length (y : (model st).Coin) : (List.ofFn (n := 246) y).length = 246 := List.length_ofFn
theorem blind_length (y : _root_.Seed.Session.Blind (F := F) (types st)) : (List.ofFn (n := 36) y).length = 36 := List.length_ofFn
theorem pad_length (v : Rows st) (y : (model st).Pad v) : (padList y).length = padLen st.plan (v.val + 1) := by
  have := pad_ge st.plan (v.val + 1)
  simp only [padList, List.length_append, List.length_ofFn]
  show 21 + (padLen st.plan (v.val + 1) - 21) = _
  omega

/-- The pads of all rows. -/
def padsList (y : Pairs (model st)) : List F := (rows st).flatMap fun v => padList (y v).1
def masksList (y : Pairs (model st)) : List F := (rows st).flatMap fun v => List.ofFn (n := 21) (y v).2

theorem pairsList_eq (y : Pairs (model st)) : pairsList y = padsList y ++ masksList y := by
  rw [pairsList, pairsAxes, vals_append, vals_flatMap, vals_flatMap]
  simp only [vals_comp, vals_pad, vals_mask]; rfl

theorem pads_steps (h : PlanOk st.plan) (y : Pairs (model st)) : ∀ k < rowsOf st.plan,
    padAt st.plan (k + 1 + 1) = padAt st.plan (k + 1) + (padList (y (rowAt st k)).1).length := fun k hk => by
  rw [pad_length, rowAt_val h hk, padAt_succ h]
theorem pads_length (h : PlanOk st.plan) (y : Pairs (model st)) : (padsList y).length = padAt st.plan (rowsOf st.plan + 1) := by
  rw [padsList, rows_eq h]
  exact flatMap_length _ _ (fun k => padAt st.plan (k + 1)) _ (padAt_one h) (pads_steps h y)
theorem masks_length (h : PlanOk st.plan) (y : Pairs (model st)) : (masksList y).length = 21 * rowsOf st.plan := by
  rw [masksList, rows_eq h]
  exact flatMap_length _ _ (fun k => 21 * k) _ rfl fun k _ => by rw [tag_length]; omega
theorem pairs_length (h : PlanOk st.plan) (y : Pairs (model st)) : (pairsList y).length = pairsLen st.plan := by
  rw [pairsList_eq, List.length_append, pads_length h, masks_length h, pairsLen_eq]

theorem pads_drop (h : PlanOk st.plan) (y : Pairs (model st)) (v : Rows st) (Q : List F) :
    ∃ R, (padsList y ++ Q).drop (padAt st.plan (v.val + 1)) = padList (y v).1 ++ R := by
  have := flatMap_drop (fun v => padList (y v).1) (rowAt st) (fun k => padAt st.plan (k + 1)) _ (padAt_one h)
    (pads_steps h y) (row_lt h v) Q
  rwa [← rows_eq h, rowAt_self] at this
theorem masks_drop (h : PlanOk st.plan) (y : Pairs (model st)) (v : Rows st) (Q : List F) :
    ∃ R, (pairsList y ++ Q).drop (maskAt st.plan (v.val + 1)) = List.ofFn (n := 21) (y v).2 ++ R := by
  have := flatMap_drop (fun v => List.ofFn (n := 21) (y v).2) (rowAt st) (fun k => 21 * k) _ rfl
    (fun k _ => by rw [tag_length]; omega) (row_lt h v) Q
  rw [← rows_eq h, rowAt_self] at this
  rwa [pairsList_eq, List.append_assoc, maskAt, ← List.drop_drop, List.drop_left' (pads_length h y)]

theorem pairsOf_list (h : PlanOk st.plan) (y : Pairs (model st)) (Q : List F) : pairsOf st (pairsList y ++ Q) = y := by
  funext v
  obtain ⟨R, e⟩ := pads_drop h y v (masksList y ++ Q)
  obtain ⟨R', e'⟩ := masks_drop h y v Q
  rw [← List.append_assoc, ← pairsList_eq] at e
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (funext fun i => ?_)
  · show (pairsList y ++ Q).getD (_ + i.val) 0 = _
    rw [← getD_drop, e]; unfold padList; rw [List.append_assoc]; exact getD_ofFn' _ _ i
  · show (pairsList y ++ Q).getD (_ + 21 + i.val) 0 = _
    rw [Nat.add_assoc, ← getD_drop, e]; unfold padList
    rw [List.append_assoc, ← getD_drop, List.drop_left' (l₁ := List.ofFn (n := 21) (y v).1.1) List.length_ofFn]
    exact getD_ofFn' _ _ i
  · show (pairsList y ++ Q).getD (_ + i.val) 0 = _
    rw [← getD_drop, e']; exact getD_ofFn' _ _ i

theorem list_pairsOf (h : PlanOk st.plan) (l : List F) (hl : pairsLen st.plan ≤ l.length) :
    pairsList (pairsOf st l) = l.take (pairsLen st.plan) := by
  have hp := pairsLen_eq st
  have a : padsList (pairsOf st l) = l.take (padAt st.plan (rowsOf st.plan + 1)) := by
    have := (flatMap_slices l (fun k => padAt st.plan (k + 1)) (fun k => padLen st.plan (k + 1)) (rowsOf st.plan)
      fun k _ => padAt_succ h k).1
    simp only [Nat.zero_add, padAt_one h, List.drop_zero, Nat.sub_zero] at this
    rw [← this, padsList, rows_eq h, List.flatMap_map]
    refine List.flatMap_congr fun k hk => ?_
    have hk := List.mem_range.1 hk
    have := padAt_mono h (k := k + 1) (l := rowsOf st.plan) hk
    have := padAt_succ h k
    have := pad_ge st.plan (k + 1)
    have e := rowAt_val h hk
    show List.ofFn (fun i : Fin 21 => l.getD (padAt st.plan ((rowAt st k).val + 1) + i.val) 0) ++
      List.ofFn (fun i : Fin (padLen st.plan ((rowAt st k).val + 1) - 21) =>
        l.getD (padAt st.plan ((rowAt st k).val + 1) + 21 + i.val) 0) = _
    rw [e, ofFn_getD _ _ _ (by omega), ofFn_getD _ _ _ (by omega), ← List.drop_drop, ← List.take_add]
    congr 1; omega
  have b : masksList (pairsOf st l) = (l.drop (padAt st.plan (rowsOf st.plan + 1))).take (21 * rowsOf st.plan) := by
    have := (flatMap_slices l (fun k => padAt st.plan (rowsOf st.plan + 1) + 21 * k) (fun _ => 21) (rowsOf st.plan)
      fun k _ => by omega).1
    simp only [Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel_left] at this
    rw [← this, masksList, rows_eq h, List.flatMap_map]
    refine List.flatMap_congr fun k hk => ?_
    have hk := List.mem_range.1 hk
    show List.ofFn (fun i : Fin 21 => l.getD (maskAt st.plan ((rowAt st k).val + 1) + i.val) 0) = _
    rw [rowAt_val h hk, maskAt, Nat.add_sub_cancel, ofFn_getD _ _ _ (by omega)]
  rw [pairsList_eq, a, b, hp, List.take_add]

theorem rowList_eq (y : (model st).Row) : rowList y = pairsList y.1 ++ List.ofFn (n := 246) y.2 :=
  (vals_append _ _ y).trans (congrArg₂ _ (vals_comp _ _ y) (vals_ofFn _ y))
theorem row_length (h : PlanOk st.plan) (y : (model st).Row) : (rowList y).length = dealtLen st := by
  rw [rowList_eq, List.length_append, pairs_length h, coin_length, dealtLen]
theorem rowAxes_length (h : PlanOk st.plan) : (rowAxes st).length = dealtLen st := by
  rw [← row_length h 0, rowList, vals_length]
theorem pairsAxes_length (h : PlanOk st.plan) : (pairsAxes st).length = pairsLen st.plan := by
  rw [← pairs_length h 0, pairsList, vals_length]
theorem rowOf_list (h : PlanOk st.plan) (y : (model st).Row) (Q : List F) : rowOf st (rowList y ++ Q) = y := by
  rw [rowList_eq, List.append_assoc]
  refine Prod.ext (pairsOf_list h _ _) (funext fun i => ?_)
  show List.getD _ (_ + i.val) 0 = _
  rw [← getD_drop, List.drop_left' (pairs_length h _)]; exact getD_ofFn' _ _ i
theorem list_rowOf (h : PlanOk st.plan) (l : List F) (hl : dealtLen st ≤ l.length) :
    rowList (rowOf st l) = l.take (dealtLen st) := by
  unfold dealtLen at hl ⊢
  rw [rowList_eq, List.take_add]
  exact congrArg₂ _ (list_pairsOf h l (by omega)) (ofFn_getD _ _ _ hl)

/-- The coordinates of a point: those of the row, then the blinding values. -/
def pointAxes (st : setup.Setup) : List (Point (model st) (types st) →ₗ[F] F) :=
  (rowAxes st).map (· ∘ₗ .fst F _ _) ++ List.ofFn fun i : Fin 36 => .proj i ∘ₗ .snd F _ _
theorem pointList_eq (y : Point (model st) (types st)) : pointList y = vals (pointAxes st) y := by
  unfold pointList pointAxes rowList
  refine ((vals_append _ _ y).trans (congrArg₂ _ (vals_comp (rowAxes st) (.fst F _ _) y) ?_)).symm
  exact vals_ofFn (n := 36) _ y
theorem point_length (h : PlanOk st.plan) (y : Point (model st) (types st)) : (pointList y).length = dealtLen st + 36 := by
  rw [pointList, List.length_append, row_length h, blind_length]
theorem pointAxes_length (h : PlanOk st.plan) : (pointAxes st).length = dealtLen st + 36 := by
  rw [← point_length h 0, pointList_eq, vals_length]
theorem pointOf_list (h : PlanOk st.plan) (y : Point (model st) (types st)) : pointOf st (pointList y) = y := by
  refine Prod.ext (rowOf_list h _ _) (funext fun i => ?_)
  show List.getD _ (_ + i.val) 0 = _
  rw [← getD_drop, pointList, List.drop_left' (row_length h _), ← List.append_nil (List.ofFn _)]; exact getD_ofFn' _ _ i
theorem list_pointOf (h : PlanOk st.plan) (l : List F) (hl : l.length = dealtLen st + 36) : pointList (pointOf st l) = l := by
  conv_rhs => rw [← List.take_of_length_le hl.le, List.take_add]
  exact congrArg₂ _ (list_rowOf h l (by omega)) (ofFn_getD _ _ _ hl.ge)

end Refine.Seed.Session.Proof
