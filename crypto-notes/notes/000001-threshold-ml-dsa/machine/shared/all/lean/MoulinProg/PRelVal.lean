import MoulinProg.PRelVal1
/-! The relations of the packed batch, round by round. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {R : Par} (hp : R.pk) (hR : R.Ok) (cs : List Common) {a a' : Nat → FP} {n j : Nat}
include hp hR
theorem relOf_at (h4 : 4 ≤ n) (hj : j < R.task.cnt n) : (R.lay cs).relOf (2 * R.task.R + lb R.task n + j) =
    Packed.Layout.plain R.task (Packed.Real.at' R.task n j)
      (if R.task.IsMasked n j then [(-1, imask R.task (R.task.pmNo n j)), (-1, iret R.task (R.task.pmNo n j))] else []) := 
  relOf_gen _ _ rfl rfl rfl rfl h4 hj
theorem rel_len (h4 : 4 ≤ n) (hj : j < R.task.cnt n) : ((R.lay cs).relOf (2 * R.task.R + lb R.task n + j)).1.length = np R.task n j := by
  rw [relOf_at hp hR cs h4 hj, ← np_eq _ h4 hj]
  simp [Packed.Layout.plain, Packed.Layout.prodsOf, Packed.Real.np]
theorem len_sum (h4 : 4 ≤ n) (h11 : n ≤ 11) (hj : j ≤ R.task.cnt n) :
    ((List.range (2 * R.task.R + lb R.task n + j)).map fun x => ((R.lay cs).relOf x).1.length).sum = 2 * R.task.R + xb R.task n + pre R.task n j := by
  have step : ∀ n j, 4 ≤ n → j ≤ R.task.cnt n →
      ((List.range (2 * R.task.R + lb R.task n)).map fun x => ((R.lay cs).relOf x).1.length).sum = 2 * R.task.R + xb R.task n →
      ((List.range (2 * R.task.R + lb R.task n + j)).map fun x => ((R.lay cs).relOf x).1.length).sum = 2 * R.task.R + xb R.task n + pre R.task n j :=
    fun n j h4 hj h => by
      rw [Packed.Real.sum_split, h, List.map_congr_left fun x hx => rel_len hp hR cs h4 (Nat.lt_of_lt_of_le (List.mem_range.1 hx) hj)]; rfl
  refine step n j h4 hj ?_
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  clear hj h4
  induction m with
  | zero =>
    show ((List.range (2 * R.task.R)).map _).sum = 2 * R.task.R
    rw [Packed.Real.sum_const (c := 1) fun x hx => by unfold Packed.Layout.relOf; rw [if_pos hx]; split <;> rfl, Nat.one_mul]
  | succ m ih =>
    have s := succ_eq R.task (n := m + 4) (by omega) (by omega)
    rw [show m + 1 + 4 = m + 4 + 1 from rfl, ← s.1, ← s.2, ← Nat.add_assoc, ← Nat.add_assoc]
    exact step _ _ (by omega) (Nat.le_refl _) (ih (by omega))
/-- Product e of value j of round n. -/
theorem rel_prod (h4 : 4 ≤ n) (hj : j < R.task.cnt n) {e : Nat} (he : e < np R.task n j) :
    (fX R.task (R.lay cs) a (xb R.task n + pre R.task n j + e), fY R.task (R.lay cs) a (xb R.task n + pre R.task n j + e)) =
      ((Packed.Layout.prodsOf R.task (Packed.Real.at' R.task n j)).map fun x => (evA a x.1, evA a x.2)).getD e (0, 0) := by
  have u := nums R.task h4 (le11 _ hj) j
  have nu := Packed.Layout.nums R.task
  have pm : PM R.task = 3 * R.task.b + 1642 * R.task.G := rfl
  have k := flat_getD (fun k => ((R.lay cs).relOf k).1.map fun p => (evA a p.1, evA a p.2)) (0, 0) (N := R.task.nrel)
    (k := 2 * R.task.R + lb R.task n + j) (e := e) (by omega) (by rw [List.length_map, rel_len hp hR cs h4 hj]; exact he)
  simp only [List.length_map] at k
  rw [len_sum hp hR cs h4 (le11 _ hj) (Nat.le_of_lt hj), relOf_at hp hR cs h4 hj] at k
  unfold fX fY prods1
  rw [← Nat.add_assoc, ← Nat.add_assoc, k]; rfl
theorem rel_lin (h4 : 4 ≤ n) (hj : j < R.task.cnt n) : fL R.task (R.lay cs) a (lb R.task n + j) =
    evA a (Packed.Layout.form R.task (Packed.Real.at' R.task n j).lin) -
      if R.task.IsMasked n j then res R.task a (R.task.pmNo n j) else 0 := by
  unfold fL res
  rw [← Nat.add_assoc, relOf_at hp hR cs h4 hj]
  split <;> simp only [evA, Packed.Aff.fn, Packed.Layout.plain, lsum_append, lsum_cons, lsum_nil] <;> grind
theorem pre_vals : (∀ p, p ≤ R.task.b → pre R.task 4 p = 9 * p ∧ pre R.task 4 (R.task.b + p) = 9 * R.task.b + 4 * p) ∧
    (∀ t, pre R.task 4 (2 * R.task.b + t) = 13 * R.task.b + t) ∧ (∀ t, t ≤ R.task.b → pre R.task 5 t = 10 * t) ∧
    (∀ t, pre R.task 5 (R.task.b + t) = 10 * R.task.b + t) ∧ (∀ n t, n = 6 ∨ n = 9 ∨ n = 10 → pre R.task n t = t) ∧
    (∀ t, t ≤ 64 * R.task.G → pre R.task 7 t = 8 * t) ∧ (∀ t, pre R.task 7 (64 * R.task.G + t) = 512 * R.task.G + t) ∧
    (∀ t, t ≤ 28 * R.task.G → pre R.task 8 t = 64 * t) ∧ (∀ t, pre R.task 8 (28 * R.task.G + t) = 1792 * R.task.G + t) ∧
    (∀ t, t ≤ 2 * R.task.G → pre R.task 11 t = 0) ∧ ∀ t, pre R.task 11 (2 * R.task.G + t) = 2 * t := pre_rest _
/-- The returned share of a masked relation of round n stands among those of this round. -/
theorem iret_at (h : R.task.IsMasked n j) : iret R.task (R.task.pmNo n j) = base R.task + rb R.task n + (if n = 6 then j - R.task.b else j) ∧
    (if n = 6 then j - R.task.b else j) < R.toS n := by
  obtain ⟨h4, h10, hj, z5, z6, -⟩ := h
  have u := nums R.task h4 (by omega) j
  have z4 : R.task.zr 4 = 3 * R.task.b + 356 * R.task.G := rfl
  have c6 : R.task.cnt 6 = R.task.b + 187 * R.task.G := rfl
  unfold iret Par.toS
  repeat' split
  all_goals omega
theorem opening_eq (h4 : 4 ≤ n) (hj : j < R.task.cnt n) (hz : ∀ x, base R.task + rb R.task n ≤ x → x < nS R.task → a x = 0) :
    R.opening n j a = lsum (List.range (np R.task n j)) (fun e => fX R.task (R.lay cs) a (xb R.task n + pre R.task n j + e) *
      fY R.task (R.lay cs) a (xb R.task n + pre R.task n j + e)) + fL R.task (R.lay cs) a (lb R.task n + j) := by
  have p := fun e he => rel_prod hp hR cs (a := a) h4 hj (e := e) he
  have l : np R.task n j = ((Packed.Layout.prodsOf R.task (Packed.Real.at' R.task n j)).map fun x => (evA a x.1, evA a x.2)).length := by
    rw [← np_eq _ h4 hj]; simp [Packed.Layout.prodsOf, Packed.Real.np]
  rw [lsum_congr fun e he => pair_mul (p e (List.mem_range.1 he)), rel_lin hp hR cs h4 hj, l, lsum_getD _ (0, 0) mul2, lsum_map]
  unfold mul2
  have u := nums R.task h4 (le11 _ hj) j
  unfold Par.opening
  simp only [if_neg (show ¬ n = 3 by omega)]
  by_cases m : R.task.IsMasked n j
  · have t := iret_at hp hR m
    have z : a (iret R.task (R.task.pmNo n j)) = 0 := hz _ (by omega) (by
      have := iret_lt R.task (n := 11) (by omega) (by omega) (Packed.Real.rm_pm m).1 (by rw [(Packed.Real.rm_pm m).2]; have := m.2.1; omega)
      have v := nums R.task (n := 11) (by omega) (by omega) 0
      have pm : PM R.task = 3 * R.task.b + 1642 * R.task.G := rfl
      unfold nS; omega)
    rw [if_pos m, if_pos (by unfold Task.IsMasked Task.IsZero at m; omega), res, z]
    simp only [evA]; grind
  · rw [if_neg m, if_neg (by unfold Task.IsMasked Task.IsZero at m; omega)]
    simp only [evA]; grind
/-- The relations up to round n read no share that is returned in round n or later, but their own results. -/
theorem log_congr (h4 : 4 ≤ n) (h11 : n ≤ 11) (cs' : List Common) (h : ∀ x, x < base R.task + rb R.task n → a x = a' x) :
    (∀ t, t < xb R.task (n + 1) → fX R.task (R.lay cs) a t = fX R.task (R.lay cs') a' t ∧ fY R.task (R.lay cs) a t = fY R.task (R.lay cs') a' t) ∧
    (∀ k, k < lb R.task n → fL R.task (R.lay cs) a k = fL R.task (R.lay cs') a' k) ∧
    ∀ j, j < R.task.cnt n → fL R.task (R.lay cs') a' (lb R.task n + j) = fL R.task (R.lay cs) a (lb R.task n + j) -
      if R.task.IsMasked n j then a' (iret R.task (R.task.pmNo n j)) - a (iret R.task (R.task.pmNo n j)) else 0 := by
  have ok := fun n j => Packed.Real.at_ok (L := R.lay cs) rfl n j
  have hm : ∀ m, 4 ≤ m → m ≤ n → ∀ x, x < base R.task + rb R.task m → a x = a' x := fun m a b x hx =>
    h x (Nat.lt_of_lt_of_le hx (Nat.add_le_add_left (rb_le _ a b h11) _))
  have mk : ∀ m j, R.task.IsMasked m j → a (imask R.task (R.task.pmNo m j)) = a' (imask R.task (R.task.pmNo m j)) := fun m j k => h _ (by
    have := (Packed.Real.rm_pm k).1
    have := n0_eq R.task
    unfold imask Packed.Lay.base; omega)
  refine ⟨fun t ht => ?_, fun k hk => ?_, fun j hj => ?_⟩
  · have : ∃ m j e, 4 ≤ m ∧ m ≤ n ∧ j < R.task.cnt m ∧ e < np R.task m j ∧ t = xb R.task m + pre R.task m j + e := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      clear h hm mk h4
      induction m with
      | zero =>
        rw [← (succ_eq R.task (n := 0 + 4) (by omega) h11).2] at ht
        obtain ⟨j, a, e, b, c⟩ := sum_find _ _ t (show t < pre R.task 4 (R.task.cnt 4) from Nat.zero_add (pre _ _ _) ▸ ht)
        exact ⟨4, j, e, by omega, by omega, a, b, by rw [c]; show _ = 0 + pre _ _ _ + e; rw [Nat.zero_add]; rfl⟩
      | succ m ih =>
        by_cases c : t < xb R.task (m + 4 + 1)
        · obtain ⟨x, j, e, a, b, r⟩ := ih (by omega) c
          exact ⟨x, j, e, a, by omega, r⟩
        · rw [← (succ_eq R.task (n := m + 1 + 4) (by omega) h11).2] at ht
          rw [show m + 4 + 1 = m + 1 + 4 from rfl] at c
          obtain ⟨j, a, e, b, d⟩ := sum_find _ _ (t - xb R.task (m + 1 + 4)) (show _ < pre R.task (m + 1 + 4) (R.task.cnt (m + 1 + 4)) by omega)
          exact ⟨m + 1 + 4, j, e, by omega, by omega, a, b, by unfold pre; omega⟩
    obtain ⟨m, j, e, m4, mn, hj, he, rfl⟩ := this
    have k := rel_prod hp hR cs (a := a) m4 hj he
    rw [prods_congr (L := R.lay cs) rfl m4 (by omega) (hm m m4 mn) (ok m j), ← rel_prod hp hR cs' (a := a') m4 hj he] at k
    exact Prod.mk.inj k
  · have : ∃ m j, 4 ≤ m ∧ m < n ∧ j < R.task.cnt m ∧ k = lb R.task m + j := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      clear h hm mk h4
      induction m with
      | zero => cases hk
      | succ m ih =>
        by_cases c : k < lb R.task (m + 4)
        · obtain ⟨x, j, a, b, r⟩ := ih (by omega) c
          exact ⟨x, j, a, by omega, r⟩
        · have s := (succ_eq R.task (n := m + 4) (by omega) (by omega)).1
          rw [show m + 1 + 4 = m + 4 + 1 from rfl] at hk
          exact ⟨m + 4, k - lb R.task (m + 4), by omega, by omega, by omega, by omega⟩
    obtain ⟨m, j, m4, mn, hj, rfl⟩ := this
    rw [rel_lin hp hR cs m4 hj, rel_lin hp hR cs' m4 hj, form_congr (L := R.lay cs) rfl m4 (by omega) (hm m m4 (by omega)) (ok m j).2.2]
    split
    · rename_i c
      rw [res, res, mk m j c, h _ (iret_lt _ h4 h11 (Packed.Real.rm_pm c).1 (by rw [(Packed.Real.rm_pm c).2]; exact mn))]
    · rfl
  · rw [rel_lin hp hR cs h4 hj, rel_lin hp hR cs' h4 hj, form_congr (L := R.lay cs) rfl h4 h11 h (ok n j).2.2]
    split
    · rename_i c
      rw [res, res, mk n j c]; grind
    · grind
end Threshold.JPf.Pk
