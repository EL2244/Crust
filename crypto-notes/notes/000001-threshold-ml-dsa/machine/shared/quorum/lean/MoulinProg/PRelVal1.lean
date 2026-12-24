import MoulinProg.PDealVal
/-! The relations of the packed batch, by numbers. -/
namespace Threshold.JPf.Pk
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.JCode Threshold.Moulin Threshold.Moulin.Spec Classical
open MM.Index (Task rank)
open MM.Packed.Lay
open MM.Packed (corrSet dealPoly maskPoly)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
section
variable (T : Task) {n j : Nat}
theorem nums (h4 : 4 ≤ n) (h11 : n ≤ 11) (j : Nat) :
    (n = 4 ∧ lb T n = 0 ∧ T.cnt n = 3 * T.b + 356 * T.G ∧ T.pmNo n j = j ∧ rb T n = 2 * T.R) ∨
    (n = 5 ∧ lb T n = 3 * T.b + 356 * T.G ∧ T.cnt n = T.b + 159 * T.G ∧ T.pmNo n j = 3 * T.b + 356 * T.G + (j - T.b) ∧
      rb T n = 2 * T.R + 3 * T.b + 356 * T.G) ∨
    (n = 6 ∧ lb T n = 4 * T.b + 515 * T.G ∧ T.cnt n = T.b + 187 * T.G ∧ T.pmNo n j = 3 * T.b + 515 * T.G + (j - T.b) ∧
      rb T n = 2 * T.R + 4 * T.b + 515 * T.G) ∨
    (n = 7 ∧ lb T n = 5 * T.b + 702 * T.G ∧ T.cnt n = 830 * T.G ∧ T.pmNo n j = 3 * T.b + 702 * T.G + j ∧ rb T n = 2 * T.R + 4 * T.b + 702 * T.G) ∨
    (n = 8 ∧ lb T n = 5 * T.b + 1532 * T.G ∧ T.cnt n = 66 * T.G ∧ T.pmNo n j = 3 * T.b + 1532 * T.G + j ∧ rb T n = 2 * T.R + 4 * T.b + 1532 * T.G) ∨
    (n = 9 ∧ lb T n = 5 * T.b + 1598 * T.G ∧ T.cnt n = 30 * T.G ∧ T.pmNo n j = 3 * T.b + 1598 * T.G + j ∧ rb T n = 2 * T.R + 4 * T.b + 1598 * T.G) ∨
    (n = 10 ∧ lb T n = 5 * T.b + 1628 * T.G ∧ T.cnt n = 14 * T.G ∧ T.pmNo n j = 3 * T.b + 1628 * T.G + j ∧ rb T n = 2 * T.R + 4 * T.b + 1628 * T.G) ∨
    (n = 11 ∧ lb T n = 5 * T.b + 1642 * T.G ∧ T.cnt n = 248 * T.G ∧ T.pmNo n j = 3 * T.b + 1642 * T.G + j ∧ rb T n = 2 * T.R + 4 * T.b + 1642 * T.G) := by
  have s := T.st_vals
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [lb, Task.cnt, Task.zr, Task.pmNo, Task.zj, rb] <;> omega)
theorem le11 (hj : j < T.cnt n) : n ≤ 11 := by have := T.cnt_cases hj; omega
theorem np_eq (h4 : 4 ≤ n) (hj : j < T.cnt n) : Packed.Real.np (Packed.Real.at' T n j : Packed.RelSpec FP) = np T n j := by
  rw [Packed.Real.np_at h4 hj]
  unfold np Packed.Real.npAt
  repeat' split
  all_goals first | rfl | omega
theorem pre_add (n x y c : Nat) (h : ∀ t, t < y → np T n (x + t) = c) : pre T n (x + y) = pre T n x + c * y := by
  unfold pre; rw [Packed.Real.sum_split, Packed.Real.sum_const h]
theorem pre_zero (n c t : Nat) (h : ∀ x, x < t → np T n x = c) : pre T n t = c * t := by
  have := pre_add T n 0 t c fun x hx => by rw [Nat.zero_add]; exact h x hx
  rwa [Nat.zero_add, show pre T n 0 = 0 from rfl, Nat.zero_add] at this
theorem pre_rest : (∀ p, p ≤ T.b → pre T 4 p = 9 * p ∧ pre T 4 (T.b + p) = 9 * T.b + 4 * p) ∧ (∀ t, pre T 4 (2 * T.b + t) = 13 * T.b + t) ∧
    (∀ t, t ≤ T.b → pre T 5 t = 10 * t) ∧ (∀ t, pre T 5 (T.b + t) = 10 * T.b + t) ∧ (∀ n t, n = 6 ∨ n = 9 ∨ n = 10 → pre T n t = t) ∧
    (∀ t, t ≤ 64 * T.G → pre T 7 t = 8 * t) ∧ (∀ t, pre T 7 (64 * T.G + t) = 512 * T.G + t) ∧
    (∀ t, t ≤ 28 * T.G → pre T 8 t = 64 * t) ∧ (∀ t, pre T 8 (28 * T.G + t) = 1792 * T.G + t) ∧
    (∀ t, t ≤ 2 * T.G → pre T 11 t = 0) ∧ ∀ t, pre T 11 (2 * T.G + t) = 2 * t := by
  have a4 : ∀ p, p ≤ T.b → pre T 4 p = 9 * p := fun p h => pre_zero T 4 9 p fun x hx => by simp only [np, if_true]; rw [if_pos (by omega)]
  have b4 : ∀ p, p ≤ T.b → pre T 4 (T.b + p) = 9 * T.b + 4 * p := fun p h => by
    rw [pre_add T 4 _ p 4 fun x hx => by simp only [np, if_true]; rw [if_neg (by omega), if_pos (by omega)], a4 _ (Nat.le_refl _)]
  have a5 : ∀ p, p ≤ T.b → pre T 5 p = 10 * p := fun p h => pre_zero T 5 10 p fun x hx => by
    unfold np; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]
  have a7 : ∀ p, p ≤ 64 * T.G → pre T 7 p = 8 * p := fun p h => pre_zero T 7 8 p fun x hx => by
    unfold np; rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]
  have a8 : ∀ p, p ≤ 28 * T.G → pre T 8 p = 64 * p := fun p h => pre_zero T 8 64 p fun x hx => by
    unfold np; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]
  have a11 : ∀ p, p ≤ 2 * T.G → pre T 11 p = 0 := fun p h => (pre_zero T 11 0 p fun x hx => by
    unfold np; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]).trans (Nat.zero_mul _)
  refine ⟨fun p h => ⟨a4 p h, b4 p h⟩, fun t => ?_, a5, fun t => ?_, fun n t h => ?_, a7, fun t => ?_, a8, fun t => ?_, a11, fun t => ?_⟩
  · rw [pre_add T 4 _ t 1 fun x hx => by simp only [np, if_true]; rw [if_neg (by omega), if_neg (by omega)],
      show 2 * T.b = T.b + T.b by omega, b4 _ (Nat.le_refl _)]; omega
  · rw [pre_add T 5 _ t 1 fun x hx => by unfold np; rw [if_neg (by omega), if_pos rfl, if_neg (by omega)], a5 _ (Nat.le_refl _)]; omega
  · rw [pre_zero T n 1 t fun x hx => by
      unfold np; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)], Nat.one_mul]
  · rw [pre_add T 7 _ t 1 fun x hx => by unfold np; rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)],
      a7 _ (Nat.le_refl _)]; omega
  · rw [pre_add T 8 _ t 1 fun x hx => by unfold np; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)],
      a8 _ (Nat.le_refl _)]; omega
  · rw [pre_add T 11 _ t 2 fun x hx => by
      unfold np; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)],
      a11 _ (Nat.le_refl _)]; omega
theorem succ_eq (h4 : 4 ≤ n) (h11 : n ≤ 11) : lb T n + T.cnt n = lb T (n + 1) ∧ xb T n + pre T n (T.cnt n) = xb T (n + 1) := by
  obtain ⟨-, a4, -, a5, c, -, a7, -, a8, -, a11⟩ := pre_rest T
  have e4 := a4 (T.b + 356 * T.G)
  have e5 := a5 (159 * T.G)
  have e6 := c 6 (T.b + 187 * T.G) (by omega)
  have e7 := a7 (766 * T.G)
  have e8 := a8 (38 * T.G)
  have e9 := c 9 (30 * T.G) (by omega)
  have e10 := c 10 (14 * T.G) (by omega)
  have e11 := a11 (246 * T.G)
  rw [show 2 * T.b + (T.b + 356 * T.G) = 3 * T.b + 356 * T.G by omega] at e4
  rw [show 64 * T.G + 766 * T.G = 830 * T.G by omega] at e7
  rw [show 28 * T.G + 38 * T.G = 66 * T.G by omega] at e8
  rw [show 2 * T.G + 246 * T.G = 248 * T.G by omega] at e11
  have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [lb, xb, Task.cnt, Task.zr, Nat.reduceAdd] <;> omega
theorem relOf_gen (L : Packed.Layout FP EP Place T)
    (e1 : L.msk = fun i => Packed.Real.at' T (Packed.Real.rm T i) (Packed.Real.jOf T i)) (e2 : L.mxd = Packed.Real.at' T 5)
    (e3 : L.non = Packed.Real.at' T 6) (e4 : L.fin = Packed.Real.at' T 11) (h4 : 4 ≤ n) (hj : j < T.cnt n) :
    L.relOf (2 * T.R + lb T n + j) = Packed.Layout.plain T (Packed.Real.at' T n j)
      (if T.IsMasked n j then [(-1, imask T (T.pmNo n j)), (-1, iret T (T.pmNo n j))] else []) := by
  have u := nums T h4 (le11 T hj) j
  have nu := Packed.Layout.nums T
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have pm : PM T = 3 * T.b + 1642 * T.G := rfl
  have nA : Packed.Layout.nA T = T.n4 + T.b + 159 * T.G := rfl
  by_cases m : T.IsMasked n j
  · have key : L.masked (T.pmNo n j) = Packed.Layout.plain T (Packed.Real.at' T n j) [(-1, imask T (T.pmNo n j)), (-1, iret T (T.pmNo n j))] := by
      unfold Packed.Layout.masked; rw [e1]; dsimp only; rw [Packed.Real.msk_eq m]
    rw [if_pos m, ← key]
    obtain ⟨-, h10, -, z5, z6, -⟩ := m
    unfold Packed.Layout.relOf
    repeat' split
    all_goals first | omega | (congr 1; omega)
  · rw [if_neg m]
    have : (n = 5 ∧ j < T.b) ∨ (n = 6 ∧ j < T.b) ∨ n = 11 := by
      have := le11 T hj
      unfold Task.IsMasked Task.IsZero at m; omega
    unfold Packed.Layout.relOf
    rcases this with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | rfl
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), e2, show 2 * T.R + lb T 5 + j - T.n4 = j by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e3,
        show 2 * T.R + lb T 6 + j - Packed.Layout.nA T = j by omega]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e4,
        show 2 * T.R + lb T 11 + j - Packed.Layout.nB T = j by omega]
theorem flat_getD {α : Type} (f : Nat → List α) (d : α) {N k e : Nat} (hk : k < N) (he : e < (f k).length) :
    ((List.range N).flatMap f).getD (((List.range k).map fun x => (f x).length).sum + e) d = (f k).getD e d := by
  obtain ⟨m, rfl⟩ : ∃ m, N = k + 1 + m := ⟨N - (k + 1), by omega⟩
  have l : ((List.range k).flatMap f).length = ((List.range k).map fun x => (f x).length).sum := List.length_flatMap
  rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left, List.flatMap_singleton, List.getElem?_append_left he,
    List.getD_eq_getElem?_getD]
theorem sum_find (f : Nat → Nat) (N t : Nat) (h : t < ((List.range N).map f).sum) :
    ∃ j, j < N ∧ ∃ e, e < f j ∧ t = ((List.range j).map f).sum + e := by
  induction N with
  | zero => cases h
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    by_cases c : t < ((List.range N).map f).sum
    · obtain ⟨j, a, b⟩ := ih c; exact ⟨j, by omega, b⟩
    · exact ⟨N, by omega, t - ((List.range N).map f).sum, by omega, by omega⟩
theorem lsum_getD {α : Type} (l : List α) (d : α) (g : α → FP) : lsum (List.range l.length) (fun e => g (l.getD e d)) = lsum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.length_cons, lsum_range_succ', lsum_cons, ← ih]; rfl
def mul2 (z : FP × FP) : FP := z.1 * z.2
theorem pair_mul {x y : FP} {z : FP × FP} (h : (x, y) = z) : x * y = mul2 z := h ▸ rfl
theorem iret_lt {i : Nat} (h4 : 4 ≤ n) (h11 : n ≤ 11) (hi : i < PM T) (hr : Packed.Real.rm T i < n) : iret T i < base T + rb T n := by
  have u := nums T h4 h11 0
  have s := T.st_vals
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have pm : PM T = 3 * T.b + 1642 * T.G := rfl
  unfold Packed.Real.rm at hr
  unfold iret
  repeat' split at hr
  all_goals split <;> omega
theorem rb_le {m : Nat} (h4 : 4 ≤ m) (h : m ≤ n) (h11 : n ≤ 11) : rb T m ≤ rb T n := by
  have u := nums T h4 (by omega) 0
  have v := nums T (by omega : 4 ≤ n) h11 0
  omega
variable {T} {L : Packed.Layout FP EP Place T} (e : L.rm = Packed.Real.rm T) {a a' : Nat → FP} (h4 : 4 ≤ n) (h11 : n ≤ 11)
  (h : ∀ x, x < base T + rb T n → a x = a' x)
include e h4 h11 h
theorem form_congr {φ : Packed.Form FP} (ok : L.FormOk n φ) : evA a (Packed.Layout.form T φ) = evA a' (Packed.Layout.form T φ) := by
  have u := nums T h4 h11 0
  have n0 := n0_eq T
  have z4 : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have bs : base T = T.n0 - 12 := rfl
  unfold evA Packed.Aff.fn Packed.Layout.form
  congr 1
  refine lsum_congr fun x hx => ?_
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
  have k := ok t ht
  refine congrArg _ (h _ ?_)
  obtain ⟨c, i | p⟩ := t
  · have k1 : i < PM T := k.1
    have k2 := iret_lt T h4 h11 k1 (e ▸ k.2)
    simp only [Packed.Layout.atom, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show imask T i < _; unfold imask; omega
    · exact k2
  · have k1 : p < T.b := k.1
    have k2 : 5 < n := k.2
    have k3 := T.mx_lt k1
    simp only [Packed.Layout.atom, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show T.mx p < _; omega
    · show iretM T p < _; unfold iretM; omega
theorem prods_congr {s : Packed.RelSpec FP} (ok : L.SpecOk n s) :
    (Packed.Layout.prodsOf T s).map (fun x => (evA a x.1, evA a x.2)) = (Packed.Layout.prodsOf T s).map fun x => (evA a' x.1, evA a' x.2) := by
  have u := nums T h4 h11 0
  have n0 := n0_eq T
  have bs : base T = T.n0 - 12 := rfl
  refine List.map_congr_left fun x hx => ?_
  rcases List.mem_append.1 hx with hx | hx <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  · have k := ok.1 t ht
    simp only [evA, Packed.Aff.fn, lsum_cons, lsum_nil]
    rw [h (isrc T t.2) (by unfold isrc; omega), h (iρb T t.2) (by unfold iρb; omega)]
  · rw [form_congr e h4 h11 h (ok.2.1 t ht).1, form_congr e h4 h11 h (ok.2.1 t ht).2]
end
end Threshold.JPf.Pk
