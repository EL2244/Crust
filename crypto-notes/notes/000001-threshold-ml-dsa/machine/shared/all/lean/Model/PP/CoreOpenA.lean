import Model.PP.CoreTg
import Model.PP.ValEq
set_option linter.unusedSectionVars false
namespace E2E.PP.Op
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Packed.Layout MM.Index
attribute [local irreducible] Par.task Real.at'

def lim (T : Task) (n : Nat) : Nat := Lay.base T + if n ≤ 3 then 0 else 2 * T.R + (T.st n - T.R) + if 6 ≤ n then T.b else 0

theorem cnt_range {T : Task} {n j : Nat} (hj : j < T.cnt n) : 3 ≤ n ∧ n ≤ 11 := by
  unfold Task.cnt at hj; split at hj <;> omega
theorem st_le (T : Task) {n n' : Nat} (h : n ≤ n') : T.st n ≤ T.st n' := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_trans (Nat.le_add_right _ _) (T.st_mono h)
theorem lim_le (T : Task) {n : Nat} (h : n ≤ 11) : Lay.base T ≤ lim T n ∧ lim T n ≤ nS T := by
  have a := st_le T h
  have := T.pm_count
  unfold lim nS PM; split
  · omega
  · split <;> omega
theorem rm_lt {T : Task} {i n : Nat} (hi : i < PM T) (h : Real.rm T i < n) : T.R + i < T.st n ∧ (T.zr 4 ≤ i → 6 ≤ n) := by
  have s := T.st_vals
  have z : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  have p : PM T = 3 * T.b + 1642 * T.G := rfl
  have m := fun x (hx : x ≤ n) => st_le T hx
  unfold Real.rm at h
  repeat' split at h
  · have := m 5 (by omega); omega
  · have := m 6 (by omega); omega
  · have := m 7 (by omega); omega
  · have := m 8 (by omega); omega
  · have := m 9 (by omega); omega
  · have := m 10 (by omega); omega
  · have := m 11 (by omega); omega

section
variable {T : Task} {L : Layout FP EP Id T} (hrm : L.rm = Real.rm T) {n : Nat} (h4 : 4 ≤ n)
include hrm h4
theorem form_lim {φ : Form FP} (hφ : L.FormOk n φ) : (Layout.form T φ).on (· < lim T n) := by
  intro p hp
  simp only [Layout.form, List.mem_flatMap] at hp
  obtain ⟨t, ht, hp⟩ := hp
  have ok := hφ t ht
  have s := T.st_vals
  have z : T.zr 4 = 3 * T.b + 356 * T.G := rfl
  cases e : t.2 with
  | res i =>
    rw [e] at ok hp
    have x := idx ok.1 (b_pos T) (R_pos (T := T))
    have y := rm_lt ok.1 (hrm ▸ ok.2)
    simp only [atom, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show imask T i < lim T n
      unfold lim; omega
    · show iret T i < lim T n
      unfold lim iret; rw [if_neg (show ¬ n ≤ 3 by omega)]; split <;> split <;> omega
  | mres q =>
    rw [e] at ok hp
    have x := idx (PM_pos (T := T)) ok.1 (R_pos (T := T))
    have y := st_le T (show 5 ≤ n by have := ok.2; omega)
    have w := ok.1
    simp only [atom, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show T.mx q < lim T n
      unfold lim; omega
    · show iretM T q < lim T n
      unfold lim iretM; rw [if_neg (show ¬ n ≤ 3 by omega), if_pos (show 6 ≤ n from ok.2)]; omega
theorem spec_lim {s : RelSpec FP} (hs : L.SpecOk n s) :
    (∀ p ∈ prodsOf T s, p.1.on (· < lim T n) ∧ p.2.on (· < lim T n)) ∧ (Layout.form T s.lin).on (· < lim T n) := by
  refine ⟨fun p hp => ?_, form_lim hrm h4 hs.2.2⟩
  simp only [prodsOf, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · have x := idx (PM_pos (T := T)) (b_pos T) (hs.1 t ht)
    have w := hs.1 t ht
    constructor <;> intro p hp <;> obtain rfl := List.mem_singleton.1 hp
    · show isrc T t.2 < lim T n
      unfold lim; omega
    · show iρb T t.2 < lim T n
      unfold lim iρb; rw [if_neg (show ¬ n ≤ 3 by omega)]; omega
  · exact ⟨form_lim hrm h4 (hs.2.1 t ht).1, form_lim hrm h4 (hs.2.1 t ht).2⟩
end

theorem masked_of {T : Task} {n j : Nat} (hj : j < T.cnt n) (h3 : n ≠ 3) (c : n ≤ 10 ∧ ¬ ((n = 5 ∨ n = 6) ∧ j < T.b)) :
    T.IsMasked n j :=
  ⟨by have := cnt_range hj; omega, c.1, hj, fun x => c.2 ⟨.inl x.1, x.2⟩, fun x => c.2 ⟨.inr x.1, x.2⟩, fun x => by omega⟩

variable {R : Par}
theorem spec_at (n j : Nat) : (layG R []).SpecOk n (Real.at' R.task n j) := Real.at_ok rfl n j
theorem src_lt {j : Nat} (hj : j < R.task.cnt 3) : isrc R.task j < Lay.base R.task :=
  (idx (PM_pos (T := R.task)) (b_pos _) (show j < R.task.R from hj)).2.2.1
theorem mask_lt {n j : Nat} (h : R.task.IsMasked n j) : imask R.task (R.task.pmNo n j) < Lay.base R.task :=
  (idx (Real.rm_pm h).1 (b_pos _) (R_pos (T := R.task))).1

theorem opening_congr {n j : Nat} (hj : j < R.task.cnt n) {v v' : Nat → FP} (e : ∀ m, m < lim R.task n → v m = v' m) :
    R.opening n j v = R.opening n j v' := by
  have r := cnt_range hj
  have l := lim_le R.task r.2
  unfold Par.opening
  dsimp only
  by_cases c : n = 3
  · subst c; rw [if_pos rfl, if_pos rfl, e _ (by have := src_lt hj; omega)]
  · have s := spec_lim (L := layG R []) rfl (show 4 ≤ n by omega) (spec_at n j)
    have f : ∀ φ : Packed.Aff FP, φ.on (· < lim R.task n) → φ.fn (fun m _ => v m) 0 = φ.fn (fun m _ => v' m) 0 :=
      fun φ hφ => Aff.congr_on hφ e
    rw [if_neg c, if_neg c, lsum_congr (g := fun x : Packed.Aff FP × Packed.Aff FP => x.1.fn (fun m _ => v' m) 0 * x.2.fn (fun m _ => v' m) 0)
      fun p hp => by rw [f _ (s.1 p hp).1, f _ (s.1 p hp).2], f _ s.2]
    split
    · rename_i m; rw [e _ (by have := mask_lt (masked_of hj c m); omega)]
    · rfl

theorem opening_poly {n j d : Nat} {A : Nat → FP → FP} (hj : j < R.task.cnt n) (hA : ∀ m, m < nS R.task → IsPoly (d + 1) (A m)) :
    IsPoly (d + d + 1) fun x => R.opening n j (A · x) := by
  have r := cnt_range hj
  have l := lim_le R.task r.2
  unfold Par.opening
  dsimp only
  by_cases c : n = 3
  · subst c
    simp only [if_true]
    have := hA _ (show isrc R.task j < nS R.task by have := src_lt hj; omega)
    exact this.mul this
  · have s := spec_lim (L := layG R []) rfl (show 4 ≤ n by omega) (spec_at n j)
    have f : ∀ φ : Packed.Aff FP, φ.on (· < lim R.task n) → IsPoly (d + 1) (φ.fn A) :=
      fun φ hφ => Aff.isPoly (n := lim R.task n) hφ fun m hm => hA m (by omega)
    simp only [if_neg c]
    refine IsPoly.sub (IsPoly.add (IsPoly.lsum (g := fun (p : Packed.Aff FP × Packed.Aff FP) x => p.1.fn A x * p.2.fn A x)
      fun p hp => (f _ (s.1 p hp).1).mul (f _ (s.1 p hp).2)) ((f _ s.2).mono (by omega))) ?_
    by_cases m : n ≤ 10 ∧ ¬ ((n = 5 ∨ n = 6) ∧ j < R.task.b)
    · simp only [if_pos m]
      exact (hA _ (by have := mask_lt (masked_of hj c m); omega)).mono (by omega)
    · simp only [if_neg m]; exact IsPoly.zero _

theorem flat_getD {α : Type} (F F' : Nat → List α) {N M : Nat} (hM : M ≤ N) (he : ∀ ρ, ρ < M → F ρ = F' ρ) {x : Nat}
    (hx : x < ((List.range M).flatMap F).length) (d : α) :
    ((List.range N).flatMap F).getD x d = ((List.range N).flatMap F').getD x d := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hM
  have e : (List.range M).flatMap F' = (List.range M).flatMap F := by
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left fun ρ hρ => (he ρ (List.mem_range.1 hρ)).symm]
  rw [List.range_add, List.flatMap_append, List.flatMap_append, e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hx, List.getElem?_append_left hx]
theorem flat_len {α : Type} (F : Nat → List α) (len : Nat → Nat) (h : ∀ ρ, (F ρ).length = len ρ) (M : Nat) :
    ((List.range M).flatMap F).length = ((List.range M).map len).sum := by
  rw [List.length_flatMap, List.map_congr_left fun ρ _ => h ρ]
theorem cum_eq {r : Nat} (h1 : 1 ≤ r) (h9 : r ≤ 9) :
    Lay.base R.task + ((List.range (r - 1)).map fun ρ => R.toS (ρ + 3)).sum = lim R.task (r + 2) := by
  have s := R.task.st_vals
  have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [lim, List.range_succ, Par.toS, Task.cnt, Task.zr] <;> omega
theorem onS_pre (v : View) (i : Id) (tr : List Reply) {r : Nat} (h1 : 1 ≤ r) (h9 : r ≤ 9) {m : Nat} (hm : m < lim R.task (r + 2)) :
    R.onS v i (tr.take r) m = R.onS v i tr m := by
  have l := lim_le R.task (show r + 2 ≤ 11 by omega)
  unfold Par.onS
  dsimp only
  rw [headD_take _ _ h1]
  split
  · rfl
  · rename_i e
    have b : Lay.base R.task ≤ m := Nat.le_of_not_lt fun c => by simp [srcN, c] at e
    refine flat_getD _ _ (M := r - 1) (by omega) (fun ρ hρ => by rw [trD_take tr (by omega)]) ?_ 0
    rw [flat_len _ (fun ρ => R.toS (ρ + 3)) fun ρ => by simp [returned, tab]]
    have := cum_eq (R := R) h1 h9
    omega

end E2E.PP.Op
