import SeedEngine.Proof.SharingTools

/-! # Points from pieces, as points from a value and the points of `C⁺` -/
noncomputable section
namespace MoulinCores.Tabled
open SeedEngine Finset Classical
variable {H R : Type} [Fintype H] [CommRing R] (π : Points H R) {f : ℕ} {a : R}

/-- A point reads the sets without its holder alone. -/
theorem point_congr {P P' : Sets H f → R} {j : H} (h : ∀ U, j ∉ U.1 → P U = P' U) : π.point a P j = π.point a P' j :=
  sum_congr rfl fun U hU => by rw [h U (mem_filter.1 hU).2]
/-- **With the piece `v` at `C⁺` and the pieces `P₀` elsewhere,** a point follows from the sum and from the points that `P₀` gives on `C⁺`. -/
theorem point_hidden (hs : π.Slot a) (C' : Sets H f) {P P₀ : Sets H f → R} {v : R} {j : H} (h₀ : P₀ C' = 0)
    (h : ∀ U, j ∉ U.1 → P U = if U = C' then v else P₀ U) : π.point a P j = π.fill a C'.1 (v + ∑ U, P₀ U) (π.point a P₀) j := by
  rw [point_congr π h, Points.point_eq_fill hs C', π.fill_congr a _ (y' := π.point a P₀) fun l hl =>
    point_congr π fun U hU => if_neg fun e : U = C' => hU (e ▸ hl)]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ C'), ← add_sum_erase _ P₀ (mem_univ C'), if_pos rfl, h₀, zero_add]
  exact congrArg _ (sum_congr rfl fun U hU => if_neg (ne_of_mem_erase hU))
/-- The same for the value that a holder knows. -/
theorem sum_hidden (C' : Sets H f) {P P₀ : Sets H f → R} {v : R} {j : H} (h₀ : P₀ C' = 0)
    (h : ∀ U, j ∉ U.1 → P U = if U = C' then v else P₀ U) :
    ∑ U : Sets H f with j ∉ U.1, P U = (if j ∈ C'.1 then 0 else v) + ∑ U, without j P₀ U := by
  have e : ∑ U : Sets H f with j ∉ U.1, P U = ∑ U : Sets H f, ((if U = C' then (if j ∈ C'.1 then 0 else v) else 0) + without j P₀ U) := by
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    by_cases m : j ∈ U.1 <;> by_cases e : U = C'
    · subst e; simp [without, m]
    · simp [without, m, e]
    · subst e; simp [without, m, h _ m, h₀]
    · simp [without, m, e, h _ m]
  rw [e, sum_add_distrib, sum_ite_eq' univ C', if_pos (mem_univ _)]

end MoulinCores.Tabled
