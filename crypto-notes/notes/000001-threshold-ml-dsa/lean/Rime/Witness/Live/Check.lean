import Rime.Model.Functions
open Common
namespace Rime.Live
open Finset
theorem times_zero (b : Fin 256 → ℤ) : times 0 b = 0 := by funext k; simp [times]
theorem step_zero (b : ℤ) (k : ℕ) :
    mgfStep (.replicate 128 0, b, true) k = (.replicate 128 0, b + (k - 1), true) := by
  have v : (Vector.ofFn fun m : Fin 128 => if m = 0 then (0 : ℤ) else
      max (-2 ^ 27) (min (Vector.replicate 128 (0 : ℤ))[m] (2 ^ 27))) = .replicate 128 0 := by
    ext i hi; simp
  have f : (Vector.ofFn fun m : Fin 256 => if h : m.val < 128 then (Vector.replicate 128 (0 : ℤ))[m.val] else
      if h' : 128 < m.val then -(Vector.replicate 128 (0 : ℤ))[256 - m.val] else 0) = .replicate 256 0 := by
    ext i hi; simp
  have z : (fun x : Fin 256 => (Vector.replicate 256 (0 : ℤ))[x]) = 0 := by funext x; simp
  have sq : (Vector.ofFn fun m : Fin 128 => times 0 0 (m.castLE (by decide : 128 ≤ 256))) = .replicate 128 0 := by
    ext i hi; simp [times_zero]
  have w : squared (mirror (.replicate 128 0)) = .replicate 128 0 := by
    rw [show mirror (.replicate 128 0) = .replicate 256 0 from f, squared, z]; exact sq
  simp only [mgfStep, v, w]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i hi; simp
  · simp
  · simp
theorem fold_zero (l : List ℕ) (b : ℤ) :
    l.foldl mgfStep (.replicate 128 0, b, true) = (.replicate 128 0, b + (l.map fun k : ℕ => (k - 1 : ℤ)).sum, true) := by
  induction l generalizing b with
  | nil => simp
  | cons k l ih => rw [List.foldl_cons, step_zero, ih, List.map_cons, List.sum_cons, add_assoc]
theorem logMgf_zero : logMgf (.replicate 128 0) = (1176, true) := by
  rw [logMgf, fold_zero]; exact Prod.ext (by decide +kernel) rfl
theorem check_zero (nb nom lam : ℕ) (off : ℤ) (h : off + lam + 1176 ≤ 0) : keyCheck nb nom lam off 0 = true := by
  have p (n : ℕ) (l : Fin n) : part (0 : Vec n ℤ) l = 0 := rfl
  have g : (Vector.ofFn fun m : Fin 128 => gram 0 (m.castLE (by decide : 128 ≤ 256)) * (2 ^ 88 / nom) / 2 ^ 48) = .replicate 128 0 := by
    ext i hi; simp [gram, p, times_zero]
  have a : (Vector.ofFn fun m : Fin 128 => (lam : ℤ) * (Vector.replicate 128 (0 : ℤ))[m] / 2 ^ 10) = .replicate 128 0 := by
    ext i hi; simp
  simp only [keyCheck, g, spread, a, logMgf_zero]
  simp; omega
end Rime.Live
