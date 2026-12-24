import Nunatak.Band.Statement.Attempt
import Common.Tools.Mean
/-! # A uniform offset turns truncation into a mask

Let the offset `ζ` be uniform modulo `q`, and put `v = ψ + ζ`. Then `v` is uniform whatever `ψ` is. The number `a` of
the cell of width `2^w` that holds `v`, and the place `r` of `v` in that cell, name `v` once, since `v = 2^w a + r`. So
each pair `(a, r)` with `r` inside cell `a` has the chance `1/q`, and no other pair occurs. And since `2^w a + r` is the
value of `v`, the offset is `2^w a - (ψ - r)`: the offset and the cell tell what the cell and `ψ - r` tell. -/
noncomputable section
namespace Nunatak.Band
open Classical Common
open scoped BigOperators ENNReal

/-- The number of the cell of width `2^w` that holds a value, and the place of the value in that cell. -/
def cellPlace (w : ℕ) (v : Fq) : ℕ × ℕ := (v.val / 2 ^ w, v.val % 2 ^ w)

/-- A place `r` lies inside cell `a` when it is below the width and the cell's start plus `r` is below `q`. -/
theorem inCell_iff (w a r : ℕ) : (r : ℤ) < (cellAt w a).2 ↔ r < 2 ^ w ∧ 2 ^ w * a + r < q := by
  have e : (cellAt w a).2 = min ((2 ^ w : ℕ) : ℤ) ((q : ℤ) - ((2 ^ w * a : ℕ) : ℤ)) := by
    unfold cellAt; push_cast; rfl
  rw [e, lt_min_iff]
  generalize 2 ^ w * a = b
  generalize 2 ^ w = P
  omega

/-- The value at place `r` of cell `a` has that cell and that place. -/
theorem cellPlace_natCast {w a r : ℕ} (h : r < 2 ^ w ∧ 2 ^ w * a + r < q) :
    cellPlace w ((2 ^ w * a + r : ℕ) : Fq) = (a, r) := by
  have hv : (((2 ^ w * a + r : ℕ) : Fq)).val = 2 ^ w * a + r := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h.2]
  unfold cellPlace
  rw [hv, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h.1, add_zero, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt h.1]

/-- A value is the start of its cell plus its place. -/
theorem natCast_cellPlace (w : ℕ) (v : Fq) : v = ((2 ^ w * (cellPlace w v).1 + (cellPlace w v).2 : ℕ) : Fq) := by
  unfold cellPlace
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- The chance of each cell and place, for a uniform offset. -/
theorem map_cellPlace (w : ℕ) (ψ : Fq) (a r : ℕ) :
    ((unif Fq).map fun ζ => ((ψ + ζ).val / 2 ^ w, (ψ + ζ).val % 2 ^ w)) (a, r) =
      if (r : ℤ) < (cellAt w a).2 then (q : ℝ≥0∞)⁻¹ else 0 := by
  have hm : ((unif Fq).map fun ζ => ((ψ + ζ).val / 2 ^ w, (ψ + ζ).val % 2 ^ w)) = (unif Fq).map (cellPlace w) := by
    calc ((unif Fq).map fun ζ => ((ψ + ζ).val / 2 ^ w, (ψ + ζ).val % 2 ^ w))
        = ((unif Fq).map (ψ + ·)).map (cellPlace w) := by
          rw [PMF.map_comp]; congr 1
      _ = (unif Fq).map (cellPlace w) := by rw [unif_map_add]
  rw [hm, PMF.map_apply, tsum_fintype]
  simp only [unif, PMF.uniformOfFintype_apply, ZMod.card]
  by_cases h : r < 2 ^ w ∧ 2 ^ w * a + r < q
  · rw [if_pos ((inCell_iff w a r).2 h), Finset.sum_eq_single ((2 ^ w * a + r : ℕ) : Fq)]
    · rw [if_pos (cellPlace_natCast h).symm]
    · intro v _ hv
      refine if_neg fun e => hv ?_
      rw [natCast_cellPlace w v, ← e]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [if_neg fun h' => h ((inCell_iff w a r).1 h')]
    refine Finset.sum_eq_zero fun v _ => if_neg fun e => h ?_
    have h1 : (cellPlace w v).2 < 2 ^ w := Nat.mod_lt _ (by positivity)
    have h2 : 2 ^ w * (cellPlace w v).1 + (cellPlace w v).2 < q := by
      unfold cellPlace; rw [Nat.div_add_mod]; exact ZMod.val_lt v
    rw [← e] at h1 h2
    exact ⟨h1, h2⟩

/-- The offset is the start of the cell less `ψ - r`. -/
theorem offset_eq (w : ℕ) (ψ ζ : Fq) :
    ζ = ((2 ^ w * ((ψ + ζ).val / 2 ^ w) : ℕ) : Fq) - (ψ - (((ψ + ζ).val % 2 ^ w : ℕ) : Fq)) := by
  have h := congrArg (Nat.cast : ℕ → Fq) (Nat.div_add_mod (ψ + ζ).val (2 ^ w))
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at h
  linear_combination -h

/-- **An offset turns truncation into a mask**. -/
theorem offset : Offset := fun w ψ => ⟨map_cellPlace w ψ, offset_eq w ψ⟩
end Nunatak.Band
