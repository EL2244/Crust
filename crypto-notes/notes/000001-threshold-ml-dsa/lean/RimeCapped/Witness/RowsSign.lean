import RimeCapped.Witness.RowsClaims
import RimeCapped.Witness.ZeroPath
import RimeCapped.Witness.SampleOnto
/-! # The honest run can sign at each of the eight rows -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Real Common Row
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball

theorem widest_down (r : Ints) (x s) (h : (widest r).check x s) : (widest r).check 0 s := by
  refine ⟨?_, fun z hz => le_trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, fun y hy => ?_⟩) (h.2 z hz)⟩
  · rw [real_zero]; simp [bare, Row.excess, energy]; positivity
  · have := ((mem_filter.1 hi).2 y hy).2
    rw [real_zero] at this
    simp [bare, nu, Row.inner, Row.shift, turn, scale_zero] at this
    exact absurd this (not_lt.2 (by positivity))
theorem rows_plain : ∀ r ∈ rows, 0 < r.Q ∧ r.lm ≤ 2 ^ 16 := by decide
theorem rowsSign_of (h : RowsAdmit) : RowsSign := fun r hr => by
  have F := Rows.rowsFit r hr _ (widest_sound r) (1 / 2 ^ 60) 0
  have hm : r.m ≤ 256 := F.sizes.2.2.1
  have ad := h r hr hm
  obtain ⟨o, ho⟩ := sample_onto ad.1.1
  refine zero_signs F (by simp [Ints.choice]; positivity) (by simp [Ints.choice]) (by simp [Ints.choice]) (by simp [Ints.choice]) ?_
    (zero_mem_piece hr _ (widest_sound r)) (fun _ => ⟨(first hm, flat), Option.mem_def.2 rfl, ad.1.1⟩) (widest_check r _) (widest_down r)
    (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩) (I := first hm) (o := o) (by norm_num) (fun e => ?_) (ho ▸ ad) (fun e => ?_)
    ⟨(rows_room r hr (widest r)).1, (rows_room r hr _).2, (rows_plain r hr).1⟩
  · have : (r.lm : ℝ) / 2 ^ 16 ≤ 1 := (div_le_one (by norm_num)).2 (by exact_mod_cast (rows_plain r hr).2)
    refine le_trans (show (1 / 2 ^ 57 : ℝ) ≤ (exp 1)⁻¹ from ?_) (inv_anti₀ (exp_pos _) (exp_le_exp.2 this))
    rw [one_div]; exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
  · obtain ⟨I, e, k⟩ := places_first (ρ := r.row (widest r)) hm (A := 0) (x := 0) (e := e) (b := 0)
      (keys := fun p => ⟨p.modNat, p.modNat.2.trans (by norm_num)⟩) (fun _ => rfl) (by simp [Ints.edge]) fun p => by
        rw [moved, app_zero_mat, Pi.zero_apply, Pi.zero_apply, ZMod.val_zero, zero_add, zero_add,
          Nat.div_eq_of_lt (Nat.div_lt_self (dA_pos ((Dvd.intro _ rfl).trans F.sizes.2.2.2)) one_lt_two), Nat.cast_zero]
    have : I = first hm := Subtype.ext (Finset.ext fun p => (k p).trans (by simp only [first, mem_filter, mem_univ, true_and]))
    exact this ▸ e
  · refine lt_of_le_of_lt (size_le_iff.2 fun i => ?_) (show 1 < _ by norm_num)
    simp only [Ints.monomial]; split_ifs <;> simp
end RimeCapped.Wit
