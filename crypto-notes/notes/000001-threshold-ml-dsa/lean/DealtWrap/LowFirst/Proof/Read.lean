import DealtWrap.LowFirst.Proof.ReadHit
/-! # One read of the oracle -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check
variable {S : Setting}

theorem seen_eq {g : Ctx S} {j : Ideal S} {h z} (no : ¬ Hit g j h z) : (j.real g h).2 z = j.1.table z := by
  change (j.dealt g h z).or (j.1.table z) = _
  rcases e : j.dealt g h z with _ | v
  · rfl
  · exact (not_not.1 fun c => no ⟨v, e, c⟩).symm
theorem reads_hold : Reads := fun S g N z good n j i F F' one H => by
  have split (G : Hid S → ℝ≥0∞) (hG : ∀ h, ¬ Hit g j h z → mean (realRead z (j.real g h)) F ≤ G h) :
      mean (j.reals g) (fun u => mean (realRead z u) F) ≤ mean (unif (Hid S)) G + mean (unif (Hid S)) fun h => ind (Hit g j h z) := by
    rw [mean_reals]
    exact mean_le_add_bad _ (fun _ => mean_le_one _ one) fun h _ => hG h
  have hit := hit_le good i z
  rw [Nat.cast_one, one_mul, δ]
  rcases w : j.1.table z with _ | v
  · refine (split (fun h => mean z.law fun v => F (v, (j.withTable (update j.1.table z (some v))).real g h))
      fun h no => le_of_eq ?_).trans ?_
    · have d : j.dealt g h z = none := by
        rcases d : j.dealt g h z with _ | v
        · rfl
        · exact (no ⟨v, d, by rw [w]; nofun⟩).elim
      simp only [realRead, tab_none ((seen_eq no).trans w), mean_map, real_entry j h d]
    have swap : (mean (unif (Hid S)) fun h => mean z.law fun v => F (v, (j.withTable (update j.1.table z (some v))).real g h)) =
        mean z.law fun v => mean ((j.withTable (update j.1.table z (some v))).reals g) fun u => F (v, u) := by
      simp only [mean_reals]
      exact mean_comm ..
    have main : (mean z.law fun v => mean ((j.withTable (update j.1.table z (some v))).reals g) fun u => F (v, u)) ≤
        mean z.law (fun v => F' (v, j.withTable (update j.1.table z (some v)))) + (Ψ j + if j.1.Early z then guess S else 0) +
          (N * 2⁻¹ ^ 512 + mean z.law fun v => ind (TagClash j z v)) := by
      rw [← mean_add_const]
      refine (mean_le_add_bad _ (B := fun v => Clash j z v ∨ TagClash j z v) (fun _ => mean_le_one _ fun _ => one _)
        fun v _ free => ?_).trans (add_le_add le_rfl ((mean_ind_or_le ..).trans (add_le_add (clash_le i z) le_rfl)))
      exact (H v _ (i.entry w (fun c => free (.inl c)) fun c => free (.inr c))).trans (add_le_add le_rfl (potential_entry j z v))
    rw [swap]
    refine (add_le_add main le_rfl).trans ?_
    simp only [idealRead, tab_none w, mean_map]
    rw [add_assoc, add_assoc (_ * _), add_comm (mean z.law _) (mean (unif (Hid S)) _)]
    refine (add_le_add le_rfl (add_le_add le_rfl hit)).trans (le_of_eq ?_)
    split_ifs <;> ring
  · refine (split (fun h => F (v, j.real g h)) fun h no => le_of_eq ?_).trans ?_
    · simp only [realRead, tab_some ((seen_eq no).trans w), PMF.pure_map, mean_pure]
    simp only [idealRead, tab_some w, PMF.pure_map, mean_pure]
    rw [← mean_reals g j fun u => F (v, u)]
    refine add_le_add (H v j (i.mono _ _ _ (Nat.le_add_right ..))) ((le_self_add.trans hit).trans (le_trans ?_ le_self_add))
    split_ifs
    exacts [zero_le, le_rfl]
end DealtWrap.LowFirst
