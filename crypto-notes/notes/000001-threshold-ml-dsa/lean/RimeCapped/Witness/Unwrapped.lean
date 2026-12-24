import RimeCapped.Witness.Algebra
/-! # The sums agree whenever the sum of steps does not wrap -/
noncomputable section
namespace RimeCapped.Wit
open Classical Finset Function Common Row
variable {ρ : Row}

/-- **The sums agree,** under a premise on the sum of steps alone. How often honest sums meet it is not claimed. Each party l has a nonce y l on the coarse grid and a refinement r l to the fine
grid on I. At each place of I the sum of all steps lies within L''/2. Then all pads cancel, and w₁ holds the high bits of a vector within 3 T + 1 of the
offset's image plus all refined points. -/
def Unwrapped : Prop := ∀ ρ : Row, (ρ.L * ρ.L' : ℕ) ∣ 523776 → ∀ A e (I : Places ρ.m) (y : Fin ρ.T → Pair) (r : Fin ρ.T → Vec 6 ℤ)
  (p : Fin ρ.T → ρ.Low) (p' : Fin ρ.T → Top) (p'' : Fin ρ.T → ρ.Fine), (∀ x ∈ I.1, 2 * |∑ l, (r l x + ρ.dB / 2) / ρ.dB| < ρ.L'') →
  (∀ l, size (r l) < q ∧ ∀ x, OnGrid ρ.dA (image A (y l) x) ∧ if x ∈ I.1 then OnGrid ρ.dB (image A (y l) x + r l x) else r l x = 0) →
  let k := ∑ l, (index (image A (y l)) + pad (p l) (p' l)) - ∑ l, pad (p l) (p' l)
  let s := ∑ l, (steps I (r l) + p'' l) - ∑ l, p'' l
  ∃ a, highs A e I k s = highBits a ∧
    size (centred (a - (A.app (modq (ρ.offset e)) + ∑ l, image A ((y l).1, (y l).2 + r l)))) ≤ 3 * ρ.T + 1

theorem unwrapped : Unwrapped := by
  intro ρ h A e I y r p p' p'' wrap lie k s
  have hL : (ρ.L : ℕ) ∣ 523776 := (Dvd.intro _ rfl).trans h
  have hk : k = ∑ l, index (image A (y l)) := by simp only [k, sum_add_distrib, add_sub_cancel_right]
  have hs : s = ∑ l, steps I (r l) := by simp only [s, sum_add_distrib, add_sub_cancel_right]
  refine ⟨_, highs_eq .., ?_⟩
  rcases le_or_gt (q / 2) ρ.T with big | few
  · exact (size_centred_le _).trans (by omega)
  refine size_le_iff.2 fun x => ?_
  have dB : (0 : ℤ) < ρ.dB := by exact_mod_cast dB_pos h
  have BA : ρ.dB ∣ ρ.dA := Dvd.intro _ (dB_mul h)
  have BQ : (ρ.dB : ℤ) ∣ 8380416 := by exact_mod_cast (BA.trans (Dvd.intro _ (dA_mul hL))).trans (by norm_num : 523776 ∣ 8380416)
  have short (l) : |r l x| ≤ (8380416 : ℕ) := size_le_iff_abs.1 (Nat.le_of_lt_succ (lie l).1) x
  have fine := fineAt_sum I r x (if hx : x ∈ I.1 then wrap x hx else by
    have z (l) : r l x = 0 := by simpa [hx] using ((lie l).2 x).2
    simp only [z, zero_add, Int.ediv_eq_zero_of_lt (show (0 : ℤ) ≤ ρ.dB / 2 by omega) (show (ρ.dB / 2 : ℤ) < ρ.dB by omega), sum_const_zero]
    exact_mod_cast ρ.L''.pos)
  have point (l) : (ρ.dA * (index (image A (y l)) x : ZMod (16 * ρ.L)).val : ℤ) = (image A (y l) x).val := by
    have := val_point hL (index (image A (y l))) x
    rw [point_index hL fun x => ((lie l).2 x).1] at this
    exact_mod_cast this.symm
  have one (l) : ∃ w v : ℤ, ((image A (y l) x).val + ρ.dB * if x ∈ I.1 then (r l x + ρ.dB / 2) / ρ.dB else 0 : ℤ) =
      (image A (y l) x + r l x).val + 8380416 * w + v ∧ (-1 ≤ v ∧ v ≤ 2) ∧ ((image A (y l) x + r l x).val : ℤ) < 8380416 := by
    obtain ⟨⟨c0, c1⟩, f⟩ := (lie l).2 x
    split_ifs at f ⊢ with hx
    · have f1 : ((image A (y l) x + r l x).val : ℤ) < 8380416 := by exact_mod_cast f.2
      obtain ⟨w, v, e, b⟩ := one_step dB BQ (by exact_mod_cast BA.trans c0) (by exact_mod_cast f.1) (Int.natCast_nonneg _) (by exact_mod_cast c1) f1
        ((short l).trans_lt (by norm_num)) (val_add_int _ _)
      exact ⟨w, v, e, b, f1⟩
    · rw [f, Int.cast_zero, add_zero (image A (y l) x)]
      exact ⟨0, 0, by ring, by omega, by exact_mod_cast c1⟩
  choose w v e1 b1 b2 using one
  obtain ⟨n, hn⟩ := step_sum hL univ fun l => index (image A (y l)) x
  set F : ℤ := ∑ l, ((image A (y l) x + r l x).val : ℤ) with hF
  have total : lifted A e I k s x = F + ∑ l, v l + moved A e x + 8380416 * (n + ∑ l, w l) := by
    have := sum_congr (s₁ := univ) rfl fun l _ => e1 l
    rw [lifted, hk, hs, fine, Finset.sum_apply, hn]
    simp only [point, sum_add_distrib, ← mul_sum, sum_ite_irrel, sum_const_zero] at this ⊢
    linear_combination this
  have F0 : 0 ≤ F := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have F1 : F ≤ ρ.T * 8380415 := (sum_le_sum (g := fun _ => 8380415) fun l _ => by have := b2 l; omega).trans_eq
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
  have v0 : -(ρ.T : ℤ) ≤ ∑ l, v l := le_trans (by simp) (sum_le_sum fun l _ => (b1 l).1)
  have v1 : ∑ l, v l ≤ ρ.T * 2 := (sum_le_sum fun l _ => (b1 l).2).trans_eq (by simp)
  have o1 : moved A e x < 8380417 := ZMod.val_lt _
  have few : ρ.T < 4190208 := few
  refine size_le_of_int (e := ∑ l, v l + (F + ∑ l, v l + moved A e x) / 8380416) ?_ (by omega)
  have img : (A.app (modq (ρ.offset e)) + ∑ l, image A ((y l).1, (y l).2 + r l)) x = ((moved A e x + F : ℤ) : Fq) := by
    simp only [hF, moved, Common.image, modq_add, Pi.add_apply, Finset.sum_apply, modq, Int.cast_add, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val, add_assoc]
  rw [Pi.sub_apply, img, total, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  show (8380417 : ℤ) ∣ _
  omega
end RimeCapped.Wit
