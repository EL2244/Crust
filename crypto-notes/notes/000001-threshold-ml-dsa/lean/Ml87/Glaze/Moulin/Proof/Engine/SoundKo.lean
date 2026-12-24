import Ml87.Glaze.Moulin.Proof.Engine.SoundRead
-- A copy of `Moulin.Proof.Engine.SoundKo`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Sound
open Classical Finset
variable {G : Setup}
attribute [local irreducible] size lenSq co cen rounded

theorem size_mul_le_half (a b : O) : 2 * (size (a * b) : ℤ) ≤ lenSq a + lenSq b := by
  have h := size_mul_sq_le a b
  have ha := lenSq_nonneg a; have hb := lenSq_nonneg b
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  nlinarith [sq_nonneg (lenSq a - lenSq b)]
theorem four_le {D : Scene G} {V : Field G → O} {w : Part G → O} (hs : Short D V w) (r : Fin 1) :
    lenSq (cen QK (w .sk)) + lenSq (cen QK (w .uk)) + lenSq (cen QK (full D V w (.e0 r))) +
      lenSq (cen QK (full D V w (.e1 r))) ≤ 1801439850948198 := by
  have h := sum_le_subtype (D.Has (1 : Fin 3).val) univ ![Slot.sk, .uk, .e0 r, .e1 r]
    (fun a _ b _ h => by fin_cases a <;> fin_cases b <;> first | rfl | cases h)
    (fun k _ => by fin_cases k <;> rfl) (fun t => lenSq (cen QK (full D V w t))) fun _ => lenSq_nonneg _
  have h3 := hs 1
  rw [fullLen, len2_eq, modOf, Matrix.cons_val_one, Matrix.cons_val_zero, show theta 1 = 5 * 2 ^ 39 from rfl] at h3
  rw [Fin.sum_univ_four] at h
  change lenSq (cen QK (full D V w .sk)) + lenSq (cen QK (full D V w .uk)) + lenSq (cen QK (full D V w (.e0 r))) +
    lenSq (cen QK (full D V w (.e1 r))) ≤ _ at h
  rw [show full D V w .sk = w .sk from zero_add _, show full D V w .uk = w .uk from zero_add _] at h
  omega
theorem squaresHold : Squares := fun G D j V w γ z lk fit first opens cl hs t14 r => by
  have gap := cl.opening.gap
  obtain ⟨hz, e, he, ce⟩ := cl.ko r
  obtain ⟨hΩ, hm⟩ := t14 r
  have hT := fit.card
  have h4 := four_le hs r
  have cs := cong_cen QK (w .sk); have cu := cong_cen QK (w .uk)
  have c0 := cong_cen QK (full D V w (.e0 r)); have c1 := cong_cen QK (full D V w (.e1 r))
  have ck := cong_cen QK (D.V (.line (.ko r)))
  have whole := key_whole opens cl.opening hs
  set s := cen QK (w .sk); set u := cen QK (w .uk)
  set e0 := cen QK (full D V w (.e0 r)); set e1 := cen QK (full D V w (.e1 r))
  set rm := cen QK (D.V (.line (.ko r))) - Γ • D.Ω r with hrm
  have zs : Cong QK (z .sk) (γ * s) := ((opens γ z cl.opening .sk trivial).of_dvd QK_dvd_Q).symm.trans ((Cong.refl _ γ).mul cs.symm)
  have zu : Cong QK (z .uk) (γ * u) := ((opens γ z cl.opening .uk trivial).of_dvd QK_dvd_Q).symm.trans ((Cong.refl _ γ).mul cu.symm)
  have ka : Cong QK (D.V (.ka r)) (D.s.ka r * s + e0) := by
    rw [(first (.ka r) rfl).1]
    refine Cong.trans (cong_of_eq ?_) (((Cong.refl QK (D.s.ka r)).mul cs.symm).add c0.symm)
    rw [show full D V w (.e0 r) = V (.ka r) + -(D.s.ka r * w .sk) from rfl]; ring
  have kb : Cong QK (D.V (.kb r)) (Γ • s - D.s.ka r * u + e1) := by
    rw [(first (.kb r) rfl).1]
    refine Cong.trans (cong_of_eq ?_)
      (((cs.symm.smul Γ).sub ((Cong.refl QK (D.s.ka r)).mul cu.symm)).add c1.symm)
    rw [show full D V w (.e1 r) = V (.kb r) + -(Γ • w .sk - D.s.ka r * w .uk) from rfl]
    exact (add_add_neg_cancel'_right _ _).symm
  have ko : Cong QK (D.V (.line (.ko r))) (Γ • D.Ω r + rm) := by rw [hrm, add_sub_cancel]; exact ck.symm
  have key : Cong QK (Γ • (γ * (D.Ω r - s * s) - z (.lk r))) (e + γ * (e1 * s + e0 * u - rm)) := by
    have h := ce.trans (((Cong.refl QK γ).mul ko).sub (((kb.mul zs).add (ka.mul zu)).add (Cong.refl QK (Γ • z (.lk r)))))
    refine Cong.trans (cong_of_eq ?_) (h.symm.add (Cong.refl _ _))
    generalize Γ = g
    simp only [zsmul_eq_mul]; ring
  have n0 := lenSq_nonneg s; have n1 := lenSq_nonneg u; have n2 := lenSq_nonneg e0; have n3 := lenSq_nonneg e1
  have p0 := size_mul_le_half s s
  have p1 := size_mul_le_half e1 s; have p2 := size_mul_le_half e0 u
  have a1 := size_sub (γ * (D.Ω r - s * s)) (z (.lk r))
  have a2 := gap.size_mul (D.Ω r - s * s)
  have a3 := size_sub (D.Ω r) (s * s)
  have b1 := size_add e (γ * (e1 * s + e0 * u - rm))
  have b2 := gap.size_mul (e1 * s + e0 * u - rm)
  have b3 := size_sub (e1 * s + e0 * u) rm
  have b4 := size_add (e1 * s) (e0 * u)
  have hQ : QK = 332306992176069979303384187567148881 := by norm_num
  have zero := zero_of_gap (b := 522417556774977536) (N := QK) (by rw [show Γ = (522417556774977536 : ℕ) by norm_num] at key; exact key)
    (by omega) (by omega)
  have hl : Cong Q (γ * lk r) (γ * (D.Ω r - s * s)) := (cl.lk_eq r).trans (cong_of_eq (sub_eq_zero.1 zero).symm)
  exact (gap.cancel dvd_rfl hl).trans ((Cong.refl _ _).sub (whole.mul whole))
end Moulin.Engine.Sound
