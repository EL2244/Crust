import Cost.Proof.Short.Tables
/-! # The reductions' hints are near real hints -/
noncomputable section
namespace Cost.Short
open Classical Common ShortLived Finset
open scoped ENNReal
variable {n : ℕ}

theorem realHints_snd (W : Widths) (cs : Fin n → Fin 256 → ℤ) : (ShortLived.Hints.realHints W cs).map Prod.snd =
    (indep₂ (fun _ => gauss W.s1) fun _ => gauss W.s2).bind fun s => (each n fun _ => indep₂ (fun _ => gauss W.y1) fun _ => gauss W.y2).bind
      fun ys => PMF.pure fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2) := by
  show PMF.map Prod.snd ((gauss₂ W.s1 W.s2).bind fun s => (each n fun _ => gauss₂ W.y1 W.y2).bind fun ys =>
    PMF.pure (s, fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2))) = _
  rw [PMF.map_bind]
  congr 1; funext s
  rw [PMF.map_bind]
  congr 1; funext ys
  rw [PMF.pure_map]
theorem hintLaw_eq (W : Widths) (cs : Fin n → Fin 256 → ℤ) : hintLaw W cs =
    (indep₂ (fun _ => narrow W.s1) fun _ => narrow W.s2).bind fun s => (each n fun _ => indep₂ (fun _ => wide W.y1) fun _ => wide W.y2).bind
      fun ys => PMF.pure fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2) := rfl
theorem narrow_near {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 128) : statDist (gauss s) (narrow s) ≤ 1 / 2 ^ 231 :=
  tab_gauss h0 (by simp) (by push_cast; linarith) (by norm_num)
theorem hintsNear : HintsNear := fun W B n cs R => by
  obtain ⟨⟨s1, s1', s2, s2'⟩, ⟨y1, y1', y2, y2'⟩, -, ⟨-, -, hn⟩⟩ := R
  refine excess_le_ofReal ?_
  rw [realHints_snd, hintLaw_eq]
  refine (statDist_bind_le_add _ _ fun s _ => (statDist_bind_left _ _ _)).trans ?_
  have a := statDist_indep₂ (fun _ => gauss W.s1) (fun _ => narrow W.s1) (fun _ => gauss W.s2) (fun _ => narrow W.s2)
  have b := statDist_each n (fun _ => indep₂ (fun _ => gauss W.y1) fun _ => gauss W.y2) fun _ => indep₂ (fun _ => wide W.y1) fun _ => wide W.y2
  have c : ∀ _ : Fin n, statDist (indep₂ (fun _ => gauss W.y1) fun _ => gauss W.y2) (indep₂ (fun _ => wide W.y1) fun _ => wide W.y2) ≤
      2816 / 2 ^ 229 := fun _ => by
    refine (statDist_indep₂ ..).trans ?_
    have := wide_near y1 y1'; have := wide_near y2 y2'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; nlinarith
  have a' : ∑ _i : Fin (5 * 256), statDist (gauss W.s1) (narrow W.s1) + ∑ _i : Fin (6 * 256), statDist (gauss W.s2) (narrow W.s2) ≤
      2816 / 2 ^ 231 := by
    have := narrow_near s1 s1'; have := narrow_near s2 s2'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; nlinarith
  have b' := b.trans (sum_le_sum fun i _ => c i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b'
  have hn' : (n : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hn
  have : (2 ^ 13 : ℝ) * (2816 / 2 ^ 229) + 2816 / 2 ^ 231 ≤ 1 / 2 ^ 203 := by norm_num
  have : (n : ℝ) * (2816 / 2 ^ 229) ≤ 2 ^ 13 * (2816 / 2 ^ 229) := by gcongr
  linarith
end Cost.Short
