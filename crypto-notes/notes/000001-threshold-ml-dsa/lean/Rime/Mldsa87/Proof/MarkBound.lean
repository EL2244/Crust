import Rime.Mldsa87.Proof.MarkPolySpec
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset

theorem cap_eq (s A η y : ℝ) : cap s A η y = 24.33 * level A * s ^ 2 * y + cap s A η 0 := by unfold cap; ring
theorem moved (hM : Moves) (hN : Numbers) {E : Type} [Fintype E] {v : (E → Bool) → ℝ} {s A η r : ℝ} {j : ℕ}
    (g : Grows v (8 * s ^ 2)) (hs : 0 < s) (h0 : 0 < A) (hA : A ≤ 1 / 2 ^ 43) (hj : j ∈ places A)
    (hr : |r - named s A j| ≤ η) (hη : 16 * s ^ 2 * η ≤ 1) :
    |rate v r - rate v (named s A j)| ≤ 48 * s ^ 2 * η * Real.exp ((level A + 3) / 3) := by
  obtain ⟨-, -, -, top, pos, -⟩ := hN s A hs h0 hA
  have s2 : 0 < s ^ 2 := by positivity
  have m := hM E v (8 * s ^ 2) (named s A j) (r - named s A j) g (by positivity) (by nlinarith)
  rw [add_sub_cancel, abs_of_pos (pos j hj).1] at m
  have e : Real.exp (8 * s ^ 2 * named s A j) ≤ Real.exp ((level A + 3) / 3) :=
    Real.exp_le_exp.2 (by nlinarith [(pos j hj).2])
  refine m.trans ?_
  have η0 : 0 ≤ η := (abs_nonneg _).trans hr
  calc _ ≤ 6 * (8 * s ^ 2) * η * Real.exp ((level A + 3) / 3) := by gcongr
    _ = _ := by ring
theorem nodes_near (hT : Ties) (hM : Moves) (hS : Slope) (hN : Numbers) {c s A η : ℝ} {r : ℕ → ℝ} (hc : c ≤ 8 * s ^ 2)
    (hs : 0 < s) (h0 : 0 < A) (hA : A ≤ 1 / 2 ^ 43) (hr : ∀ j ∈ places A, |r j - named s A j| ≤ η)
    (hη : 16 * s ^ 2 * η ≤ 1) : Nodes c (places A) r (signs s A) (cap s A η 0) := by
  intro E _ v₁ v₀ g₁ g₀ same
  replace g₁ := (hT E v₁).2.2.2 _ _ hc g₁
  replace g₀ := (hT E v₀).2.2.2 _ _ hc g₀
  obtain ⟨n0, r0, wide, -, -, t0, t1, err⟩ := hN s A hs h0 hA
  have exact := hS (8 * s ^ 2) (reach s A) (half A) n0 r0 wide E v₁ v₀ g₁ g₀ same
  set e := 48 * s ^ 2 * η * Real.exp ((level A + 3) / 3) with he
  have split : miss v₁ v₀ (places A) r (signs s A) = miss v₁ v₀ (places A) (named s A) (signs s A) -
      ∑ j ∈ places A, signs s A j * ((rate v₁ (r j) - rate v₁ (named s A j)) - (rate v₀ (r j) - rate v₀ (named s A j))) := by
    unfold miss
    rw [sub_sub _ (∑ j ∈ places A, _), ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun j _ => by ring)
  have each : |∑ j ∈ places A, signs s A j * ((rate v₁ (r j) - rate v₁ (named s A j)) -
      (rate v₀ (r j) - rate v₀ (named s A j)))| ≤ total s A * (2 * e) := by
    rw [total, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith [moved hM hN g₁ hs h0 hA hj (hr j hj) hη, moved hM hN g₀ hs h0 hA hj (hr j hj) hη]
  have e0 : 0 ≤ e := (abs_nonneg _).trans (moved hM hN g₁ hs h0 hA (j := 1) (mem_Ico.2 ⟨le_rfl, by omega⟩)
    (hr 1 (mem_Ico.2 ⟨le_rfl, by omega⟩)) hη)
  have := mul_le_mul_of_nonneg_right t1 (show 0 ≤ 2 * e by linarith)
  rw [split]
  refine (abs_sub _ _).trans ((add_le_add (exact.trans err) (each.trans this)).trans (le_of_eq ?_))
  rw [he, cap]; ring
theorem bound_of (hT : Ties) (hM : Moves) (hS : Slope) (hN : Numbers) : Bound := by
  intro c s A η r hc hs h0 hA hr hη
  have near := nodes_near hT hM hS hN hc hs h0 hA hr hη
  refine ⟨near, fun E _ v₁ v₀ g₁ g₀ same => ?_⟩
  intro x g
  obtain ⟨-, -, -, -, -, t0, t1, -⟩ := hN s A hs h0 hA
  have k0 : 0 ≤ 24.33 * level A * s ^ 2 := t0.le.trans t1
  have mono {y y' : ℝ} (h : y ≤ y') : cap s A η y ≤ cap s A η y' := by
    rw [cap_eq s A η y, cap_eq s A η y']; gcongr
  have first : x ≤ cap s A η |∑ j ∈ places A, signs s A j / total s A * g j| := by
    have m := near E v₁ v₀ g₁ g₀ same
    have e : slope v₁ - slope v₀ = total s A * (∑ j ∈ places A, signs s A j / total s A * g j) +
        miss v₁ v₀ (places A) r (signs s A) := by
      rw [miss, mul_sum, sum_congr rfl fun j _ => show total s A * (signs s A j / total s A * g j) = signs s A j * g j by
        field_simp]
      ring
    rw [cap_eq]
    refine (congrArg abs e).trans_le ((abs_add_le _ _).trans (add_le_add ?_ m))
    rw [abs_mul, abs_of_pos t0]
    exact mul_le_mul_of_nonneg_right t1 (abs_nonneg _)
  have second : x ≤ cap s A η (∑ j ∈ places A, |signs s A j| / total s A * |g j|) :=
    first.trans (mono ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
      rw [abs_mul, abs_div, abs_of_pos t0])))
  refine ⟨first, second, fun y hy => second.trans (mono ?_)⟩
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hy j hj) (by positivity)).trans (le_of_eq ?_)
  rw [← sum_mul, ← sum_div]
  exact (congrArg (· * y) (div_self t0.ne')).trans (one_mul y)
end Rime.Lemmas.OneRound.Mark
