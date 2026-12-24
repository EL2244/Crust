import MoulinMajority.Model.Bytes.MixedQueries
import MoulinMajority.Proof.MixCall
import MoulinMajority.Proof.MixRate
import MoulinMajority.Proof.MixWalk
open Common Compressed
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common.Walk
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B]

omit [Fintype C] [Fintype V] [Nonempty V] [Fintype B] in
theorem fit_true (t : Walk.Run B C V) : ∀ (Ψ : St B C V) c d n, t.Fit (fun _ => false) Ψ c d n 0 →
    t.Fit (fun _ => true) Ψ c d n n := by
  induction t with
  | stop => intros; trivial
  | call j next ih =>
    rintro Ψ c d n (h | ⟨h1, -, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by simp [h1], fun v => by simpa using ih v _ c d (n - 1) (by simpa using h3 v)⟩
  | step r k m f next ih =>
    rintro Ψ c d n (h | ⟨h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2, fun o => ih o _ _ _ n (h3 o)⟩
omit [Fintype C] [Nonempty V] [Fintype B] in
theorem total_scale (a : ℝ) (φ : DB C V → C → St B C V → ℝ) (t : Walk.Run B C V) (Ψ : St B C V) (Rc : DB C V) :
    t.total (fun Rc j Ψ => a * φ Rc j Ψ) Ψ Rc = a * t.total φ Ψ Rc := by
  induction t generalizing Ψ Rc with
  | stop => simp [Run.total]
  | call j next ih => simp only [Run.total, ih, mul_add, mul_sum, mul_ite, mul_zero]
  | step r k m f next ih => simp only [Run.total, ih, mul_sum]
theorem total_scaled (a : ℝ) (ha : 0 ≤ a) (t : Walk.Run B C V) (hs : t.Sound (fun _ => True)) :
    ∀ (Ψ : St B C V) (Rc : DB C V) c d n, t.Fit (fun _ => false) Ψ c d n 0 →
      t.total (fun _ _ Ψ => a * nrm Ψ) Ψ Rc ≤ a * n * nrm Ψ := by
  intro Ψ Rc c d n hf
  have k := total_weight (op := fun _ => True) (pt := fun _ => true) t hs Ψ Rc c d n n (fit_true t Ψ c d n hf)
  simp only [if_true] at k
  rw [total_scale a (fun _ _ Ψ => nrm Ψ), mul_assoc]
  exact mul_le_mul_of_nonneg_left k ha

theorem run_bound : RunBound := by
  intro B C V T _ _ _ _ t ψ f γ c d n hγ hf hψ hs hc
  have hcn : (0 : ℝ) ≤ (c + n) * γ := by positivity
  have P : PlanW (B := B) (C := C) (V := V) (fun _ => True) (fun _ => false) (Clash f) c n 0 (wt f)
      (4 * √(2 * ((c + n : ℕ) : ℝ) * γ)) 0 (fun _ _ Ψ => 6 * ((c + n) * γ) * nrm Ψ) (fun _ _ _ => 0) := by
    refine ⟨⟨by positivity, le_rfl, fun _ _ Ψ => ⟨mul_nonneg (by positivity) (nrm_nonneg Ψ), le_rfl⟩, fun _ _ => rfl⟩,
      wt_nonneg f, wt_start f, fun Rc D h _ => wt_last f h D, fun Rc _ => wt_rate f γ hγ hf _ Rc, ?_⟩
    intro Rc j Ψ hj hSv hA hT _
    have hRc : Rc.AtMost n := enc_put (Classical.arbitrary V) hj (hSv _).1
    have k := call_weight (wt f) (wt_nonneg f) Rc j Ψ hj c hA hT ((c + n) * γ) 2 hcn (by norm_num)
      fun E hEj hW hL => by
        have hen : Set.encard {x | E x ≠ none} ≤ (c + n : ℕ) := by
          have : {x | E x ≠ none} ⊆ {x | E x ≠ none ∧ Rc x = none} ∪ {x | Rc x ≠ none} := by
            intro x hx; by_cases h : Rc x = none
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr h
          refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
          push_cast
          exact add_le_add hL hRc
        have := card_entries_le hen
        have k := wt_cond f γ hγ hf Rc E j hj hEj hW (c + n) this
        push_cast at k
        exact k
    norm_num at k ⊢
    exact Real.sqrt_le_sqrt (by linarith)
  have W := walkW P t ψ hs hc
  rw [total_nil, add_zero, mul_zero, add_zero] at W
  have tc := total_scaled (6 * ((c + n) * γ)) (by positivity) t hs (start ψ) (fun _ => none) c d n hc
  set N := nrm (start ψ : St B C V) with hN
  have N0 : 0 ≤ N := nrm_nonneg _
  set R : ℝ := (8 * √(2 * d * c) + √(6 * n)) * √((c + n) * γ) with hR
  have a1 : √(2 * ((c + n : ℕ) : ℝ) * γ) * √((d : ℝ) * c) = √(2 * d * c) * √((c + n) * γ) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; push_cast; ring
  have a2 : √(6 * ((c + n) * γ) * n * N) = √(6 * n) * √((c + n) * γ) * √N := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  have a3 := Real.sqrt_le_sqrt tc
  rw [a2] at a3
  have hW : √(t.win (Clash f) (start ψ) fun _ => none) ≤ R * √N := by
    have e : 2 * (4 * √(2 * ((c + n : ℕ) : ℝ) * γ)) * √((d : ℝ) * c) = 8 * √(2 * d * c) * √((c + n) * γ) := by
      linear_combination 8 * a1
    rw [e] at W
    rw [hR]; nlinarith [W, a3]
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hn : N = Fintype.card (C → V) * ∑ b, ‖ψ b‖ ^ 2 := by
    simp [hN, nrm, start, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  have eP : R ^ 2 = price c d n γ := by
    rw [hR, mul_pow, Real.sq_sqrt (by positivity)]; rfl
  have hwin : t.win (Clash f) (start ψ) (fun _ => none) ≤ R ^ 2 * N := by
    by_cases h0 : t.win (Clash f) (start ψ) (fun _ => none) ≤ 0
    · exact h0.trans (mul_nonneg (sq_nonneg _) N0)
    · rw [not_le] at h0
      rw [← Real.sq_sqrt h0.le]
      calc √(t.win (Clash f) (start ψ) fun _ => none) ^ 2 ≤ (R * √N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hW 2
        _ = R ^ 2 * N := by rw [mul_pow, Real.sq_sqrt N0]
  show t.win (Clash f) (start ψ) (fun _ => none) / Fintype.card (C → V) ≤ price c d n γ
  rw [div_le_iff₀ hM, ← eP]
  refine hwin.trans ?_
  rw [hn]
  have : 0 ≤ R ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hψ (mul_nonneg this hM.le)]
end MoulinMajority.Mix
