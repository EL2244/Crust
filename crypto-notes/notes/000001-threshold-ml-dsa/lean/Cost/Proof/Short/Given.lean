import Cost.Proof.Short.Split
import ShortLived.Proof.Spectrum
import ShortLived.Proof.Joint
/-! # The share given the hints, and the conditions of the split -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Gauss ShortLived Finset
open scoped ENNReal
variable {n m : ℕ}

/-! ## Conditions -/
theorem lam_nonneg {s y a B : ℝ} (hs : 0 < s) (hy : 2 < y) (hB : 0 ≤ B) (ha : 0 < a) (hp : a ≤ Widths.post B s y)
    {cs : Fin n → Fin 256 → ℤ} (hU : Under B cs) (i : Fin (m * 256)) : 0 ≤ lam s y a cs i := by
  have g := hU i.modNat
  have g0 := specSum_nonneg cs i.modNat
  have c0 : 0 < Widths.cont y := by unfold Widths.cont; nlinarith
  have p0 := prec_pos (m := m) hs.ne' (by linarith : y ≠ 0) cs i
  have hp2 : a ^ 2 ≤ (1 / s ^ 2 + B / Widths.cont y)⁻¹ := by
    have := pow_le_pow_left₀ ha.le hp 2
    rwa [Widths.post, Real.sq_sqrt (by positivity)] at this
  have le : prec s y cs i ≤ 1 / s ^ 2 + B / Widths.cont y := by
    unfold prec
    have : specSum cs i.modNat / y ^ 2 ≤ B / Widths.cont y := by
      unfold Widths.cont
      exact div_le_div₀ hB g (by nlinarith) (by nlinarith)
    linarith
  unfold lam
  have : (1 / s ^ 2 + B / Widths.cont y)⁻¹ ≤ 1 / prec s y cs i := by
    rw [one_div (prec s y cs i)]; exact inv_anti₀ p0 le
  linarith
theorem wOf_ge {s y a : ℝ} (hs : 0 < s) (hs' : s ≤ 128) (hy : y ≠ 0) (ha : 7.5 ≤ a) {cs : Fin n → Fin 256 → ℤ}
    (hl : ∀ i : Fin (m * 256), 0 ≤ lam s y a cs i) (i : Fin (m * 256)) : 3 ≤ wOf a (noiseC s y a cs i) := by
  have a0 : a ≠ 0 := by linarith
  have g0 := specSum_nonneg cs i.modNat
  have l1 : lam s y a cs i ≤ s ^ 2 := by
    unfold lam
    have : 1 / s ^ 2 ≤ prec s y cs i := by
      unfold prec
      have : 0 ≤ specSum cs i.modNat / y ^ 2 := by positivity
      linarith
    have : 1 / prec s y cs i ≤ s ^ 2 := by
      rw [div_le_iff₀ (prec_pos hs.ne' hy cs i)]; rw [div_le_iff₀ (by positivity)] at this; linarith
    nlinarith
  have q : qOf a (noiseC s y a cs i) ≤ 1 / 9 := by
    unfold qOf noiseC
    rw [div_pow, Real.sq_sqrt (hl i)]
    have : s ^ 2 ≤ 16384 := by nlinarith
    have ha2 : 56.25 ≤ a ^ 2 := by nlinarith
    rw [div_div]
    have : lam s y a cs i / (64 ^ 2 * a ^ 2) ≤ 16384 / (4096 * 56.25) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    norm_num at this ⊢; linarith
  unfold wOf
  have qp := qOf_pos a0 (noiseC s y a cs i)
  rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.2 qp), Real.sqrt_le_left (by norm_num)]
  · norm_num at q ⊢; linarith

/-! ## The share given the hints -/
/-- The hints given the share. -/
def hintsGiven (W : Widths) (cs : Fin n → Fin 256 → ℤ) (s : Pair) : PMF (Fin n → Pair) :=
  (each n fun _ => gauss₂ W.y1 W.y2).map fun ys k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2)
/-- The posterior of the pair. -/
def postPair (W : Widths) (cs : Fin n → Fin 256 → ℤ) (h : Fin n → Pair) : PMF Pair := do
  pure (← postPart W.s1 W.y1 cs (Hints.first h), ← postPart W.s2 W.y2 cs (Hints.second h))
theorem realHints_bind (W : Widths) (cs : Fin n → Fin 256 → ℤ) :
    Hints.realHints W cs = (gauss₂ W.s1 W.s2).bind fun s => (hintsGiven W cs s).map (s, ·) := by
  show (gauss₂ W.s1 W.s2).bind (fun s => (each n fun _ => gauss₂ W.y1 W.y2).bind fun ys =>
    PMF.pure (s, fun k => (scale (cs k) s.1 + (ys k).1, scale (cs k) s.2 + (ys k).2))) = _
  congr 1; funext s
  rw [hintsGiven, PMF.map_comp]; rfl
theorem gauss₂_pos {s1 s2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (x : Pair) : gauss₂ s1 s2 x ≠ 0 := by
  rw [gauss₂_apply]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (gauss_pos h1 0 _).ne') (prod_ne_zero_iff.2 fun i _ => (gauss_pos h2 0 _).ne')
theorem hintsGiven_apply (W : Widths) (h1 : W.s1 ≠ 0) (h2 : W.s2 ≠ 0) (cs : Fin n → Fin 256 → ℤ) (s : Pair) (h : Fin n → Pair) :
    hintsGiven W cs s h = Hints.real W.y1 cs s.1 (Hints.first h) * Hints.real W.y2 cs s.2 (Hints.second h) := by
  have e := Hints.realHints_apply W cs (s, h)
  rw [realHints_bind, PMF.bind_apply, tsum_eq_single s, PMF.map_apply, tsum_eq_single h, if_pos rfl] at e
  · exact (ENNReal.mul_right_inj (gauss₂_pos h1 h2 s) (PMF.apply_ne_top _ _)).1 e
  · intro h' hh; rw [if_neg fun e => hh (congrArg Prod.snd e).symm]
  · intro s' hs
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun a => ?_)
    split_ifs with e
    · exact absurd (congrArg Prod.fst e).symm hs
    · rfl
theorem seen_eq (W : Widths) (cs : Fin n → Fin 256 → ℤ) :
    (Hints.realHints W cs).map Prod.snd = (gauss₂ W.s1 W.s2).bind (hintsGiven W cs) := by
  rw [realHints_bind, PMF.map_bind]
  congr 1; funext s; rw [PMF.map_comp]; exact PMF.map_id _
/-- **The posterior.** -/
theorem real_mean (W : Widths) (h1 : W.s1 ≠ 0) (h2 : W.s2 ≠ 0) (y1 : W.y1 ≠ 0) (y2 : W.y2 ≠ 0) (cs : Fin n → Fin 256 → ℤ)
    (φ : Pair × (Fin n → Pair) → ℝ≥0∞) :
    mean (Hints.realHints W cs) φ = mean ((Hints.realHints W cs).map Prod.snd) fun h => mean (postPair W cs h) fun s => φ (s, h) := by
  rw [seen_eq]
  have e : mean (Hints.realHints W cs) φ = mean (gauss₂ W.s1 W.s2) fun s => mean (hintsGiven W cs s) fun h => φ (s, h) := by
    rw [realHints_bind]
    show mean ((gauss₂ W.s1 W.s2) >>= fun s => (hintsGiven W cs s).map (s, ·)) φ = _
    rw [mean_bind']; simp only [mean_map]
  rw [e]
  refine Common.Ladder.resample _ _ _ (fun s h => ?_) fun s h => φ (s, h)
  obtain ⟨g1, g10, e1⟩ := part_mass (m := 5) h1 y1 cs (Hints.first h)
  obtain ⟨g2, g20, e2⟩ := part_mass (m := 6) h2 y2 cs (Hints.second h)
  have pos : ∀ {k : ℕ} (s y : ℝ) (z : Fin n × Fin (k * 256) → ℤ), tsum (wpost s y cs z) ≠ 0 := fun s y z h0 =>
    wpost_pos (s := s) (y := y) (cs := cs) (z := z) 0 (ENNReal.tsum_eq_zero.1 h0 0)
  obtain ⟨t1, t2, ew⟩ := Common.Ladder.Hinting.weights (χ := gauss₂ W.s1 W.s2) (f := hintsGiven W cs) (y := h)
    (w₁ := wpost W.s1 W.y1 cs (Hints.first h)) (w₂ := wpost W.s2 W.y2 cs (Hints.second h)) (mul_ne_zero g10 g20)
    (pos _ _ _) (pos _ _ _) fun s => by
      rw [hintsGiven_apply W h1 h2, gauss₂_apply, mul_mul_mul_comm, e1, e2]; ring
  rw [ew s, postPair, Common.Ladder.both_apply, postPart, postPart, normW_apply (pos _ _ _) t1, normW_apply (pos _ _ _) t2]
end Cost.Short
