import Graupel.Proof.MixedSets
open Compressed
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Graupel.Proof.Mixed
open Common.Walk
open Common.Walk.LinkRun (weight_nonneg weight_zero total_lin total_none win_false block_all atMost_of_put)
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] {f : C → V → T} {γ : ℝ} {c d n : ℕ}

def root (c d n γ : ℝ) : ℝ := 6.5 * √(d * c * (c + n) * γ) + 1.75 * √(n * (c + n) * γ)
theorem fit_all {t : Run B C V} {Ψ : St B C V} {pt m} (h : t.Fit pt Ψ c d n m) : t.Fit (fun _ => true) Ψ c d n n := by
  induction t generalizing Ψ c d n m with
  | stop => trivial
  | call j next ih => exact h.imp id fun h => ⟨h.1, h.1, fun v => ih v (h.2.2 v)⟩
  | step r k i g next ih => exact h.imp id fun h => ⟨h.1, h.2.1, fun o => ih o (h.2.2 o)⟩
theorem no_twin {p p' : C → Prop} : ¬ Twin f p p' fun _ => none := fun ⟨_, h, _⟩ => by simp [entries] at h
theorem left_nonneg (Rc j) (Ψ : St B C V) : 0 ≤ leftBoth f Rc j Ψ ∧ 0 ≤ leftOne f Rc j Ψ := ⟨weight_nonneg .., weight_nonneg ..⟩
theorem total_cost (t : Run B C V) (Ψ : St B C V) (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => true) Ψ c d n n) {ε w : ℝ}
    (hε : 0 ≤ ε) {φ} (h0 : ∀ Rc j Ψ, 0 ≤ φ Rc j Ψ) (h : √(t.total φ Ψ fun _ => none) ≤ w * √(nrm Ψ)) :
    t.total (fun Rc j Ψ => ε * nrm Ψ + 2 * √ε * √(φ Rc j Ψ * nrm Ψ)) Ψ (fun _ => none) ≤ (n * ε + 2 * w * √(n * ε)) * nrm Ψ := by
  obtain ⟨m1, m2⟩ := total_marked t Ψ (fun _ => none) hs hc φ h0
  simp only [if_true] at m1 m2
  have N0 := nrm_nonneg Ψ
  rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_mul (by positivity)] at m2
  have y := m2.trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [total_lin, Real.sqrt_mul (by positivity)]
  calc _ ≤ ε * (n * nrm Ψ) + 2 * √ε * (w * √(nrm Ψ) * (√n * √(nrm Ψ))) := by gcongr
    _ = (n * ε) * nrm Ψ + 2 * w * (√n * √ε) * (√(nrm Ψ) * √(nrm Ψ)) := by ring
    _ = _ := by rw [Real.mul_self_sqrt N0]; ring
theorem mixed_run (t : Run B C V) (ψ : B → ℂ) (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1) (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => true) (start ψ) c d n n) :
    t.chance ψ (Any f) ≤ root c d n γ ^ 2 := by
  have ε0 : (0 : ℝ) ≤ (c + n) * γ := by positivity
  have plan {F : DB C V → Prop} {p p' : DB C V → C → Prop} {cost yield : DB C V → C → St B C V → ℝ}
      (signs : ∀ Rc j Ψ, 0 ≤ cost Rc j Ψ ∧ 0 ≤ yield Rc j Ψ) (zero : ∀ Rc j, yield Rc j 0 = 0)
      (last : ∀ Rc D, F Rc → Rc.Within D → Twin f (p Rc) (p' Rc) D)
      (call : ∀ (Rc : DB C V) j (Ψ : St B C V), Rc j = none → Rc.AtMost n → Agrees Rc Ψ → Thin Rc c Ψ →
        ∑ v, pot (ind (Twin f (p (Rc.put j v)) (p' (Rc.put j v)))) (Rc.put j v) (cut j v Ψ) + yield Rc j Ψ ≤
          pot (ind (Twin f (p Rc) (p' Rc))) Rc Ψ + cost Rc j Ψ) := walk (F := F) (A := fun Rc => Twin f (p Rc) (p' Rc))
    (G := √(2 * (c + n : ℕ) * γ)) (lam := 0) ⟨⟨Real.sqrt_nonneg _, le_rfl, signs, zero⟩, no_twin, last,
      fun Rc _ => (block_all Rc).symm ▸ rate_twin hf hγ _, fun Rc j Ψ hj hR hA hT _ => by
        simpa using Real.sqrt_le_sqrt (call Rc j Ψ hj (atMost_of_put (hR (Classical.arbitrary V)).1) hA hT)⟩ t ψ hs hc
  have cross (w N : ℝ) : 2 * √((c + n) * γ * w * N) = 2 * √((c + n) * γ) * √(w * N) := by rw [mul_assoc _ w, Real.sqrt_mul ε0, mul_assoc]
  have pos (w) (Ψ : St B C V) : 0 ≤ (c + n) * γ * nrm Ψ + 2 * √((c + n) * γ) * √w := by have := nrm_nonneg Ψ; positivity
  have w1 := plan (F := fun _ => False) (p := fun Rc => (Rc · = none)) (p' := fun Rc => (Rc · = none)) (cost := fun _ _ _ => 0)
    (yield := leftBoth f) (fun _ _ _ => ⟨le_rfl, weight_nonneg ..⟩) (fun _ _ => weight_zero _) nofun
    fun Rc j Ψ hj _ hA hT => (call_both hj hA hT).trans_eq (add_zero _).symm
  have w2 := plan (F := fun _ => False) (p := fun Rc => (Rc · = none)) (p' := fun _ _ => True) (yield := leftOne f)
    (fun Rc j Ψ => ⟨pos (leftBoth f Rc j Ψ * nrm Ψ) Ψ, weight_nonneg ..⟩) (fun _ _ => weight_zero _) nofun
    fun Rc j Ψ hj hR hA hT => cross .. ▸ call_one hf hγ hj hA hT hR
  have w3 := plan (F := Any f) (p := fun _ _ => True) (p' := fun _ _ => True) (yield := fun _ _ _ => 0)
    (fun Rc j Ψ => ⟨pos ((leftBoth f Rc j Ψ + leftOne f Rc j Ψ) * nrm Ψ) Ψ, le_rfl⟩) (fun _ _ => rfl)
    (fun _ _ h w => h.mono w (fun _ => id) fun _ => id)
    fun Rc j Ψ hj hR hA hT => (add_zero _).trans_le (cross .. ▸ call_any hf hγ hj hA hT hR)
  have ea : 2 * √(2 * (c + n : ℕ) * γ) * √(d * c) ≤ 2.83 * √(d * c * (c + n) * γ) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity), show 2 * ((c + n : ℕ) : ℝ) * γ * (d * c) = 2 * (d * c * (c + n) * γ) by push_cast; ring,
      Real.sqrt_mul zero_le_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_le_iff.2 (show (0 : ℝ) ≤ 1.415 ∧ 2 ≤ 1.415 ^ 2 by norm_num)]) (Real.sqrt_nonneg _)
  have a0 : 0 ≤ 2 * √(2 * (c + n : ℕ) * γ) * √(d * c) := by positivity
  simp only [mul_zero, add_zero, win_false, total_none, zero_add, Real.sqrt_zero] at w1 w2 w3
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hN : nrm (start ψ : St B C V) ≤ Fintype.card (C → V) := by
    simp only [nrm, start, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
    exact mul_le_of_le_one_right hM.le hψ
  have N0 := nrm_nonneg (start ψ : St B C V)
  have x0 := Real.sqrt_nonneg (n * ((c + n) * γ)); have x2 := Real.sq_sqrt (show (0 : ℝ) ≤ n * ((c + n) * γ) by positivity)
  have under {y z : ℝ} (z0 : 0 ≤ z) {u : ℝ} (l : u ≤ y * nrm (start ψ : St B C V)) (k : y ≤ z ^ 2) : √u ≤ z * √(nrm (start ψ : St B C V)) :=
    Real.sqrt_le_iff.2 ⟨by positivity, l.trans (by rw [mul_pow, Real.sq_sqrt N0]; gcongr)⟩
  generalize 2 * √(2 * (c + n : ℕ) * γ) * √(d * c) = a at *
  have k2 := w2.trans (add_le_add_right (under (z := a + √(n * ((c + n) * γ))) (by positivity)
    (total_cost t _ hs hc ε0 (fun _ _ _ => weight_nonneg ..) w1) (by nlinarith)) _)
  have both : √(t.total (fun Rc j Ψ => leftBoth f Rc j Ψ + leftOne f Rc j Ψ) (start ψ) fun _ => none) ≤
      (2.24 * a + √(n * ((c + n) * γ))) * √(nrm (start ψ : St B C V)) := by
    have e := total_lin 1 1 (leftBoth f) (leftOne f) t (start ψ) fun _ => none
    simp only [one_mul] at e
    rw [← add_mul] at k2
    refine under (y := a ^ 2 + (a + (a + √(n * ((c + n) * γ)))) ^ 2) (by positivity) ?_ (by nlinarith)
    have b1 := (Real.sqrt_le_iff.1 w1).2; have b2 := (Real.sqrt_le_iff.1 k2).2
    rw [mul_pow, Real.sq_sqrt N0] at b1 b2
    rw [e, add_mul]; exact add_le_add b1 b2
  have k3 := w3.trans (add_le_add_right (under (z := 1.28 * a + 1.75 * √(n * ((c + n) * γ))) (by positivity)
    (total_cost t _ hs hc ε0 (fun Rc j Ψ => add_nonneg (left_nonneg Rc j Ψ).1 (left_nonneg Rc j Ψ).2) both) (by nlinarith)) _)
  rw [← add_mul] at k3
  have w := (Real.sqrt_le_iff.1 k3).2
  rw [mul_pow, Real.sq_sqrt N0] at w
  rw [Run.chance, div_le_iff₀ hM]
  refine w.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ 2) hN N0 (sq_nonneg _))
  rw [root, mul_assoc (n : ℝ)]
  linarith [Real.sqrt_nonneg (d * c * (c + n) * γ)]
end Graupel.Proof.Mixed
