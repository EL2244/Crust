import ExactTest.Instances

/-! The issued label in the ring given the view, and the page's instance. -/
namespace ExactLinearTest
open Finset Matrix
open scoped Classical
example : theta 4 3 = 13/4 ∧ theta 101 32 = 801 ∧ mass 5 64 2 = 4/(3*39^2) := by
  unfold theta mass; norm_num
/-- issued_label in the ring, given the view (β, h). -/
theorem issued_view_ring {p q k m : ℕ} [Fact (1 < q)] {ι : Type*} [Fintype ι] [Fact p.Prime] (P : Par p k m)
    (h5 : 5 * p < q) (s : ℕ) (hs : 0 < s) [Fintype (Rk (ZMod q) (k * (s + 1)))]
    (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k) (b2 : β.2 ∈ rngs p q k) (h : Pair (ZMod p) m)
    (h' : Pair ℤ m) (hH : InH p h') (hne : red (ZMod p) h' ≠ h)
    (r w : ι → Rk (ZMod q) (k * (s + 1))) (Lv : Rk (ZMod q) k) (c0 : Fin k → ℝ) (side R : ℝ) :
    cond (fun y : Rk (ZMod q) (k * (s + 1)) × Rk (ZMod q) (k * (s + 1)) =>
          Passes (CubeBall c0 side R) (coef P.k_pos (Lv - br s P.k_pos y.2
            - br s P.k_pos (hR s k (red (ZMod q) h') * y.1) - br s P.k_pos (r ⬝ᵥ w))))
      (fun y => View β h (om s P.k_pos y))
      ≤ (pts (CubeBall c0 (side + 2 * theta p k) R)).ncard * mass p q k := by
  refine le_trans (le_of_eq ?_) (issued_label P h5 β b1 b2 h h' hH hne
    (coef P.k_pos (Lv - br s P.k_pos (r ⬝ᵥ w))) c0 side R)
  rw [← cond_comp (om (A := ZMod q) s P.k_pos) (om_surj (A := ZMod q) s hs P.k_pos)]
  congr 1
  funext y
  rw [coef_x0]
/-- At the page's instance (ν = 2048, form (a)), no function of the view passes with another tag more often than 2^-144. -/
theorem issued_instance {ι : Type*} [Fintype ι] [Fintype (Rk (ZMod (2 ^ 27)) (32 * (63 + 1)))] (w : ι → Rk (ZMod (2 ^ 27)) (32 * (63 + 1)))
    (adv : Pair ℤ 32 × Pair (ZMod 101) 16 →
      Pair ℤ 16 × (ι → Rk (ZMod (2 ^ 27)) (32 * (63 + 1))) × Rk (ZMod (2 ^ 27)) 32 × (Fin 32 → ℝ)) :
    cond (fun y : Rk (ZMod (2 ^ 27)) (32 * (63 + 1)) × Rk (ZMod (2 ^ 27)) (32 * (63 + 1)) =>
        ∃ ω h h' r Lv c0, ω = om 63 par_101_32.k_pos y ∧ h = hOf 16 (gam 101 ω) (zed 101 ω) ∧
          (h', r, Lv, c0) = adv (bet 101 ω, h) ∧ InH 101 h' ∧ red (ZMod 101) h' ≠ h ∧
          Passes (CubeBall c0 1854868 (1066556 + 924166)) (coef par_101_32.k_pos (Lv - br 63 par_101_32.k_pos y.2
            - br 63 par_101_32.k_pos (hR 63 32 (red (ZMod (2 ^ 27)) h') * y.1) - br 63 par_101_32.k_pos (r ⬝ᵥ w))))
      (fun y => Ok 101 16 (om 63 par_101_32.k_pos y)) < 1 / 2 ^ 144 :=
  let ⟨N, a, b⟩ := ring_instance.1
  (issued_label_ring par_101_32 (by norm_num) 63 (by norm_num) _ _ N a w adv).trans_lt b
/-- aimed_complete applies to the values of joint, with the page's bounds and set. -/
example : True := by
  obtain ⟨a0, a1, h', ω, hω, ok, hH, he, o0, o1, oe, v⟩ := joint (q := 2 ^ 27) par_101_32 (by norm_num) 63 (by norm_num)
  have up : ∀ ρ : ℝ, 1 ≤ ρ → OpLe 63 par_101_32.k_pos (fun _ : Unit => 1) ρ := fun ρ h =>
    ⟨by linarith, fun y => (oe.2 y).trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))⟩
  have := aimed_complete 63 par_101_32.k_pos (1 : Matrix Unit Unit _) a0 a1 _ _ _ _ (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) 1 1 h' _ par_101_32.two_mul (fun _ => 262188) ω rfl rfl rfl hω ok hH he rfl rfl (o0.trans (by norm_num))
    ⟨by norm_num, fun h => (o1.2 h).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩
    (up _ (by norm_num)) (up _ (by norm_num)) (up _ (by norm_num)) (v.trans (Real.one_le_sqrt.2 (by norm_num))) (v.trans (by norm_num))
    (fun _ => by norm_num) admitted_instance.1 0 admitted_instance.2
  trivial
end ExactLinearTest
