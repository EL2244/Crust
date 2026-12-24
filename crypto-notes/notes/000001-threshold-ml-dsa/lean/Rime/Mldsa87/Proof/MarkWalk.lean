import Rime.Mldsa87.Proof.MarkWalkTree
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset Matrix Common Quantum Filter Topology
namespace Walk
variable {E : Type} [Fintype E] {S : Regs}

theorem rot_mul {α β : ℂ} (h : α ^ 2 + β ^ 2 = 1) : rot α β * rot α (-β) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [rot, mul_apply]
  · linear_combination h
  · ring
  · ring
  · linear_combination h
theorem runs (hC : Cell) {α β : ℂ} {ε : ℝ} (h : α ^ 2 + β ^ 2 = 1) (ha : ‖α‖ ^ 2 ≤ 1 + ε) (hb : ‖β‖ ^ 2 ≤ ε) :
    Runs ε (rot (star α) (star β)) (rot α β) := by
  have h' : star α ^ 2 + star β ^ 2 = 1 := by rw [← star_pow, ← star_pow, ← star_add, h, star_one]
  have t : (rot (star α) (star β))ᴴ = rot α (-β) := by
    ext i j
    cases i <;> cases j <;> simp [rot]
  refine ⟨(sq_nonneg _).trans hb, hC _ _ _ ha hb, hC _ _ _ (by rwa [norm_star]) (by rwa [norm_star]),
    ⟨_, hC _ _ _ ha (by rwa [norm_neg]), rot_mul h⟩,
    ⟨_, hC _ _ _ (by rwa [norm_star]) (by rwa [norm_neg, norm_star]), rot_mul h'⟩, ?_⟩
  have := rot_mul (α := α) (β := -β) (by rwa [neg_sq])
  rwa [neg_neg, ← t] at this
theorem eval_le (hC : Cell) (hL : Layer) (hQ : Quiet) (hR : Read) (hF : Leaf) (hS : Start) {t : _root_.Quantum.Tree S E (Marks E) Bool}
    {q d n : ℕ} (c : t.Caps (fun _ => true) (Law.Plain (fun _ => true) · 1) q d n) {ψ} (h : mass ψ = 1) (z : ℂ)
    {κ g s : ℝ} (hκ : 0 < κ) (hg : 0 < g) (h0 : 0 < s) (h1 : s + 2 * κ * √(d * q) + g ≤ 1 / 2) :
    ‖(poly (val (t.shadow ψ))).eval z‖ ≤ Real.exp (‖z‖ * (2 * √(d * q) / κ + n / g)) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (1 - z) two_pos
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  have r := runs hC (α := α) (β := β) (ε := ‖z‖) (by rw [hα, hβ]; ring)
    (by rw [← norm_pow, hα]; simpa using norm_sub_le 1 z) (by rw [← norm_pow, hβ])
  have key := walk hL hQ hR hF r hκ hg t c univ h0 h1 (blank ψ) (blank ψ)
  have one : size (univ : Finset E) s (blank ψ) = 1 := ((hS _ E 1 ψ).2 s).trans h
  rw [one, Real.sqrt_one, mul_one, mul_one] at key
  refine le_of_eq_of_le (congrArg _ ?_) key
  have e (Θ : Turn) (b : E → Bool) : (fun i => lift univ Θ (blank ψ) i b) = (∏ x, Θ (b x) false) • ψ :=
    funext fun i => (hS _ E Θ ψ).1 i b
  rw [pair, poly, Polynomial.eval_finset_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [e, e, both_smul, both_self, ← val_eq c h b, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, star_prod,
    ← prod_mul_distrib, mul_comm]
  refine congrArg (· * _) (prod_congr rfl fun x _ => ?_)
  cases b x <;> simp [rot, ← sq, hα, hβ]
end Walk

theorem treeGrows (hC : Cell) (hL : Layer) (hQ : Quiet) (hR : Read) (hF : Leaf) (hS : Start) : TreeGrows := by
  intro E _ S t q d n ψ c h z
  have sq : (n : ℝ) = √n * √n := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have step (η : ℝ) (h0 : 0 < η) (h1 : η < 1 / 2) : ‖(poly (val (t.shadow ψ))).eval z‖ ≤
      Real.exp (‖z‖ * ((2 * √(d * q) + √n) * (2 * √(d * q) + √n + η) / (1 / 2 - η))) := by
    have θ : 0 < 1 / 2 - η := sub_pos.2 h1
    refine (Walk.eval_le hC hL hQ hR hF hS c h z (κ := (1 / 2 - η) / (2 * √(d * q) + √n + η))
      (g := (1 / 2 - η) * (√n + η) / (2 * √(d * q) + √n + η)) (by positivity) (by positivity) h0 (le_of_eq ?_)).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    · field_simp; ring
    · have a := Real.sqrt_nonneg ((d : ℝ) * q)
      have m := Real.sqrt_nonneg (n : ℝ)
      generalize √((d : ℝ) * q) = u at *
      generalize √(n : ℝ) = w at *
      generalize 1 / 2 - η = y at *
      have k : w * w / (w + η) ≤ w := (div_le_iff₀ (by positivity)).2 (by nlinarith)
      have e : 2 * u / (y / (2 * u + w + η)) + w * w / (y * (w + η) / (2 * u + w + η)) =
          (2 * u + w * w / (w + η)) * (2 * u + w + η) / y := by field_simp
      rw [sq, e]
      gcongr
  have cont : ContinuousAt (fun η : ℝ =>
      Real.exp (‖z‖ * ((2 * √(d * q) + √n) * (2 * √(d * q) + √n + η) / (1 / 2 - η)))) 0 := by
    fun_prop (disch := norm_num)
  refine (ge_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η hη using step η hη.1 hη.2
  · congr 1; ring
end Rime.Lemmas.OneRound.Mark
