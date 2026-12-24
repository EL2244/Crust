import Ml87.Nilas.Proof.UCover
import Ml87.ShortLived.Proof.ManyRows
import Ml87.ShortLived.Proof.ManyJudged
-- A copy of `Nilas.Proof.UTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Theorem B with `U` on MLWE-G alone, from its steps -/
noncomputable section
namespace Nilas.U
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps

theorem one_le_step {S : Signer} {W : Widths} {eS μ : ℝ} (fit : S.Fit W eS μ) : 1 ≤ Many.stepFactor S eS :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right fit.widths.1)) (Many.one_le_chi S)) (one_le_pow₀ Many.band.1)) (Many.one_le_chi S)
/-- The game on the late box is at most the lattice terms, if one step costs `set` and the end of one group `hash`. -/
theorem late_le (hA : Starts) (hB : Merges) (hC : Defers) (hD : Hands) (hF : Closes) {P : Params} {I : SigScheme Bytes fun _ => Out}
    [Inhabited I.Sig] {W : Widths} {σ0 : ℝ × ℝ} {eS μ : ℝ} (fit : (signer P).Fit W eS μ) (n U : ℕ) {R : ℕ} {𝒜 : Adversary P I}
    {set hash : ℝ}
    (step : ∀ u < U, Pr (Many.Plan.hybT (signer P) W U (u + 1) (toCoreU P I U n none u 𝒜)) ≤ set + Many.preFactor (signer P) eS *
      Many.mlweG σ0 (Many.toKeyT W σ0 U u (toCoreU P I U n none u 𝒜)) +
      Many.stepFactor (signer P) eS * Pr (Many.Plan.hybT (signer P) W U u (toCoreU P I U n none u 𝒜)))
    (ends : ∀ g, Pr (Many.Plan.endGame (signer P) W U (toCoreU P I U n (some g) 0 𝒜).out) ≤
      World.rom.stmsis87 (Many.toSisMany W U (toCoreU P I U n (some g) 0 𝒜).out) + U * Ladder.World.plantLoss World.rom +
        U ^ 2 / 2 ^ 15357 + hash)
    (mute : ∀ g : ℕ × ℕ, ¬ g.2 ≤ R → Pr (Many.Plan.endGame (signer P) W U (toCoreU P I U n (some g) 0 𝒜).out) ≤ U ^ 2 / 2 ^ 15357 + hash) :
    (lateBox P U ∅).chance ((toBoxApart P I U n).run 𝒜) ≤ lattices P I U W σ0 eS n R 𝒜 set hash := by
  have one := one_le_step fit
  have start : (lateBox P U ∅).chance ((toBoxApart P I U n).run 𝒜) ≤ ∑ g ∈ groups n, worth P I U W n ∅ (some g) U U U 𝒜 :=
    (groups_cover n 𝒜).trans (Finset.sum_le_sum (hA P I U W n 𝒜))
  refine start.trans ((Many.Plan.chain _ (zero_le_one.trans one) (fun s => ∑ g ∈ groups n, worth P I U W n ∅ (some g) s s s 𝒜)
    _ U fun u hu => ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans one) _))))
  swap
  · rw [Finset.sum_filter, show (128 * n : ℝ) = (groups n).card by simp [groups, mul_comm], ← nsmul_eq_mul (groups n).card, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => (hF P I U W n 𝒜 g).trans ?_
    split_ifs with c
    exacts [(ends g).trans_eq (add_assoc ..), (mute g c).trans_eq (zero_add _).symm]
  obtain ⟨rest, r0, b1, b2⟩ := hB P I U W n 𝒜 u hu
  have e := (hC P I U W n 𝒜 u hu).trans ((hD P I U W n 𝒜 u hu).trans (step u hu))
  have k := mul_le_mul_of_nonneg_left b2 (zero_le_one.trans one)
  have k' := le_mul_of_one_le_left r0 one
  unfold worth at b1 b2 e k ⊢
  unfold toCoreU at e ⊢
  linarith

theorem boundRules_of (hA : Starts) (hB : Merges) (hC : Defers) (hD : Hands) (hF : Closes) (hG : Passes) : BoundRules := by
  intro P I _ W σ0 eS μ n R qS U w qI 𝒜 v fit split hI hM hR hv
  have pass := hG P I n qS U w qI 𝒜 v ⟨hI, hM⟩ hv
  exact toLateApart P I n qS U w qI 𝒜 v ⟨hI, hM⟩ hv (late_le hA hB hC hD hF fit n U
    (fun u hu => Many.Plan.stepTRules (signer P) W σ0 eS μ U u fit split hu _ _ (pass none u).1)
    (fun g => (Many.Plan.endsClashRules (signer P) W U _ _ (pass (some g) 0).2).trans_eq (add_assoc ..))
    fun g c => Many.Plan.endsMuteRules (signer P) W U _ _ (pass (some g) 0).2 (shown_nil hR n c))

theorem bound_of (hA : Starts) (hB : Merges) (hC : Defers) (hD : Hands) (hF : Closes) (hG : Counts) : Bound := by
  intro P I _ W σ0 eS μ n R q qS U w qI 𝒜 fit split hI hA' hR
  have giv : Given P I qS U w qI 𝒜 := ⟨hI, fun i => ⟨(hA' i).2.1, (hA' i).2.2.1, (hA' i).2.2.2⟩⟩
  have hv : (Rules.counted q).Bounds Move.isOracle 𝒜 :=
    (Hop.rulesMeet _ _ _ _ Move.isOracle).1 𝒜 q fun i => Prog.Calls.law (hA' i).1
  have cnt := hG P I n q qS U w qI 𝒜 hI hA'
  have core := late_le hA hB hC hD hF fit n U
    (fun u hu => Many.Plan.stepT (signer P) W σ0 eS μ U u fit split hu _ _ fun a => (cnt none u a).1)
    (fun g => Many.Plan.endsClash (signer P) W U _ w _ (fun a => (cnt (some g) 0 a).1.map) fun a => Leaves.map _ (cnt (some g) 0 a).2)
    fun g c => (Many.Plan.endsMuteRules (signer P) W U _ (.counted _) ((Hop.rulesMeet _ _ _ _ _).1 _ _ fun a =>
      (cnt (some g) 0 a).1.map.law) (shown_nil hR n c)).trans (add_le_add le_rfl (Many.Plan.counted_le _ U _ w))
  have a := toLateApart P I n qS U w qI 𝒜 _ giv hv le_rfl
  have c0 := chance_nonneg (lateBox P U ∅) ((toBoxApart P I U n).run 𝒜)
  unfold classicalSide
  set m : ℕ := own P n qS w qI with hm
  set N : ℕ := calls P n q qS w qI with hN'
  have hNm : ((1 : ℕ) : ℝ) * q + m = N := by simp only [hN', hm, calls, own]; push_cast; ring
  have mN : (m : ℝ) ≤ N := by rw [← hNm]; have : (0 : ℝ) ≤ q := q.cast_nonneg; push_cast; linarith
  have col : (Rules.counted q).collide 1 m (1 / 2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have fac : (Rules.counted q).factor 1 m (2 ^ 512) = (N : ℝ) * (N - 1) / 2 * (1 / 2 ^ 512) := by
    simp only [Rules.counted, Gains.counted, hNm, Nat.cast_pow, Nat.cast_ofNat, mul_one_div]
  have hid : (Rules.counted q).hideE 1 m (handles P U / 2 ^ 384) = N * (handles P U / 2 ^ 384) := by
    simp only [Rules.counted, Gains.counted, hNm]
  have hX : (Rules.counted q).hideX 1 m (handles P U / 2 ^ 384) = 0 := rfl
  have h0 : 0 ≤ handles P U := by unfold handles; positivity
  have N0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have e385 : (2 : ℝ) ^ 385 = 2 * 2 ^ 384 := pow_succ' 2 384
  rw [col, fac, hid, hX, add_zero, e385] at a
  have p0 := pair_nonneg N
  have x0 : (0 : ℝ) < 2 ^ 384 := by positivity
  have y0 : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 384 = x at *
  generalize (2 : ℝ) ^ 512 = y at *
  generalize handles P U = H at *
  rw [Real.sq_sqrt (add_nonneg (add_nonneg (add_nonneg c0 (mul_nonneg N0 (div_nonneg h0 x0.le)))
    (mul_nonneg (div_nonneg p0 two_pos.le) (div_nonneg one_pos.le y0.le))) (div_nonneg (mul_nonneg m0 h0) y0.le))] at a
  have b1 : 4 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y ≤ N * (2 * N + H) / y := by
    rw [show 4 * ((N : ℝ) * (N - 1) / 2 * (1 / y)) + m * H / y = (4 * (N * (N - 1) / 2) + m * H) / y by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right mN h0]) y0.le
  have b2 : H ^ 2 / (2 * x) + N * (H / x) ≤ H * (N + H) / x := by
    rw [show H ^ 2 / (2 * x) + N * (H / x) = (H ^ 2 / 2 + N * H) / x by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg H]) x0.le
  dsimp only
  linarith
end Nilas.U
