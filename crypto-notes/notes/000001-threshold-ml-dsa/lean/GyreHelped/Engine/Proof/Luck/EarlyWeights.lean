import Common.Tools.Law
import Common.Tools.Calls
/-! # A run against a host that reads a hidden value

A host `h ω` reads a value `ω` that the program does not see. Weights `μ` on the values of `ω` change along a run as Bayes'
rule says: after an answer `y`, the weight of `ω` is `μ ω` times the chance of `y` under `ω`. `weights_le` bounds the weighted
mean of a test at the end by a potential, if no answer raises the weighted potential but for `ε` at each marked call.
`weights_rare` counts: if the weights are kept by `n` bijections of the values and at most one of them makes an event hold,
the event has at most a share `1/n` of the weight. -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Common
open scoped ENNReal

variable {Ω Q σ τ γ π α : Type} {R : Q → Type}

/-- **A potential over weights.** The host `hG ω` is `h ω` with a record `g ω` beside its state, and `u` keeps a record that does
not read `ω`. -/
theorem weights_le {h : Ω → (x : Q) → σ → PMF (R x × σ)} {hG : Ω → (x : Q) → τ → PMF (R x × τ)} {mk : σ → γ → τ}
    {g : Ω → Q → σ → γ → γ} (hmk : ∀ ω x s G, hG ω x (mk s G) = (h ω x s).map fun r => (r.1, mk r.2 (g ω x s G)))
    {u : Q → σ → π → π} {Inv : σ → π → (Ω → γ) → (Ω → ℝ≥0∞) → Prop} {φ : Ω → σ → π → ℝ≥0∞} {F : Ω → τ → ℝ≥0∞}
    {o : Q → Bool} {ε : ℝ≥0∞}
    (hend : ∀ s P G μ, Inv s P G μ → ∀ ω, μ ω ≠ 0 → F ω (mk s (G ω)) ≤ φ ω s P)
    (hinv : ∀ s P G μ x (y : R x × σ), Inv s P G μ →
      Inv y.2 (u x s P) (fun ω => g ω x s (G ω)) fun ω => μ ω * h ω x s y)
    (hstep : ∀ s P G μ x (y : R x × σ), Inv s P G μ →
      ∑' ω, μ ω * h ω x s y * φ ω y.2 (u x s P) ≤ ∑' ω, μ ω * h ω x s y * (φ ω s P + (o x).toNat * ε))
    {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) {s : σ} {P : π} {G : Ω → γ} {μ : Ω → ℝ≥0∞} (hs : Inv s P G μ) :
    ∑' ω, μ ω * mean (lawWith (hG ω) p (mk s (G ω))) (fun r => F ω r.2) ≤ ∑' ω, μ ω * (φ ω s P + n * ε) := by
  induction p generalizing n s P G μ with
  | ret a =>
    refine ENNReal.tsum_le_tsum fun ω => ?_
    by_cases h0 : μ ω = 0
    · simp [h0]
    · show μ ω * mean (PMF.pure (a, mk s (G ω))) _ ≤ _
      rw [mean_pure]
      exact mul_le_mul_right ((hend s P G μ hs ω h0).trans le_self_add) _
  | draw l k ih =>
    calc ∑' ω, μ ω * mean (lawWith (hG ω) (.draw l k) (mk s (G ω))) (fun r => F ω r.2)
        = ∑' ω, ∑' b, l b * (μ ω * mean (lawWith (hG ω) (k b) (mk s (G ω))) fun r => F ω r.2) := by
          refine tsum_congr fun ω => ?_
          show μ ω * mean (l.bind _) _ = _
          rw [mean_bind, mean, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun b => by ring
      _ = ∑' b, l b * ∑' ω, μ ω * mean (lawWith (hG ω) (k b) (mk s (G ω))) fun r => F ω r.2 := by
          rw [ENNReal.tsum_comm]; exact tsum_congr fun b => ENNReal.tsum_mul_left
      _ ≤ ∑' b, l b * ∑' ω, μ ω * (φ ω s P + n * ε) :=
          ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b (hp b) hs) _
      _ = _ := by rw [ENNReal.tsum_mul_right, l.tsum_coe, one_mul]
  | ask x k ih =>
    obtain ⟨h1, h2⟩ := hp
    calc ∑' ω, μ ω * mean (lawWith (hG ω) (.ask x k) (mk s (G ω))) (fun r => F ω r.2)
        = ∑' ω, ∑' y : R x × σ, μ ω * h ω x s y *
            mean (lawWith (hG ω) (k y.1) (mk y.2 (g ω x s (G ω)))) fun r => F ω r.2 := by
          refine tsum_congr fun ω => ?_
          show μ ω * mean ((hG ω x (mk s (G ω))).bind _) _ = _
          rw [mean_bind, hmk, mean_map, mean, ← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => by ring
      _ = ∑' y : R x × σ, ∑' ω, μ ω * h ω x s y *
            mean (lawWith (hG ω) (k y.1) (mk y.2 (g ω x s (G ω)))) fun r => F ω r.2 := ENNReal.tsum_comm
      _ ≤ ∑' y : R x × σ, ∑' ω, μ ω * h ω x s y * (φ ω y.2 (u x s P) + (n - (o x).toNat : ℕ) * ε) :=
          ENNReal.tsum_le_tsum fun y => ih y.1 (h2 y.1) (hinv s P G μ x y hs)
      _ ≤ ∑' y : R x × σ, ∑' ω, μ ω * h ω x s y * (φ ω s P + n * ε) := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          have e : (n : ℝ≥0∞) * ε = (o x).toNat * ε + (n - (o x).toNat : ℕ) * ε := by
            rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' h1]
          simp only [e, ← add_assoc, mul_add _ _ (((n - (o x).toNat : ℕ) : ℝ≥0∞) * ε), ENNReal.tsum_add]
          exact add_le_add_left (hstep s P G μ x y hs) _
      _ = _ := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun ω => ?_
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, (h ω x s).tsum_coe, mul_one]

/-- **A rare event under kept weights.** -/
theorem weights_rare {D : Type} [Fintype D] [Nonempty D] (θ : D → Ω ≃ Ω) {μ : Ω → ℝ≥0∞} (hμ : ∀ d ω, μ (θ d ω) = μ ω)
    {A : Ω → Prop} (hA : ∀ ω, μ ω ≠ 0 → {d | A (θ d ω)}.Subsingleton) :
    ∑' ω, μ ω * ind (A ω) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ * ∑' ω, μ ω := by
  have e (d : D) : ∑' ω, μ ω * ind (A ω) = ∑' ω, μ ω * ind (A (θ d ω)) := by
    rw [← (θ d).tsum_eq]; exact tsum_congr fun ω => by rw [hμ]
  have key : (Fintype.card D : ℝ≥0∞) * ∑' ω, μ ω * ind (A ω) ≤ ∑' ω, μ ω := by
    calc (Fintype.card D : ℝ≥0∞) * ∑' ω, μ ω * ind (A ω) = ∑ d : D, ∑' ω, μ ω * ind (A (θ d ω)) := by
          rw [← Finset.sum_congr rfl fun d _ => e d, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑' ω, μ ω * ∑ d : D, ind (A (θ d ω)) := by
          rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          exact tsum_congr fun ω => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑' ω, μ ω := ENNReal.tsum_le_tsum fun ω => by
          by_cases h0 : μ ω = 0
          · simp [h0]
          · refine mul_le_of_le_one_right' ?_
            by_cases hex : ∃ d, A (θ d ω)
            · obtain ⟨d, hd⟩ := hex
              have e1 : ∑ d' : D, ind (A (θ d' ω)) = ind (A (θ d ω)) :=
                Finset.sum_eq_single d (fun d' _ hne => ind_neg fun h' : A (θ d' ω) => hne (hA ω h0 h' hd)) (by simp)
              rw [e1]
              exact ind_le_one _
            · have e1 : ∑ d' : D, ind (A (θ d' ω)) = 0 :=
                Finset.sum_eq_zero fun d _ => ind_neg fun h' : A (θ d ω) => hex ⟨d, h'⟩
              rw [e1]; exact zero_le_one
  have hc : (Fintype.card D : ℝ≥0∞) ≠ 0 := by simp
  calc ∑' ω, μ ω * ind (A ω) = (Fintype.card D : ℝ≥0∞)⁻¹ * ((Fintype.card D : ℝ≥0∞) * ∑' ω, μ ω * ind (A ω)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc (by simp), one_mul]
    _ ≤ _ := mul_le_mul_right key _
end GyreHelped.Engine.Luck
