import Ml87.Pingo.Statement.Design
import Ml87.Pingo.Proof.Rows
import Ml87.Pingo.Proof.Base.Scores.Meets
import Ml87.Pingo.Proof.Base.Scores.Exact
import Ml87.Glaze.JointTest.Nonce.Main
import Ml87.Glaze.JointTest.Proof.SteerFit
/-! # The exact draws of a signer at the widths of the rows, and the key check -/
noncomputable section
namespace Ml87.Pingo.Proof
open MeasureTheory Finset Classical _root_.Pingo JointTest JointTest.Proof Coin Scores Scores.Proof
open Common
open _root_.Pingo.Relation (dev whole)
open scoped ENNReal

/-- A mean over the first two draws, of a value that reads the nonce and the held distribution through a mean over it. -/
theorem mean_commit (r : Row) (b : ℕ) (tw : Twists) (A : Mat) (x : Part) (w : tw.W) {G : Glaze.Vec 257 → ℝ≥0∞} (hG : Measurable G)
    (Φ : Nonce × Held → ℝ≥0∞) (hΦ : ∀ (μ : Measure (Glaze.Vec 257 × ℝ)) [IsProbabilityMeasure μ],
      mean (look μ fun z => nonceLaw (images A) (party r b x 0) (latentOf (tw.turn w) z)) (fun y => Φ (y.1, tw.turn w, y.2)) =
        ∫⁻ z, G (latentOf (tw.turn w) z) ∂μ) :
    mean (drawn r b tw A x w) Φ = ∫⁻ g, G g ∂latent' 257 (tw.turn w) (tw.shift w) := by
  have := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  have m : Measurable fun z => G (latentOf (tw.turn w) z) := hG.comp (measurable_latentOf (tw.turn w))
  rw [lintegral_latent' _ _ hG]
  simp only [drawn, mean_bind', mean_pure']
  refine mean_congr _ fun u _ => ?_
  have : IsProbabilityMeasure (radiusLaw (shell (rank u (tw.shift w)))) := within'_prob _ (shell_lt _)
  have e := mean_look_lintegral (Glaze.sphereLaw 257) measurable_direction
    (φ := fun _ x => ∫⁻ ϱ, G (latentOf (tw.turn w) (x, ϱ)) ∂radiusLaw (shell (rank u (tw.shift w)))) fun _ => m.lintegral_prod_right'
  simp only [mean_const] at e
  rw [← e]
  refine mean_congr _ fun a ha => ?_
  have := look_prob _ measurable_direction a ha
  rw [hΦ, lintegral_prod _ m.aemeasurable]

variable {r : Row} {b : ℕ} {tw : Twists} {A : Mat} {x : Part} {c : Challenge} {η : ℝ}

theorem mean_both (h1 : η < 1) (h : Honest (images A) η (party r b x c)) (w : tw.W) (g : Nonce → ℤ → ℝ≥0∞) :
    mean (drawn r b tw A x w) (fun y => mean (scored r b x c y.2) fun n => g y.1 n) =
    mean (signer (images A) (party r b x c) (latent' 257 (tw.turn w) (tw.shift w))) fun z => g z.1 z.2 := by
  have := (latentFloor.2 (tw.turn w) (tw.shift w)).1
  have mn := measurable_nonceLaw h.2.1 h.2.2 h1
  have ms := fun n => (measurable_scoreLaw n).comp (measurable_padded (party r b x c))
  rw [signer, mean_mix _ (measurable_signer h.2.1 h.2.2 h1)]
  simp only [mean_bind', mean_pure']
  refine mean_commit r b tw A x w (measurable_mean mn (φ := fun z y => mean (scoreLaw ((party r b x c).padded z)) (g y))
    fun y => measurable_mean ms (φ := fun _ => g y) fun _ => measurable_const) _ fun μ _ => ?_
  simp only [scored, mean_map']
  exact mean_look_look μ (fun y => (mn y).comp (measurable_latentOf _)) (fun n => (ms n).comp (measurable_latentOf _)) g

theorem mean_drawn (h1 : η < 1) (hn : (noise (party r b x 0)).PosDef) (h : (images A).Smooth (noise (party r b x 0)) η) (w : tw.W)
    (g : Nonce → ℝ≥0∞) : mean (drawn r b tw A x w) (fun y => g y.1) =
    ∫⁻ z, mean (nonceLaw (images A) (party r b x 0) z) g ∂latent' 257 (tw.turn w) (tw.shift w) := by
  have mn := measurable_nonceLaw hn h h1
  refine mean_commit r b tw A x w (measurable_mean mn (φ := fun _ => g) fun y => measurable_const) _ fun μ _ => ?_
  rw [look, mean_map, mean_mix _ fun y => (mn y).comp (measurable_latentOf _)]

/-! ## The rows and the key check -/
theorem variances_ge (hr : (r, b) ∈ rows) : (2 * (32 * 941 ^ 2) : ℝ) ≤ (variances r b).1 ∧ (2 * 941 ^ 2 : ℝ) ≤ (variances r b).2 := by
  obtain ⟨a, a'⟩ := (sized hr).smooth
  exact ⟨by exact_mod_cast a, by exact_mod_cast a'⟩

theorem dev_sq (x : Part) (p : Fin 15) :
    (checked r b x).dev p ^ 2 = if p.val < 7 then ((variances r b).1 : ℝ) else (variances r b).2 := by
  refine (Real.sq_sqrt (Nat.cast_nonneg _)).trans ?_
  split_ifs <;> rfl

theorem honest_at (hr : (r, b) ∈ rows) (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A) {τ s : ℝ}
    (hx : JointTest.Passes (checked r b x) τ s) (hc : Glaze.Admissible τ s fun k => c k) :
    Honest (images A) (1 / 2 ^ 110) (party r b x c) := by
  obtain ⟨a, a'⟩ := variances_ge hr
  have v1 : (0 : ℝ) < (variances r b).1 := by linarith
  have v2 : (0 : ℝ) < (variances r b).2 := by linarith
  refine (JointTest.checks _ _ _ τ s A (checked r b x) _ (by positivity) (by norm_num) (by norm_num) hA
    ⟨fun p => Real.sqrt_pos.2 (by split_ifs <;> assumption), le_max_of_le_right (by norm_num),
      max_lt (max_lt ((div_lt_one v2).2 (by linarith)) ((div_lt_one v1).2 (by linarith))) (by norm_num), Relation.dev_nonneg r⟩
    (fun p => ?_) hx hc).1
  rw [dev_sq]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (by norm_num), ← div_le_iff₀ v1]; exact le_max_of_le_left (le_max_right _ _)
  · rw [← div_le_iff₀ v2]
    exact le_max_of_le_left (le_max_of_le_left (div_le_div_of_nonneg_right (by norm_num) v2.le))

theorem honest_of (hr : (r, b) ∈ rows) (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A)
    (hx : JointTest.Passes (checked r b x) 60 54.9) (hc : Fit c) : Honest (images A) (1 / 2 ^ 110) (party r b x c) :=
  honest_at hr hA hx (fit_admissible' hc)

theorem honest_zero (hr : (r, b) ∈ rows) (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 941) 941 A)
    (hx : JointTest.Passes (checked r b x) 60 54.9) : Honest (images A) (1 / 2 ^ 110) (party r b x 0) :=
  honest_at (τ := 0) (s := 0) hr hA ⟨hx.1, hx.2.1, hx.2.2.1, by simpa using sq_nonneg _⟩
    (by simp [Glaze.Admissible, Glaze.value, Glaze.avg])

theorem cov_eq (x : Part) (c : Challenge) :
    (party r b x c).cov = twoWidths √((variances r b).1 + 256) √((variances r b).2 + 256) := by
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [dev_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have e : i.divNat.val < 7 ↔ i.val < 7 * 256 := by rw [Fin.coe_divNat]; omega
  show _ + (16 : ℝ) ^ 2 = _
  by_cases h : i.val < 7 * 256
  · rw [if_pos h, if_pos (e.2 h)]; norm_num
  · rw [if_neg h, if_neg (mt e.1 h)]; norm_num

theorem shift_at (x : Part) (c : Challenge) {n : ℕ} (v : Common.Vec n ℝ) (i : Fin (n * 256)) (j : Fin (15 * 256))
    (hm : j.modNat = i.modNat) (hv : ∀ e, v (finProdFinEquiv (i.divNat, e)) = x.rest j.divNat e) :
    (party r b x c).shift j = scale c v i := by
  have e : Negacyclic.elt v i.divNat = x.rest j.divNat := funext hv
  refine Eq.trans ?_ (congrFun (Negacyclic.ringMul_eq _ v i.divNat) i.modNat).symm
  rw [e, Negacyclic.mul_comm', ← hm]; rfl

theorem parts_shift (x : Part) (c : Challenge) : parts (party r b x c).shift.ofLp = shifted c x.pair := by
  refine Prod.ext (funext fun i => shift_at x c _ i _ (Fin.ext rfl) fun e => ?_)
    (funext fun i => shift_at x c _ i _ (Fin.ext ?_) fun e => ?_)
  · have := e.2
    refine congrArg₂ x.rest (Fin.ext ?_) (Fin.ext ?_) <;>
      simp only [Fin.coe_divNat, Fin.coe_modNat, finProdFinEquiv_apply_val] <;> omega
  · simp only [Fin.coe_modNat]; omega
  · have := e.2
    refine congrArg₂ x.rest (Fin.ext ?_) (Fin.ext ?_) <;>
      simp only [Fin.coe_divNat, Fin.coe_modNat, finProdFinEquiv_apply_val] <;> omega

theorem onCoset_pairs (hr : (r, b) ∈ rows) (A : Mat) (x : Part) (c : Challenge) (w : Common.Vec 8 Fq) :
    (onCoset (images A) (party r b x c) w).map parts =
      given (around (√((variances r b).1 + 256), √((variances r b).2 + 256)) (-shifted c x.pair)) (image A · = w) := by
  obtain ⟨a, a'⟩ := variances_ge hr
  rw [JointTest.cosetPairs _ A _ _ _ w (Real.one_le_sqrt.2 (by linarith)) (Real.one_le_sqrt.2 (by linarith)) (cov_eq x c), parts_shift]
  rfl

end Ml87.Pingo.Proof
