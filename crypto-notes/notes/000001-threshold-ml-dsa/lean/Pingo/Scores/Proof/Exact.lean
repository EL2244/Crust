import Pingo.Scores.Statement.Meets
import Pingo.Scores.Proof.Cheaters
import JointTest.Proof.Looks
import JointTest.Proof.NonceMatrix
import JointTest.Proof.SteerFit
import Common.Tools.RingConj

/-! # The exact draws of a signer give the distribution of one signer, and a part that passes the key check is honest -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory Finset Classical JointTest JointTest.Proof Pingo.Coin Pingo.Relation
open Common
open scoped ENNReal

theorem lintegral_toMeasure {α : Type} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (f : α → ℝ≥0∞) : ∫⁻ a, f a ∂p.toMeasure = mean p f := by
  rw [lintegral_countable', mean]
  exact tsum_congr fun a => by rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

/-- Two values in a row from one held secret. -/
theorem mean_look_look {X β γ : Type} [MeasurableSpace X] [Inhabited β] [Countable β] [Inhabited γ] [Countable γ]
    (μ : Measure X) [IsProbabilityMeasure μ] {k : X → PMF β} {l : X → PMF γ} (hk : ∀ b, Measurable fun x => k x b)
    (hl : ∀ c, Measurable fun x => l x c) (g : β → γ → ℝ≥0∞) :
    mean (look μ k) (fun y => mean (look y.2 l) fun n => g y.1 n.1) = ∫⁻ x, mean (k x) (fun y => mean (l x) (g y)) ∂μ := by
  rw [← mean_look_lintegral μ hk (φ := fun y x => mean (l x) (g y)) fun y => measurable_mean hl fun _ => measurable_const]
  refine mean_congr _ fun y hy => ?_
  haveI := look_prob μ hk y hy
  rw [look, mean_map, mean_mix _ hl]

theorem lintegral_latent' (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (σ : ℤ) {G : Glaze.Vec 257 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ g, G g ∂latent' 257 O σ = mean shift fun u =>
      ∫⁻ x, ∫⁻ ϱ, G (latentOf O (x, ϱ)) ∂radiusLaw (shell (rank u σ)) ∂Glaze.sphereLaw 257 := by
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  rw [latent', Measure.lintegral_bind Measurable.of_discrete.aemeasurable hG.aemeasurable, lintegral_toMeasure]
  refine mean_congr _ fun u _ => ?_
  haveI := within'_prob _ (shell_lt (rank u σ))
  rw [lintegral_map hG (measurable_spread O), lintegral_prod_symm (fun a : ℝ × Glaze.Vec 257 => G (a.1 • O a.2))
    (hG.comp (measurable_spread O)).aemeasurable]
  rfl

theorem measurable_latentOf (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) : Measurable (latentOf O) :=
  (measurable_spread O).comp measurable_swap

theorem measurable_direction (a : Fin 257 → ℤ) :
    Measurable fun x : Glaze.Vec 257 => Squares.direction (fun t => ⌊2 ^ 80 * x t⌋) a :=
  (Measurable.of_discrete (f := fun v => Squares.direction v a)).comp
    (Measurable.of_eval fun t => Measurable.floor (by fun_prop))

/-- A mean over the first two draws, of a value that reads the nonce and the held distribution through a mean over it. -/
theorem mean_commit (r : Row) (tw : Twists) (A : Mat) (x : Part) (w : tw.W) {G : Glaze.Vec 257 → ℝ≥0∞} (hG : Measurable G)
    (Φ : Nonce × Held → ℝ≥0∞) (hΦ : ∀ (μ : Measure (Glaze.Vec 257 × ℝ)) [IsProbabilityMeasure μ],
      mean (look μ fun z => nonceLaw (images A) (x.party r 0) (latentOf (tw.turn w) z)) (fun y => Φ (y.1, tw.turn w, y.2)) =
        ∫⁻ z, G (latentOf (tw.turn w) z) ∂μ) :
    mean (exact r tw).fix (fun f => mean ((exact r tw).commit A x w f.1 f.2) Φ) = ∫⁻ g, G g ∂latent' 257 (tw.turn w) (tw.shift w) := by
  haveI := Glaze.sphereLaw_prob (n := 257) (by norm_num)
  have m : Measurable fun z => G (latentOf (tw.turn w) z) := hG.comp (measurable_latentOf (tw.turn w))
  rw [lintegral_latent' _ _ hG]
  simp only [exact, mean_bind', mean_pure', mean_map']
  refine mean_congr _ fun u _ => ?_
  haveI : IsProbabilityMeasure (radiusLaw (shell (rank u (tw.shift w)))) := within'_prob _ (shell_lt _)
  have e := mean_look_lintegral (Glaze.sphereLaw 257) measurable_direction
    (φ := fun _ x => ∫⁻ ϱ, G (latentOf (tw.turn w) (x, ϱ)) ∂radiusLaw (shell (rank u (tw.shift w)))) fun _ => m.lintegral_prod_right'
  simp only [mean_const] at e
  rw [← e]
  refine mean_congr _ fun a ha => ?_
  haveI := look_prob _ measurable_direction a ha
  rw [Measure.map_map measurable_fst measurable_prodMk_right, show Prod.fst ∘ (fun x : Glaze.Vec 257 => (x, (0 : ℝ))) = id from rfl,
    Measure.map_id, hΦ, lintegral_prod _ m.aemeasurable]

variable {r : Row} {tw : Twists} {A : Mat} {x : Part} {c : Challenge} {η : ℝ}

theorem mean_both (h1 : η < 1) (h : Honest (images A) η (x.party r c)) (w : tw.W) (g : Nonce → ℤ → ℝ≥0∞) :
    mean (exact r tw).fix (fun f => mean ((exact r tw).commit A x w f.1 f.2) fun y =>
      mean ((exact r tw).score x c y.2) fun n => g y.1 n.1) =
    mean (signer (images A) (x.party r c) (latent' 257 (tw.turn w) (tw.shift w))) fun z => g z.1 z.2 := by
  haveI := (latentFloor.2 (tw.turn w) (tw.shift w)).1
  have mn := measurable_nonceLaw h.2.1 h.2.2 h1
  have ms := fun n => (measurable_scoreLaw n).comp (measurable_padded (x.party r c))
  rw [signer, mean_mix _ (measurable_signer h.2.1 h.2.2 h1)]
  simp only [mean_bind', mean_pure']
  refine mean_commit r tw A x w (measurable_mean mn (φ := fun z y => mean (scoreLaw ((x.party r c).padded z)) (g y))
    fun y => measurable_mean ms (φ := fun _ => g y) fun _ => measurable_const) _ fun μ _ => ?_
  simp only [exact, mean_map']
  exact mean_look_look μ (fun y => (mn y).comp (measurable_latentOf _)) (fun n => (ms n).comp (measurable_latentOf _)) g

theorem mean_drawn (h1 : η < 1) (hn : (noise (x.party r 0)).PosDef) (h : (images A).Smooth (noise (x.party r 0)) η) (w : tw.W)
    (g : Nonce → ℝ≥0∞) : mean (exact r tw).fix (fun f => mean ((exact r tw).commit A x w f.1 f.2) fun y => g y.1) =
    ∫⁻ z, mean (nonceLaw (images A) (x.party r 0) z) g ∂latent' 257 (tw.turn w) (tw.shift w) := by
  have mn := measurable_nonceLaw hn h h1
  refine mean_commit r tw A x w (measurable_mean mn (φ := fun _ => g) fun y => measurable_const) _ fun μ _ => ?_
  rw [look, mean_map, mean_mix _ fun y => (mn y).comp (measurable_latentOf _)]

/-! ## The rows and the key check -/

theorem row_facts : ∀ r ∈ rows, 64 * 1183 ^ 2 ≤ r.dev1 ^ 2 / r.active ∧ 5592406 + 2 * 1200 ^ 2 ≤ r.dev2 ^ 2 / r.active ∧
    r.f + 1 ≤ r.active ∧ r.active ≤ 17 ∧ r.f ≤ 8 := by decide +kernel

theorem variances_ge (hr : r ∈ rows) : 64 * 1183 ^ 2 ≤ (variances r).1 ∧ 2 * 1200 ^ 2 ≤ (variances r).2 := by
  obtain ⟨a, b, -⟩ := row_facts r hr
  have a' := (Nat.cast_le (α := ℝ)).2 a; have b' := (Nat.cast_le (α := ℝ)).2 b
  simp only [variances]
  rw [Nat.cast_mul, Nat.cast_pow] at a'
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at b'
  simp only [Nat.cast_ofNat] at a' b'
  exact ⟨a', by linarith⟩

theorem dev_sq (hr : r ∈ rows) (x : Part) (p : Fin 11) :
    (x.checked r).dev p ^ 2 = if p.val < 5 then (variances r).1 else (variances r).2 := by
  obtain ⟨a, b⟩ := variances_ge hr
  exact Real.sq_sqrt (by split_ifs <;> linarith)

theorem honest_at (hr : r ∈ rows) (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) {τ s : ℝ}
    (hx : JointTest.Passes (x.checked r) τ s) (hc : Glaze.Admissible τ s fun k => c k) :
    Honest (images A) (1 / 2 ^ 110) (x.party r c) := by
  obtain ⟨a, b⟩ := variances_ge hr
  have v1 : 0 < (variances r).1 := by linarith
  have v2 : 0 < (variances r).2 := by linarith
  refine (checks _ _ _ τ s A (x.checked r) _ (by positivity) (by norm_num) (by norm_num) hA
    ⟨fun p => Real.sqrt_pos.2 (by split_ifs <;> assumption), le_max_of_le_left (by positivity),
      max_lt ((div_lt_one v2).2 (by linarith)) ((div_lt_one v1).2 (by linarith)), dev_nonneg r⟩ (fun p => ?_) hx hc).1
  rw [dev_sq hr]
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (by norm_num), ← div_le_iff₀ v1]; exact le_max_right _ _
  · rw [← div_le_iff₀ v2]; exact le_max_of_le_left (by gcongr; norm_num)

theorem honest_of (hr : r ∈ rows) (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) (hx : x.Passes r) (hc : Fit c) :
    Honest (images A) (1 / 2 ^ 110) (x.party r c) := honest_at hr hA hx (fit_admissible' hc)

theorem honest_zero (hr : r ∈ rows) (hA : Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A) (hx : x.Passes r) :
    Honest (images A) (1 / 2 ^ 110) (x.party r 0) :=
  honest_at (τ := 0) (s := 0) hr hA ⟨hx.1, hx.2.1, hx.2.2.1, by simpa using sq_nonneg _⟩
    (by simp [Glaze.Admissible, Glaze.value, Glaze.avg])

theorem cov_eq (hr : r ∈ rows) (x : Part) (c : Challenge) :
    (x.party r c).cov = twoWidths √((variances r).1 + 256) √((variances r).2 + 256) := by
  obtain ⟨a, b⟩ := variances_ge hr
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [dev_sq hr, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have e : i.divNat.val < 5 ↔ i.val < 5 * 256 := by rw [Fin.coe_divNat]; omega
  show _ + (16 : ℝ) ^ 2 = _
  by_cases h : i.val < 5 * 256
  · rw [if_pos h, if_pos (e.2 h)]; norm_num
  · rw [if_neg h, if_neg (mt e.1 h)]; norm_num

theorem shift_at (x : Part) (c : Challenge) {n : ℕ} (v : Vec n ℝ) (i : Fin (n * 256)) (j : Fin (11 * 256))
    (hm : j.modNat = i.modNat) (hv : ∀ e, v (finProdFinEquiv (i.divNat, e)) = x.rest j.divNat e) :
    (x.party r c).shift j = scale c v i := by
  have e : Negacyclic.elt v i.divNat = x.rest j.divNat := funext hv
  refine Eq.trans ?_ (congrFun (Negacyclic.ringMul_eq _ v i.divNat) i.modNat).symm
  rw [e, Negacyclic.mul_comm', ← hm]; rfl

theorem parts_shift (x : Part) (c : Challenge) : parts (x.party r c).shift.ofLp = shifted c x.pair := by
  refine Prod.ext (funext fun i => shift_at x c _ i _ (Fin.ext rfl) fun e => ?_)
    (funext fun i => shift_at x c _ i _ (Fin.ext ?_) fun e => ?_)
  · have := e.2
    refine congrArg₂ x.rest (Fin.ext ?_) (Fin.ext ?_) <;>
      simp only [Fin.coe_divNat, Fin.coe_modNat, finProdFinEquiv_apply_val] <;> omega
  · simp only [Fin.coe_modNat]; omega
  · have := e.2
    refine congrArg₂ x.rest (Fin.ext ?_) (Fin.ext ?_) <;>
      simp only [Fin.coe_divNat, Fin.coe_modNat, finProdFinEquiv_apply_val] <;> omega

theorem onCoset_pairs (hr : r ∈ rows) (A : Mat) (x : Part) (c : Challenge) (w : Vec 6 Fq) :
    (onCoset (images A) (x.party r c) w).map parts =
      given (around (√((variances r).1 + 256), √((variances r).2 + 256)) (-shifted c x.pair)) (image A · = w) := by
  obtain ⟨a, b⟩ := variances_ge hr
  rw [cosetPairs _ A _ _ _ w (Real.one_le_sqrt.2 (by linarith)) (Real.one_le_sqrt.2 (by linarith)) (cov_eq hr x c), parts_shift]
  rfl

end Pingo.Scores.Proof
