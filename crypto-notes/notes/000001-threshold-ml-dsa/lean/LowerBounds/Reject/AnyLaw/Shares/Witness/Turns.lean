import LowerBounds.Reject.AnyLaw.Shares.Statement
import LowerBounds.Reject.AnyLaw.Covariance.Witness.Maps
import LowerBounds.Reject.Masked.Proof.Normal
/-! # Signers that keep or drop their states in turn, on any sharing

Signer `j` holds the key material along one vector `k j`, which is its part of the key. Pieces are Gaussian. The signers say
in turn whether they keep their states, and the attempt passes if all keep. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State)
open LowerBounds.Reject.AnyLaw.Covariance (keyDist gaussParties pieceDist_gauss ok_gauss)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- The value of the material along `x`, at deviations `ρ`. -/
def along (ρ : Fin R → ℝ) (x : Space M) (E : Material R n M) : Vec R n := fun rk => ρ rk.1 * ⟪x, E rk⟫_ℝ

theorem measurable_along (ρ : Fin R → ℝ) (x : Space M) : Measurable (along (n := n) ρ x) := by
  unfold along; fun_prop

/-- Along one vector the material is a Gaussian key part. -/
theorem map_along (ρ σ : Fin R → ℝ) (x : Space M) (h : ∀ r, σ r ^ 2 = (‖x‖ * ρ r) ^ 2) :
    (material R n M).map (along ρ x) = keyDist n σ := by
  have e : ∀ rk : Fin R × Fin n, (stdGaussian (Space M)).map (fun g => ρ rk.1 * ⟪x, g⟫_ℝ) =
      gaussianReal 0 (σ rk.1 ^ 2).toNNReal := fun rk => by
    have := Masked.map_inner (ρ rk.1 • x)
    simp only [real_inner_smul_left] at this
    rw [this, h, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
  have := fun rk : Fin R × Fin n => (Measure.isProbabilityMeasure_map_iff (μ := stdGaussian (Space M))
    (f := fun g => ρ rk.1 * ⟪x, g⟫_ℝ) (by fun_prop)).2 inferInstance
  rw [material, keyDist, ← funext e]
  exact Measure.pi_map_pi (f := fun (rk : Fin R × Fin n) g => ρ rk.1 * ⟪x, g⟫_ℝ) fun rk => by fun_prop

/-- The signers of a Gaussian setting on the parts `k j`. Signer `j` keeps the state `s` with chance `keep j d s`. -/
def turns (S : Talk.Setting T R n 1 D ℝ) (ρ : Fin R → ℝ) (k ω : Fin T → Space M) (keep : Fin T → D → State R n → ℝ) :
    Protocol T R n M D ℝ Bool where
  data := S.data
  chal d := S.chal d 0
  spread := ρ
  holds j := ℝ ∙ k j
  part := k
  lack := ω
  piece j _ y := (S.gauss.pieceDensity j y).toNNReal
  keep _ _ := 1
  cap _ _ := 1
  coins _ := Talk.uniform
  next := (Talk.turns S keep).next
  send j d tr p := (Talk.turns S keep).send j d tr ((along ρ (k j) p.1.1, p.1.2), p.2)
  verdict d tr := decide ((Talk.turns S keep).verdict d tr = some 0)

variable {S : Talk.Setting T R n 1 D ℝ} {ρ : Fin R → ℝ} {k ω : Fin T → Space M} {keep : Fin T → D → State R n → ℝ}

theorem run_turns (d : D) (x : Fin T → (Material R n M × Vec R n) × ℝ) (t : ℕ) : (turns S ρ k ω keep).talk.run d x t =
    (Talk.turns S keep).run d (fun i => ((along ρ (k i) (x i).1.1, (x i).1.2), (x i).2)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Plain.run, Talk.Plain.run, ih]; rfl

theorem along_proj (x : Space M) (E : Material R n M) :
    along ρ x (fun rk => (ℝ ∙ x).starProjection (E rk)) = along ρ x E := funext fun rk => by
  rw [along, along, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self x)]

theorem passes_turns (d : D) (E : Material R n M) (x : Fin T → Vec R n × ℝ) (tr : List Bool) :
    (turns S ρ k ω keep).Passes d E x tr ↔
      tr = List.replicate T true ∧ ∀ i, (x i).2 ≤ keep i d (along ρ (k i) E, (x i).1) := by
  have := Talk.passes_turns (S := S) (keep := keep) d (fun i => ((along ρ (k i) E, (x i).1), (x i).2)) tr 0
  rw [← this]
  simp only [Protocol.Passes, Plain.Passes, Talk.Plain.Passes, run_turns]
  simp [turns, Protocol.talk, along_proj]

theorem pieceDist_turns (h : S.gauss.PiecesOk) (j : Fin T) (d : D) :
    (turns S ρ k ω keep).talk.pieceDist j d = S.gauss.pieceDist j :=
  pieceDist_gauss (data := S.data) (e := fun d => S.chal d 0) h j d

theorem ok_turns (hS : S.Ok) (h : S.gauss.PiecesOk) (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2)
    (hω : ∀ j, ‖ω j‖ = 1) (hd : ∀ i j, i ≠ j → ⟪k i, ω j⟫_ℝ = 0) : (turns S ρ k ω keep).Ok := by
  have := hS.1
  have h0 := ok_gauss (data := S.data) (e := fun d => S.chal d 0) h (hS.2.2 0)
  have h1 := Talk.ok_turns hS hk
  refine ⟨⟨⟨h0.1, h0.2.1, fun _ => ?_, h0.2.2.2.1, measurable_const, measurable_const, measurable_const,
    fun _ _ => le_rfl, fun _ _ => le_rfl⟩, fun _ => inferInstanceAs (IsProbabilityMeasure Talk.uniform), h1.2.1,
    fun tr => ?_, fun j tr m => ?_⟩, hS.2.2 0, fun j => ⟨Submodule.mem_span_singleton_self _, hω j, fun i hi => ?_⟩⟩
  · change IsProbabilityMeasure (material R n M)
    unfold material; infer_instance
  · simpa [turns, Protocol.talk] using h1.2.2.1 tr (some 0)
  · have hm : Measurable fun p : D × (Material R n M × Vec R n) × ℝ =>
        (p.1, (along ρ (k j) p.2.1.1, p.2.1.2), p.2.2) :=
      measurable_fst.prodMk ((((measurable_along ρ (k j)).comp measurable_snd.fst.fst).prodMk
        measurable_snd.fst.snd).prodMk measurable_snd.snd)
    exact hm (h1.2.2.2 j tr m)
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (hd i j hi)

end LowerBounds.Reject.AnyLaw.Shares.Witness
