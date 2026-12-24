import LowerBounds.Reject.AnyLaw.Proof.FreeStep
/-! # The bound for one party inside a play -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Free
open MeasureTheory ProbabilityTheory Real Set Function
open LowerBounds.Reject.Gauss (hell hell_comm measurable_hell sqrt_mix swap_three)
open scoped ENNReal NNReal

variable {T : ℕ} {D U G : Type} [MeasurableSpace D] [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G]
  [MeasurableAdd₂ G] [MeasurableNeg G] {M : Test T D U G} {B : Fin T → D → Set (U × G)}

/-- The density of party `j`'s response on a pass, given the other parties' states. -/
def shown (M : Test T D U G) (j : Fin T) (d : D) (x : Fin T → U × G) (u : U) (z : G) : ℝ :=
  M.density j d (fun s => M.both d (update x j s)) u z

theorem measurable_shown (h : M.Ok) (j : Fin T) (d : D) :
    Measurable fun p : ((Fin T → U × G) × U) × G => shown M j d p.1.1 p.1.2 p.2 := by
  have h0 : Measurable fun p : ((Fin T → U × G) × U) × G => (p.2, p.1.2) := measurable_snd.prodMk measurable_fst.snd
  have hb : Measurable fun p : ((Fin T → U × G) × U) × G => (p.1.2, p.2 - M.shift d p.1.2) :=
    (measurable_back h.1 d).comp h0
  have h1 : Measurable fun p : ((Fin T → U × G) × U) × G => update p.1.1 j (p.1.2, p.2 - M.shift d p.1.2) :=
    measurable_update'.comp (measurable_fst.fst.prodMk hb)
  exact (((h.1.2.2.2.1 j).1.comp measurable_prodMk_left).comp hb.snd).coe_nnreal_real.mul
    (((measurable_both h).comp measurable_prodMk_left).comp h1).coe_nnreal_real

omit [MeasurableAdd₂ G] [MeasurableNeg G] in
theorem mean_shown (j : Fin T) (d : D) (u : U) (z : G) :
    ∫⁻ x, ENNReal.ofReal (shown M j d x u z) ∂M.playDist B d =
      M.piece j d (z - M.shift d u) * given M B j d (u, z - M.shift d u) := by
  simp only [shown, Parties.density, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

theorem pass_eq (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) {j : Fin T} (hj : B j = fun _ => univ) (d : D) :
    ∫⁻ x, M.both d x ∂M.playDist B d =
      ∫⁻ z, ∫⁻ u, M.piece j d (z - M.shift d u) * given M B j d (u, z - M.shift d u) ∂M.key j ∂M.vol := by
  have e := pass_update h hB (allowed_honest h j) d
  rw [← hj, update_eq_self] at e
  have := prob_state h.1 j d
  rw [e, ← lintegral_state h.1 j d (measurable_given h hB j).of_uncurry_left]
  simp

theorem shown_le (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) (j : Fin T) (d : D) :
    ∀ᵐ z ∂M.vol, ∀ᵐ u ∂M.key j, M.piece j d (z - M.shift d u) * given M B j d (u, z - M.shift d u) ≤
      best M B j d * M.piece j d (z - M.shift d u) := by
  have := h.1.2.2.1 j
  have hb := measurable_back h.1 d
  have hsub : Measurable fun s => given M B j d s - best M B j d :=
    ((measurable_given h hB j).comp measurable_prodMk_left).sub_const _
  have h0 : ∫⁻ s, given M B j d s - best M B j d ∂M.stateDist j d = 0 :=
    (lintegral_eq_zero_iff hsub).2 ((ENNReal.ae_le_essSup _).mono fun s hs => tsub_eq_zero_of_le hs)
  have hm : Measurable fun p : G × U =>
      M.piece j d (p.1 - M.shift d p.2) * (given M B j d (p.2, p.1 - M.shift d p.2) - best M B j d) :=
    ((measurable_piece h.1 j d).comp hb.snd).mul (hsub.comp hb)
  rw [lintegral_state h.1 j d hsub] at h0
  refine ((lintegral_eq_zero_iff hm.lintegral_prod_right').1 h0).mono fun z hz => ?_
  refine ((lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).1 hz).mono fun u hu => ?_
  rw [mul_comm (best M B j d)]
  rcases mul_eq_zero.1 hu with h1 | h1
  · simp only at h1; rw [h1]; simp
  · exact mul_le_mul_right (tsub_eq_zero_iff_le.1 h1) _

/-- The bound for one party inside a play, at fixed data. -/
theorem step_at (h1 : WeightedMean) (h2 : Reached) (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) {j : Fin T}
    (hj : B j = fun _ => univ) {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (hx1 : x < 1) (d : D)
    {S : (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) :
    ∫⁻ x, M.both d x ∂M.playDist B d ≤
      ENNReal.ofReal (1 / (1 - x)) * (best M B j d * ∫⁻ z, M.low δ j d z ∂M.vol) +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) *
        ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (shown M j d x u z) (S (x, z))) ∂M.vol ∂M.key j ∂M.playDist B d := by
  have := prob_play h hB d
  have := h.1.1.1
  have := h.1.2.2.1 j
  have hb := measurable_back h.1 d
  have hsh := measurable_shown h j d
  have hPx : ∀ u z, Measurable fun x => shown M j d x u z := fun u z =>
    hsh.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
  have hSx : ∀ z, Measurable fun x => (S (x, z) : ℝ) := fun z => (hS.comp measurable_prodMk_right).coe_nnreal_real
  have hE : Measurable fun p : ((Fin T → U × G) × U) × G =>
      ENNReal.ofReal (hell (shown M j d p.1.1 p.1.2 p.2) (S (p.1.1, p.2))) :=
    measurable_hell hsh (hS.comp (measurable_fst.fst.prodMk measurable_snd)).coe_nnreal_real
  obtain ⟨⟨w, q, -, hw⟩, hlow⟩ := h2 G U (M.key j) (fun z u => M.piece j d (z - M.shift d u)) δ
    (((h.1.2.2.2.1 j).1.comp measurable_prodMk_left).comp hb.snd) hδ hδ1
  have hbest : best M B j d ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (essSup_le_of_ae_le _ (ae_of_all _ (given_le_one h hB j d)))
  rw [pass_eq h hB hj, swap_three (M.playDist B d) (M.key j) M.vol
    (h := fun x u z => ENNReal.ofReal (hell (shown M j d x u z) (S (x, z)))) hE,
    ← lintegral_const_mul' _ _ hbest, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (f := fun z => ENNReal.ofReal (1 / (1 - x)) * (best M B j d * M.low δ j d z))
      ((hlow.const_mul _).const_mul _)]
  refine lintegral_mono_ae ((shown_le h hB j d).mono fun z hz => ?_)
  have hF : Measurable fun u => M.piece j d (z - M.shift d u) * given M B j d (u, z - M.shift d u) :=
    (((measurable_piece h.1 j d).comp hb.snd).mul
      (((measurable_given h hB j).comp measurable_prodMk_left).comp hb)).comp measurable_prodMk_left
  refine (mean_le_of_roots h1 (M.key j) (∫⁻ x, ENNReal.ofReal (S (x, z)) ∂M.playDist B d) hF
    (fun u => ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (given_le_one h hB j d _))) hδ (hw z).1 hx hx1
    (fun u => ?_) fun u => ?_).trans (add_le_add_left (mul_le_mul_right ?_ _) _)
  · rw [← mean_shown]; exact sqrt_mix _ (hPx u z) (hSx z)
  · rw [← mean_shown]
    simp_rw [hell_comm _ (S _ : ℝ)]
    exact sqrt_mix (M.playDist B d) (hSx z) (hPx u z)
  · rw [Parties.low, (hw z).2.1, ← lintegral_const_mul' _ _ hbest]
    exact lintegral_mono_ae (hz.mono fun u hu => (mul_le_mul_right hu _).trans_eq (mul_left_comm _ _ _))

/-- The bound for one party inside a play. -/
theorem step (h1 : WeightedMean) (h2 : Reached) (h : M.Ok) (hB : ∀ i, M.Allowed i (B i)) {j : Fin T}
    (hj : B j = fun _ => univ) {δ x b : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 0 < x) (hx1 : x < 1)
    (hb : ∀ d, ∫⁻ z, M.low δ j d z ∂M.vol ≤ ENNReal.ofReal b) {S : D × (Fin T → U × G) × G → ℝ≥0} (hS : Measurable S) :
    M.pass B ≤ ENNReal.ofReal (1 / (1 - x) * b) * ∫⁻ d, best M B j d ∂M.data +
      ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * M.simError j B S := by
  rw [Test.pass, Test.simError, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left ((measurable_best h hB j).const_mul _)]
  refine lintegral_mono fun d => (step_at h1 h2 h hB hj hδ hδ1 hx hx1 d (hS.comp measurable_prodMk_left)).trans
    (add_le_add_left ?_ _)
  rw [ENNReal.ofReal_mul (by have := sub_pos.2 hx1; positivity), mul_assoc, mul_comm (best M B j d)]
  exact mul_le_mul_right (mul_le_mul_left (hb d) _) _

end LowerBounds.Reject.AnyLaw.Free
