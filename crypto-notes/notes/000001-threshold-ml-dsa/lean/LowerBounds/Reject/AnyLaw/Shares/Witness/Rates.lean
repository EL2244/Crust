import LowerBounds.Reject.AnyLaw.Shares.Witness.Local
import LowerBounds.Reject.Gauss.Proof.Local
/-! # Local tests on any sharing are key-free and pass often -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell)
open LowerBounds.Reject.Talk (uniform others keeps)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]
  {S : Talk.Setting T R n 1 D ℝ} {ρ : Fin R → ℝ} {k ω : Fin T → Space M} {keep : Fin T → D → State R n → ℝ}

instance : IsProbabilityMeasure (material R n M) := by unfold material; infer_instance

theorem lintegral_along (hρ : ∀ j r, S.spread j r ^ 2 = (‖k j‖ * ρ r) ^ 2) (j : Fin T) {f : Vec R n → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ E, f (along ρ (k j) E) ∂material R n M = ∫⁻ u, f u ∂S.gauss.keyDist j := by
  rw [← lintegral_map hf (measurable_along ρ (k j)), map_along ρ (S.spread j) (k j) (hρ j)]; rfl

theorem prod_erase_le {m : Fin T → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ i, m i ≤ c) (j : Fin T) :
    ∏ i ∈ univ.erase j, m i ≤ c ^ (T - 1) :=
  (prod_le_pow_card _ _ c fun i _ => h i).trans_eq (by rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin])

/-- All keep with a chance of at least `g^(T-1) (g - T η)`. -/
theorem le_pass (hS : S.Ok) (h : S.gauss.PiecesOk) (hρ : ∀ j r, S.spread j r ^ 2 = (‖k j‖ * ρ r) ^ 2)
    (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (h1 : ∀ j d s, keep j d s ≤ 1) {g η : ℝ} (hg : 0 ≤ g)
    (hη : 0 ≤ η) (hT : 0 < T) (hup : ∀ j d u, kept S keep j d u ≤ ENNReal.ofReal g)
    (hlow : ∀ j d, ENNReal.ofReal (g - η) ≤ ∫⁻ s, ENNReal.ofReal (keep j d s) ∂S.gauss.stateDist j) :
    ENNReal.ofReal (g ^ (T - 1) * (g - T * η)) ≤ (turns S ρ k ω keep).pass := by
  have := hS.1
  rw [pass_turns h hk h1]
  refine le_trans (by simp) (lintegral_mono (f := fun _ => ENNReal.ofReal (g ^ (T - 1) * (g - T * η))) fun d => ?_)
  have hm : ∀ i, Measurable fun E : Material R n M => kept S keep i d (along ρ (k i) E) := fun i =>
    (measurable_kept hk i d).comp (measurable_along ρ (k i))
  have gap : ∀ j, ∫⁻ E, ENNReal.ofReal g - kept S keep j d (along ρ (k j) E) ∂material R n M ≤ ENNReal.ofReal η := fun j => by
    have e : ∫⁻ E, kept S keep j d (along ρ (k j) E) ∂material R n M =
        ∫⁻ s, ENNReal.ofReal (keep j d s) ∂S.gauss.stateDist j := by
      rw [lintegral_along hρ j (measurable_kept hk j d)]
      exact (lintegral_prod (fun s : State R n => ENNReal.ofReal (keep j d s))
        ((hk j).comp measurable_prodMk_left).ennreal_ofReal.aemeasurable).symm
    rw [lintegral_sub (hm j) (ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => ENNReal.ofReal g) fun E =>
      hup j d _)) (ae_of_all _ fun E => hup j d _), lintegral_const, measure_univ, mul_one, e, tsub_le_iff_left]
    refine le_trans ?_ (add_le_add_left (hlow j d) _)
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  have hs : ∀ j, Measurable fun E : Material R n M => ENNReal.ofReal g - kept S keep j d (along ρ (k j) E) := fun j =>
    measurable_const.sub (hm j)
  have main : ENNReal.ofReal g ^ T ≤ ∫⁻ E, ∏ i, kept S keep i d (along ρ (k i) E) ∂material R n M +
      T * (ENNReal.ofReal η * ENNReal.ofReal g ^ (T - 1)) := by
    calc _ = ∫⁻ _, ∏ _i : Fin T, ENNReal.ofReal g ∂material R n M := by simp
      _ ≤ ∫⁻ E, ∏ i, kept S keep i d (along ρ (k i) E) + ∑ j, (ENNReal.ofReal g - kept S keep j d (along ρ (k j) E)) *
          ENNReal.ofReal g ^ (T - 1) ∂material R n M := lintegral_mono fun E =>
        (Gauss.prod_le_prod_add univ _ _).trans (add_le_add_right (sum_le_sum fun j _ =>
          mul_le_mul_right (prod_erase_le (fun _ => le_rfl) j) _) _)
      _ ≤ _ := by
        rw [lintegral_add_left (Finset.measurable_prod _ fun i _ => hm i),
          lintegral_finsetSum _ fun j _ => (hs j).mul_const _]
        refine add_le_add_right ((sum_le_sum (g := fun _ => ENNReal.ofReal η * ENNReal.ofReal g ^ (T - 1)) fun j _ =>
          ?_).trans_eq (by simp)) _
        rw [lintegral_mul_const _ (hs j)]
        exact mul_le_mul_left (gap j) _
  have e : g ^ (T - 1) * (g - T * η) = g ^ T - T * (η * g ^ (T - 1)) := by
    obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [e, ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, ENNReal.ofReal_pow hg,
    ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_mul hη, ENNReal.ofReal_pow hg, ENNReal.ofReal_natCast]
  exact main

/-- The simulation outputs `g` times the piece's density where the others keep. It errs by at most `g^(T-1) e`. -/
theorem keyFree_turns (hS : S.Ok) (h : S.gauss.PiecesOk) (hρ : ∀ j r, S.spread j r ^ 2 = (‖k j‖ * ρ r) ^ 2)
    (hd : ∀ i j, i ≠ j → ⟪k i, ω j⟫_ℝ = 0) (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2)
    (h0 : ∀ j d s, 0 ≤ keep j d s) (h1 : ∀ j d s, keep j d s ≤ 1) {g e ε : ℝ}
    (hup : ∀ j d u, kept S keep j d u ≤ ENNReal.ofReal g)
    (herr : ∀ j d, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (S.gauss.pieceDensity j (z - S.gauss.mul (S.chal d 0) u) *
      keep j d (u, z - S.gauss.mul (S.chal d 0) u)) (g * S.gauss.pieceDensity j z)) ∂volume ∂S.gauss.keyDist j ≤
        ENNReal.ofReal e)
    (he : ENNReal.ofReal g ^ (T - 1) * ENNReal.ofReal e ≤ ENNReal.ofReal ε * (turns S ρ k ω keep).pass) :
    (turns S ρ k ω keep).KeyFree ε := fun j => by
  have := hS.1
  have ho : Measurable fun p : D × Material R n M × (Fin T → Vec R n × ℝ) => others keep j p.1 (held ρ k p.2.1 p.2.2) :=
    (Talk.measurable_others hk j).comp (measurable_fst.prodMk (measurable_held.comp measurable_snd))
  refine ⟨fun tr p => if tr = List.replicate T true then
    (others keep j p.1 (held ρ k p.2.1 p.2.2.1) * (g * S.gauss.pieceDensity j p.2.2.2)).toNNReal else 0, fun tr => ?_,
    le_trans ?_ he⟩
  · beta_reduce
    split_ifs
    · exact ((ho.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))).mul
        (((S.gauss.measurable_pieceDensity j).comp measurable_snd.snd.snd).const_mul g)).real_toNNReal
    · exact measurable_const
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal g ^ (T - 1) * ENNReal.ofReal e) fun d => ?_).trans_eq
    (by change ∫⁻ _, _ ∂S.data = _; simp)
  set f : Vec R n → ℝ≥0∞ := fun u => ∫⁻ z, ENNReal.ofReal (hell (S.gauss.pieceDensity j (z - S.gauss.mul (S.chal d 0) u) *
    keep j d (u, z - S.gauss.mul (S.chal d 0) u)) (g * S.gauss.pieceDensity j z))
  have hb := (S.gauss.measurable_back (S.chal d 0)).comp measurable_swap
  have hf : Measurable f := Measurable.lintegral_prod_right' (ν := volume) (Gauss.measurable_hell
    (((S.gauss.measurable_pieceDensity j).comp hb.snd).mul ((hk j).comp (measurable_const.prodMk hb)))
    (((S.gauss.measurable_pieceDensity j).comp measurable_snd).const_mul g))
  have hod : Measurable fun p : (Fin T → Vec R n × ℝ) × Material R n M =>
      ENNReal.ofReal (others keep j d (held ρ k p.2 p.1)) :=
    (ho.comp (measurable_const.prodMk measurable_swap)).ennreal_ofReal
  have ex : ∀ x E, ∑' tr, ∫⁻ z, ENNReal.ofReal (hell ((turns S ρ k ω keep).density j d E x tr z)
      ((if tr = List.replicate T true then (others keep j d (held ρ k (fun rk => E rk - ⟪ω j, E rk⟫_ℝ • ω j) x) *
        (g * S.gauss.pieceDensity j z)).toNNReal else 0 : ℝ≥0) : ℝ)) =
      ENNReal.ofReal (others keep j d (held ρ k E x)) * f (along ρ (k j) E) := fun x E => by
    rw [tsum_eq_single (List.replicate T true) fun tr ht => by simp [density_turns h0 h1, ht, hell],
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [density_turns h0 h1, if_pos rfl, if_pos rfl, Covariance.hell_toNNReal, others_off hd,
      Gauss.hell_mul (Talk.others_nonneg j d _), ENNReal.ofReal_mul (Talk.others_nonneg j d _)]
  refine (lintegral_congr fun x => lintegral_congr (ex x)).trans_le ?_
  rw [play_turns h, lintegral_lintegral_swap (hod.mul (hf.comp ((measurable_along ρ (k j)).comp measurable_snd))).aemeasurable]
  refine (lintegral_mono (g := fun E => ENNReal.ofReal g ^ (T - 1) * f (along ρ (k j) E)) fun E => ?_).trans ?_
  · beta_reduce
    have hx : Measurable fun x => ENNReal.ofReal (others keep j d (held ρ k E x)) :=
      Measurable.of_uncurry_right (f := fun x E => ENNReal.ofReal (others keep j d (held ρ k E x))) hod
    rw [lintegral_mul_const _ hx, mean_others hk h1]
    exact mul_le_mul_left (prod_erase_le (fun i => hup i d _) j) _
  · have hE : Measurable fun E : Material R n M => f (along ρ (k j) E) := hf.comp (measurable_along ρ (k j))
    rw [lintegral_const_mul _ hE, lintegral_along hρ j hf]
    exact mul_le_mul_right (herr j d) _

end LowerBounds.Reject.AnyLaw.Shares.Witness
