import LowerBounds.Reject.AnyLaw.Shares.Witness.Turns
/-! # The chance of a pass and the error of local tests on any sharing

Only the distribution of each part alone enters. If no key part lets a signer keep with a chance above `g`, and each keeps
with a mean chance of at least `g - η`, then all keep with a chance of at least `g^(T-1) (g - T η)`. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Witness
open MeasureTheory ProbabilityTheory Real Function Set
open LowerBounds.Reject.Gauss (Vec State hell)
open LowerBounds.Reject.Talk (uniform others keeps)
open scoped ENNReal NNReal InnerProductSpace

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

/-- The chance that signer `i` keeps, given its part `u` of the key. -/
def kept (S : Talk.Setting T R n 1 D ℝ) (keep : Fin T → D → State R n → ℝ) (i : Fin T) (d : D) (u : Vec R n) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (keep i d (u, y)) ∂S.gauss.pieceDist i

/-- What the signers hold, as states and coins. -/
def held (ρ : Fin R → ℝ) (k : Fin T → Space M) (E : Material R n M) (x : Fin T → Vec R n × ℝ) : Fin T → Talk.Hold R n ℝ :=
  fun i => ((along ρ (k i) E, (x i).1), (x i).2)

variable {S : Talk.Setting T R n 1 D ℝ} {ρ : Fin R → ℝ} {k ω : Fin T → Space M} {keep : Fin T → D → State R n → ℝ}

theorem measurable_held : Measurable fun p : Material R n M × (Fin T → Vec R n × ℝ) => held ρ k p.1 p.2 :=
  Measurable.of_eval fun i => (((measurable_along ρ (k i)).comp measurable_fst).prodMk
    ((measurable_pi_apply i).comp measurable_snd).fst).prodMk ((measurable_pi_apply i).comp measurable_snd).snd

theorem measurable_kept (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (i : Fin T) (d : D) :
    Measurable (kept S keep i d) :=
  Measurable.lintegral_prod_right' (f := fun s : State R n => ENNReal.ofReal (keep i d s))
    ((hk i).comp measurable_prodMk_left).ennreal_ofReal

theorem side (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (h1 : ∀ j d s, keep j d s ≤ 1) (i : Fin T)
    (d : D) (u : Vec R n) : MeasurableSet {p : Vec R n × ℝ | p.2 ≤ keep i d (u, p.1)} ∧
      (S.gauss.pieceDist i).prod uniform {p | p.2 ≤ keep i d (u, p.1)} = kept S keep i d u := by
  have hm : MeasurableSet {p : Vec R n × ℝ | p.2 ≤ keep i d (u, p.1)} :=
    measurableSet_le measurable_snd ((hk i).comp (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))
  exact ⟨hm, by rw [Measure.prod_apply hm]; exact lintegral_congr fun y => Talk.uniform_le (h1 i d (u, y))⟩

theorem play_turns (h : S.gauss.PiecesOk) (d : D) :
    (turns S ρ k ω keep).play d = Measure.pi fun j => (S.gauss.pieceDist j).prod uniform := by
  simp only [Protocol.play, pieceDist_turns h]; rfl

theorem pass_turns (h : S.gauss.PiecesOk) (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2)
    (h1 : ∀ j d s, keep j d s ≤ 1) : (turns S ρ k ω keep).pass =
      ∫⁻ d, ∫⁻ E, ∏ i, kept S keep i d (along ρ (k i) E) ∂material R n M ∂S.data := by
  refine lintegral_congr fun d => lintegral_congr fun E => ?_
  have e : {x | ∃ tr, (turns S ρ k ω keep).Passes d E x tr} =
      univ.pi fun i => {p : Vec R n × ℝ | p.2 ≤ keep i d (along ρ (k i) E, p.1)} := by
    ext x; simp [passes_turns]
  rw [e, play_turns h]
  simp only [turns, ENNReal.coe_one, lintegral_one, Measure.restrict_apply_univ, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (side hk h1 i d _).2

theorem mean_others (hk : ∀ j, Measurable fun p : D × State R n => keep j p.1 p.2) (h1 : ∀ j d s, keep j d s ≤ 1)
    (j : Fin T) (d : D) (E : Material R n M) : ∫⁻ x, ENNReal.ofReal (others keep j d (held ρ k E x))
      ∂(Measure.pi fun j => (S.gauss.pieceDist j).prod uniform) =
      ∏ i ∈ Finset.univ.erase j, kept S keep i d (along ρ (k i) E) := by
  classical
  set A : Fin T → Set (Vec R n × ℝ) := fun i => if i = j then univ else {p | p.2 ≤ keep i d (along ρ (k i) E, p.1)}
  have e : (fun x => ENNReal.ofReal (others keep j d (held ρ k E x))) = (univ.pi A).indicator 1 := by
    funext x
    have : x ∈ univ.pi A ↔ ∀ i, i ≠ j → held ρ k E x i ∈ keeps keep i d := by
      simp only [mem_pi, mem_univ, true_imp_iff]
      exact forall_congr' fun i => by by_cases hi : i = j <;> simp [A, hi, keeps, held]
    by_cases hx : ∀ i, i ≠ j → held ρ k E x i ∈ keeps keep i d
    · rw [indicator_of_mem (this.2 hx), others, if_pos hx]; simp
    · rw [indicator_of_notMem (mt this.1 hx), others, if_neg hx]; simp
  rw [e, lintegral_indicator_one (MeasurableSet.univ_pi fun i => by
    simp only [A]; split_ifs; exacts [.univ, (side (S := S) hk h1 i d _).1]),
    Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [A, if_pos rfl, measure_univ, one_mul]
  exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi), (side hk h1 i d _).2]

theorem density_turns (h0 : ∀ j d s, 0 ≤ keep j d s) (h1 : ∀ j d s, keep j d s ≤ 1) (j : Fin T) (d : D)
    (E : Material R n M) (x : Fin T → Vec R n × ℝ) (tr : List Bool) (z : Vec R n) :
    (turns S ρ k ω keep).density j d E x tr z = if tr = List.replicate T true then others keep j d (held ρ k E x) *
      (S.gauss.pieceDensity j (z - S.gauss.mul (S.chal d 0) (along ρ (k j) E)) *
        keep j d (along ρ (k j) E, z - S.gauss.mul (S.chal d 0) (along ρ (k j) E))) else 0 := by
  have es : (turns S ρ k ω keep).shift j d E = S.gauss.mul (S.chal d 0) (along ρ (k j) E) := rfl
  rw [Protocol.density, es]
  generalize z - S.gauss.mul (S.chal d 0) (along ρ (k j) E) = y
  have e : ∀ c, (∀ i, (update x j (y, c) i).2 ≤ keep i d (along ρ (k i) E, (update x j (y, c) i).1)) ↔
      (∀ i, i ≠ j → held ρ k E x i ∈ keeps keep i d) ∧ c ≤ keep j d (along ρ (k j) E, y) := fun c =>
    ⟨fun h => ⟨fun i hi => by have := h i; rwa [update_of_ne hi] at this, by simpa only [update_self] using h j⟩,
      fun h i => by
        by_cases hi : i = j
        · subst hi; simpa only [update_self] using h.2
        · rw [update_of_ne hi]; exact h.1 i hi⟩
  simp only [passes_turns, e, others]
  change ((S.gauss.pieceDensity j y).toNNReal : ℝ) * (uniform.real _ * ((1 : ℝ≥0) : ℝ)) = _
  rw [Real.coe_toNNReal _ (S.gauss.pieceDensity_nonneg j _), NNReal.coe_one, mul_one]
  split_ifs with ht hx
  · simp only [ht, true_and, iff_true_intro hx, one_mul]
    rw [Measure.real, Talk.uniform_le (h1 j d _), ENNReal.toReal_ofReal (h0 j d _)]
  · simp [hx]
  · simp [ht]

theorem others_off (hd : ∀ i j, i ≠ j → ⟪k i, ω j⟫_ℝ = 0) (j : Fin T) (d : D) (E : Material R n M)
    (x : Fin T → Vec R n × ℝ) : others keep j d (held ρ k (fun rk => E rk - ⟪ω j, E rk⟫_ℝ • ω j) x) =
      others keep j d (held ρ k E x) := by
  have e : ∀ i, i ≠ j → held ρ k (fun rk => E rk - ⟪ω j, E rk⟫_ℝ • ω j) x i = held ρ k E x i := fun i hi => by
    have : along ρ (k i) (fun rk => E rk - ⟪ω j, E rk⟫_ℝ • ω j) = along ρ (k i) E := funext fun rk => by
      simp only [along, inner_sub_right, real_inner_smul_right, hd i j hi, mul_zero, sub_zero]
    simp only [held, this]
  have : (∀ i, i ≠ j → held ρ k (fun rk => E rk - ⟪ω j, E rk⟫_ℝ • ω j) x i ∈ keeps keep i d) ↔
      ∀ i, i ≠ j → held ρ k E x i ∈ keeps keep i d := forall_congr' fun i => forall_congr' fun hi => by rw [e i hi]
  unfold others
  by_cases hx : ∀ i, i ≠ j → held ρ k E x i ∈ keeps keep i d
  · rw [if_pos hx, if_pos (this.2 hx)]
  · rw [if_neg hx, if_neg (mt this.1 hx)]

end LowerBounds.Reject.AnyLaw.Shares.Witness
