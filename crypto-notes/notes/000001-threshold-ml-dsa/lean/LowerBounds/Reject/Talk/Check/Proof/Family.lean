import LowerBounds.Reject.Talk.Check.Statement
import LowerBounds.Reject.Talk.Check.Proof.Boxes
import LowerBounds.Reject.Talk.Proof.Bound
/-! # A check on the responses, at fixed data

Each box of the open set around the check joins the transcript as one more message. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω : Type} [MeasurableSpace D] [MeasurableSpace Ω]

variable {S : Setting T R n J D Ω}

/-- The parties' responses to the challenge `c`. -/
def resp (S : Setting T R n J D Ω) (c : Matrix (Fin n) (Fin n) ℝ) (x : Fin T → Hold R n Ω) (i : Fin T) : Vec R n :=
  (x i).1.2 + S.gauss.mul c (x i).1.1

theorem measurable_one_resp (c : Matrix (Fin n) (Fin n) ℝ) : Measurable fun s : State R n => s.2 + S.gauss.mul c s.1 :=
  measurable_snd.add ((S.gauss.measurable_mul c).comp measurable_fst)

theorem measurable_resp (c : Matrix (Fin n) (Fin n) ℝ) : Measurable (resp S c) :=
  Measurable.of_eval fun i => (measurable_one_resp c).comp (measurable_pi_apply i).fst

theorem resp_update (c : Matrix (Fin n) (Fin n) ℝ) (x : Fin T → Hold R n Ω) (j : Fin T) (u z : Vec R n) (ω : Ω) :
    resp S c (update x j ((u, z - S.gauss.mul c u), ω)) = update (resp S c x) j z := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [resp]
  · simp [resp, update_of_ne hi]

theorem density_and (c : Matrix (Fin n) (Fin n) ℝ) (j : Fin T) (E : (Fin T → Hold R n Ω) → Prop)
    (p : (Fin T → Vec R n) → Prop) [∀ y, Decidable (p y)] (x : Fin T → Hold R n Ω) (u z : Vec R n) :
    S.density j c (fun s => S.coins j {ω | E (update x j (s, ω)) ∧ p (resp S c (update x j (s, ω)))}) u z =
      S.gauss.pieceDensity j (z - S.gauss.mul c u) * if p (update (resp S c x) j z) then
        (S.coins j {ω | E (update x j ((u, z - S.gauss.mul c u), ω))}).toReal else 0 := by
  simp only [Setting.density, resp_update]
  split_ifs with hp <;> simp [hp]

/-- The errors of one party over the boxes of one transcript. -/
theorem error_holds (hS : S.Ok) (h : S.gauss.PiecesOk) (c : Matrix (Fin n) (Fin n) ℝ) (j : Fin T) {W : Type}
    (box : W → (Fin T → Vec R n) → Prop) [∀ w y, Decidable (box w y)] (hu : ∀ w w' y, box w y → box w' y → w = w')
    {C O : Set (Fin T → Vec R n)} (hO : ∀ y, y ∈ O ↔ ∃ w, box w y) (hN : MeasurableSet (O \ C))
    (E : (Fin T → Hold R n Ω) → Prop) (G : (Fin T → Hold R n Ω) × Vec R n → ℝ) :
    ∑' w, ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (S.density j c (fun s => S.coins j
        {ω | E (update x j (s, ω)) ∧ box w (resp S c (update x j (s, ω)))}) u z)
        (if box w (update (resp S c x) j z) then G (x, z) else 0)) ∂volume ∂S.gauss.keyDist j ∂S.play ≤
      (∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (S.density j c (fun s => S.coins j
        {ω | E (update x j (s, ω)) ∧ resp S c (update x j (s, ω)) ∈ C}) u z) (G (x, z)))
          ∂volume ∂S.gauss.keyDist j ∂S.play) + fresh S.gauss c j S.play (resp S c) (O \ C) := by
  classical
  have := hS.2.1 j
  simp only [fun w => density_and (S := S) c j E (box w), density_and (S := S) c j E (· ∈ C)]
  exact error_boxes S.gauss c j S.play h (measurable_resp c) box hu hO hN
    (fun x u z => (S.coins j {ω | E (update x j ((u, z - S.gauss.mul c u), ω))}).toReal)
    (fun x u z => ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩) G

/-- The bound for one challenge and a countable family of disjoint products of sides, each with a check on the
responses. -/
theorem family_le (hS : S.Ok) (c : Matrix (Fin n) (Fin n) ℝ) (h : S.gauss.PiecesOk) {τ K κ η : ℝ} {w : Fin R → ℝ}
    (hτ : 0 < τ) (hc1 : n * τ ≤ ∑ a, ∑ b, c a b ^ 2)
    (hc2 : ∀ v : Fin n → ℝ, ∑ b, (∑ a, c a b * v a) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2) (hw : Weights n τ w)
    (hs : ∀ j r, 0 < w r → S.spread j r ≠ 0) (hK : 0 < K) (hκ : 0 < κ) (hκ2 : κ ≤ 2) (hη : 0 < η)
    {V : Type} [Countable V] (E : V → (Fin T → Hold R n Ω) → Prop) (hdis : ∀ v v' x, E v x → E v' x → v = v')
    (a : V → Prop) (A : V → Fin T → Set (Hold R n Ω)) (hA : ∀ v i, MeasurableSet (A v i))
    (hE : ∀ v x, E v x ↔ a v ∧ ∀ i, x i ∈ A v i) (C : V → Set (Fin T → Vec R n)) (hC : ∀ v, MeasurableSet (C v))
    {G : Fin T → V → (Fin T → Hold R n Ω) × Vec R n → ℝ} (hG : ∀ j v, Measurable (G j v)) :
    ∑' v, S.play {x | E v x ∧ resp S c x ∈ C v} ≤ ∏ j, ENNReal.ofReal ((1 + η) * S.gauss.kept j τ K κ w) +
      ∑ j, ∑' v, ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2) * ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal
        (hell (S.density j c (fun s => S.coins j {ω | E v (update x j (s, ω)) ∧ resp S c (update x j (s, ω)) ∈ C v}) u z)
          (G j v (x, z))) ∂volume ∂S.gauss.keyDist j ∂S.play := by
  classical
  have := Setting.prob_play hS
  set lam := ENNReal.ofReal ((1 + 1 / η) * (1 + √(rarity K)) ^ 2)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  obtain ⟨δ', h0, hsum⟩ := ENNReal.exists_pos_sum_of_countable (ε := δ / lam)
    (ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hδ.ne', ENNReal.ofReal_ne_top⟩) V
  choose O hCO hO _ hsmall using fun v => (hC v).exists_isOpen_sdiff_lt (μ := ∑ j, fresh S.gauss c j S.play (resp S c))
    (measure_ne_top _ _)
    (ε := δ' v) (by exact_mod_cast (h0 v).ne')
  choose b Bx hB hu hbox using fun v => exists_boxes (hO v)
  let box := fun v w (y : Fin T → Vec R n) => b v w ∧ ∀ i, y i ∈ Bx v w i
  have hbm : ∀ v w, MeasurableSet {y | box v w y} := fun v w => by
    simp only [box, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => measurable_pi_apply i (hB v w i))
  have main := Setting.family_le hS c h hτ hc1 hc2 hw hs hK hκ hκ2 hη (V := V × Σ r : ℕ, Fin r → Fin T → ℕ)
    (fun p x => E p.1 x ∧ box p.1 p.2 (resp S c x))
    (by
      rintro ⟨v, w⟩ ⟨v', w'⟩ x h1 h2
      obtain rfl : v = v' := hdis _ _ x h1.1 h2.1
      exact congrArg _ (hu v w w' _ h1.2 h2.2))
    (fun p => a p.1 ∧ b p.1 p.2) (fun p i => A p.1 i ∩ {y | y.1.2 + S.gauss.mul c y.1.1 ∈ Bx p.1 p.2 i})
    (fun p i => (hA p.1 i).inter (((measurable_one_resp c).comp measurable_fst) (hB p.1 p.2 i)))
    (fun p x => by
      simp only [hE, box, Set.mem_inter_iff, forall_and]
      exact and_and_and_comm)
    (G := fun j p q => if box p.1 p.2 (update (resp S c q.1) j q.2) then G j p.1 q else 0)
    fun j p => Measurable.ite ((measurable_update'.comp (((measurable_resp c).comp measurable_fst).prodMk
      measurable_snd)) (hbm p.1 p.2)) (hG j p.1) measurable_const
  rw [ENNReal.tsum_prod'] at main
  refine (ENNReal.tsum_le_tsum fun v => le_trans (measure_mono fun x hx => ?_) (measure_iUnion_le _)).trans
    (main.trans ?_)
  · obtain ⟨w, hw⟩ := (hbox v _).1 (hCO v hx.2)
    exact Set.mem_iUnion.2 ⟨w, hx.1, hw⟩
  rw [add_assoc]
  refine add_le_add_right ?_ _
  refine (sum_le_sum fun j _ => (ENNReal.tsum_prod'.trans_le (ENNReal.tsum_le_tsum fun v =>
    ENNReal.tsum_mul_left.trans_le (mul_le_mul_right (error_holds hS h c j (box v) (hu v) (hbox v)
      ((hO v).measurableSet.diff (hC v)) (E v) (G j v)) lam)))).trans ?_
  simp_rw [mul_add, ENNReal.tsum_add, sum_add_distrib]
  refine add_le_add_right ?_ _
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp_rw [← mul_sum, ← Measure.finsetSum_apply]
  rw [ENNReal.tsum_mul_left]
  exact (mul_le_mul_right ((ENNReal.tsum_le_tsum fun v => (hsmall v).le).trans hsum.le) _).trans ENNReal.mul_div_le

end LowerBounds.Reject.Talk.Check
