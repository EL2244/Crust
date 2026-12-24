import Pingo.Game.Inner.Ledger.Host
import Pingo.Game.Inner.Ledger.Seats
import JointTest.Proof.LooksSwap
import Pingo.Lasting.Proof.Signer

/-! # Pingo: the exact draws are looks at a probability with measurable kernels -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function MeasureTheory
open Common Coin Relation JointTest JointTest.Proof
open scoped ENNReal
variable {Γ : Family} {r : Row} {A : Mat} {x : Part}

/-- The part of an active signer passes the key check. -/
theorem Facts.active {C : Finset (Party Γ)} {part : Parts Γ} (f : Facts Γ C part) (L : Layout Γ) {j : Place Γ} {n : ℕ}
    (h : Γ.Active n j) : (part (L.S j) (L.team n)).Passes Γ.row :=
  f.passes ⟨_, card_team f.row L n⟩ _ (place_mem_team.2 h)

/-- The rounded direction, the nonce, the score and the radius, given the direction and the radius in reals. -/
def dirOf (z : Glaze.Vec 257 × ℝ) : PMF (Fin 257 → ℤ) := Squares.direction fun t => ⌊2 ^ 80 * z.1 t⌋
def nonceOf (r : Row) (A : Mat) (x : Part) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (z : Glaze.Vec 257 × ℝ) : PMF Nonce :=
  nonceLaw (images A) (x.party r 0) (latentOf O z)
def scoreOf (r : Row) (x : Part) (c : Challenge) (O : Glaze.Vec 257 ≃ₗᵢ[ℝ] Glaze.Vec 257) (z : Glaze.Vec 257 × ℝ) : PMF ℤ :=
  Scores.scoreLaw ((x.party r c).padded (latentOf O z))
def radiusOf (z : Glaze.Vec 257 × ℝ) : PMF ℤ := pure ⌊2 ^ 112 * z.2⌋

theorem measurable_hat : Measurable fun (v : Glaze.Vec 257) (t : Fin 257) => ⌊2 ^ 80 * v t⌋ :=
  Measurable.of_eval fun t => Int.measurable_floor.comp (by fun_prop)
theorem reads_dir' : Reads fun v : Glaze.Vec 257 => Squares.direction fun t => ⌊2 ^ 80 * v t⌋ :=
  reads_of_discrete measurable_hat Squares.direction
theorem reads_dir : Reads dirOf := reads_dir'.comp measurable_fst
theorem reads_nonce (hr : Lasting.OnLine r) (hA : Smooths A) (hx : x.Passes r) (O) : Reads (nonceOf r A x O) := fun y =>
  have h := hr.honest_zero hA hx
  (measurable_nonceLaw h.2.1 h.2.2 (by norm_num) y).comp (Scores.Proof.measurable_latentOf O)
theorem reads_score (c O) : Reads (scoreOf r x c O) := fun n =>
  (Scores.Proof.measurable_scoreLaw n).comp (Measurable.comp (g := (x.party r c).padded)
    (by unfold Glaze.Party.padded; fun_prop) (Scores.Proof.measurable_latentOf O))
theorem reads_radius : Reads radiusOf :=
  reads_of_discrete (f := fun z : Glaze.Vec 257 × ℝ => ⌊2 ^ 112 * z.2⌋) (Int.measurable_floor.comp (by fun_prop)) pure
instance radiusLaw_prob (v : ℤ) : IsProbabilityMeasure (radiusLaw (Scores.shell v)) :=
  Scores.Proof.within'_prob _ (Scores.Proof.shell_lt v)
instance sphere_prob : IsProbabilityMeasure (Glaze.sphereLaw 257) := Glaze.sphereLaw_prob (by norm_num)

/-- The distribution before the nonce is drawn. -/
def joined (μ : Measure (Glaze.Vec 257 × ℝ)) (u σ : ℤ) : Measure (Glaze.Vec 257 × ℝ) :=
  (μ.map Prod.fst).prod (radiusLaw (Scores.shell (Scores.rank u σ)))
instance joined_prob (μ : Measure (Glaze.Vec 257 × ℝ)) [IsProbabilityMeasure μ] (u σ : ℤ) : IsProbabilityMeasure (joined μ u σ) :=
  haveI := (Measure.isProbabilityMeasure_map_iff (μ := μ) measurable_fst.aemeasurable).2 inferInstance
  inferInstanceAs (IsProbabilityMeasure (Measure.prod _ _))
/-- The distribution at the leaf. -/
def fresh : Measure (Glaze.Vec 257 × ℝ) := (Glaze.sphereLaw 257).map (·, 0)
instance fresh_prob : IsProbabilityMeasure fresh := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
theorem commit_eq (tw : Twists) (w : tw.W) (e : Leaf → ℤ) (h : Held) : (exact r tw).commit A x w e h =
    (look (joined h.2 (e .u) (tw.shift w)) (nonceOf r A x (tw.turn w))).map fun y => (y.1, tw.turn w, y.2) := rfl
theorem score_eq (tw : Twists) (c : Challenge) (h : Held) : (exact r tw).score x c h =
    (look h.2 (scoreOf r x c h.1)).map fun y => (y.1, h.1, y.2) := rfl

/-! ## A pending part -/
section Pending
variable {β σ : Type} (p : PMF (β × σ))
theorem mass_given (b : β) (φ : σ → ℝ≥0∞) : p.map Prod.fst b * mean ((given p (·.1 = b)).map Prod.snd) φ =
    mean p fun z => ind (z.1 = b) * φ z.2 := by
  have e : p.map Prod.fst b = p.toOuterMeasure {z | z.1 = b} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  by_cases z : p.toOuterMeasure {z | z.1 = b} = 0
  · rw [e, z, zero_mul]
    refine (ENNReal.tsum_eq_zero.2 fun x => ?_).symm
    by_cases h : x.1 = b
    · exact mul_eq_zero_of_left (by_contra fun n =>
        Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 z) n h) _
    · simp only [ind, if_neg h, zero_mul, mul_zero]
  rw [mean_map, e, mean, mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [given_apply z, ind]
  split_ifs
  · rw [one_mul, ← mul_assoc, mul_left_comm, ENNReal.mul_inv_cancel z (e ▸ PMF.apply_ne_top _ _), mul_one]
  · simp
theorem mean_apartFrom (φ : β → σ → ℝ≥0∞) : mean (apartFrom p) (fun r => mean r.2 (φ r.1)) = mean p fun z => φ z.1 z.2 := by
  rw [apartFrom, mean_map, mean]
  simp only [mass_given]
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => (tsum_eq_single z.1 fun b hb => ?_).trans ?_
  · rw [ind, if_neg hb.symm, zero_mul, mul_zero]
  · rw [ind, if_pos rfl, one_mul]
theorem mem_apartFrom {r : β × PMF σ} (h : r ∈ (apartFrom p).support) : p.map Prod.fst r.1 ≠ 0 ∧
    ∀ φ, p.map Prod.fst r.1 * mean r.2 φ = mean p fun z => ind (z.1 = r.1) * φ z.2 := by
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact ⟨hb, mass_given p b⟩
end Pending
theorem mean_lateCommit (w u) (h : Pending Γ) (φ : Nonce → (Fin 257 → ℤ) × Γ.draws.Held → ℝ≥0∞) :
    mean (lateCommit Γ A x w u h) (fun r => mean r.2 (φ r.1)) =
    mean h fun s => mean (Γ.draws.commit A x w (leafOf s.1 u) s.2) fun y => φ y.1 (s.1, y.2) := by
  simp only [lateCommit, mean_apartFrom, mean_bind, mean_map]
theorem mean_lateScore (c) (h : Pending Γ) (φ : ℤ → (Fin 257 → ℤ) × Γ.draws.Held → ℝ≥0∞) :
    mean (lateScore Γ x c h) (fun r => mean r.2 (φ r.1)) =
    mean h fun s => mean (Γ.draws.score x c s.2) fun n => φ n.1 (s.1, n.2) := by
  simp only [lateScore, mean_apartFrom, mean_bind, mean_map]
end Pingo.Game
