import MoulinTracked.Statement.Rejection
import Refine.MoulinLines.Proof.Splits
/-! # A bound on the game passes along maps that forget a uniform part -/
noncomputable section
namespace Refine.MoulinLines.Transfer
open Common Finset MeasureTheory MoulinTracked.Rejection
open _root_.Moulin.Rejection (Test Shown History)
open scoped ENNReal
variable {Pub Pub' Sec Sec' R A Ω Θ : Type} {m k n t : ℕ} (N : Source Pub Sec m) (f : Pub' → Pub) (g : Sec' → Sec)

/-- The source that reads its parts through f and g. -/
def pull : Source Pub' Sec' m := ⟨fun a b => N.nonce (f a) (g b), N.variance, N.split⟩
theorem fair_pull {T : Test A k} {B : ℝ} : Fair (pull N f g) T B ↔ Fair N T B := ⟨fun h => { h with }, fun h => { h with }⟩

/-! ## One step -/
instance (T : Test A k) (a : A) (x : Pair) : IsFiniteMeasure (attempt N T a x) := ⟨by
  have : IsProbabilityMeasure (noise N) := by unfold noise normal; infer_instance
  simp only [attempt, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ..)⟩⟩
section
variable [MeasurableSpace Θ]
/-- The step that makes the move σ h and draws what it shows from L. -/
def next (L : Move n m A → Measure (Shown k)) (σ : History Θ k t → Move n m A) (h : History Θ k t) :
    Measure (History Θ k (t + 1)) := (L (σ h)).map fun o => (h.1, Fin.snoc h.2 o)
theorem measurable_snoc :
    Measurable fun p : History Θ k t × Shown k => ((p.1.1, Fin.snoc p.1.2 p.2) : History Θ k (t + 1)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (Measurable.of_eval fun i => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
theorem next_apply (L : Move n m A → Measure (Shown k)) (σ h) {S : Set (History Θ k (t + 1))} (hS : MeasurableSet S) :
    next L σ h S = L (σ h) {o | (h.1, Fin.snoc h.2 o) ∈ S} :=
  Measure.map_apply (measurable_snoc.comp measurable_prodMk_left) hS
theorem measurable_next [Countable A] {L : Move n m A → Measure (Shown k)} (hL : ∀ v, SFinite (L v))
    {σ : History Θ k t → Move n m A} (hσ : ∀ v, MeasurableSet {h | σ h = v}) : Measurable (next L σ) := by
  let _ : MeasurableSpace (Move n m A) := ⊤
  have : MeasurableSingletonClass (Move n m A) := ⟨fun _ => trivial⟩
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have : Measurable fun p : History Θ k t × Move n m A => L p.2 {o | (p.1.1, Fin.snoc p.1.2 o) ∈ S} :=
    measurable_from_prod_countable_left fun v => measurable_measure_prodMk_left (ν := L v) (measurable_snoc hS)
  simp only [next_apply _ _ _ hS]
  exact this.comp (measurable_id.prodMk (measurable_to_countable' hσ))
end

variable [MeasurableSpace Ω] [MeasurableSpace Pub] (T : Fin n → Test A k)
/-! ## The secret part -/
theorem history_secret (Z : Environment Ω Pub A n m k) (α β) :
    ∀ t, history (pull N id g) T Z α β t = history N T Z α (fun i => g (β i)) t
  | 0 => rfl
  | t + 1 => by rw [history, history, history_secret Z α β t]; rfl
variable [Fintype Pub] [Fintype Sec]
theorem chance_secret [Fintype Sec'] (hg : Splits g) (Z : Environment Ω Pub A n m k) (S) :
    chance (pull N id g) T Z t S = chance N T Z t S := by
  obtain ⟨c, c0, hc, hs⟩ := (hg.pi (Fin n)).sum
  have e (α) := hs fun β => history N T Z α β t S
  simp only [chance, history_secret, e, hc, ← mul_sum, Nat.cast_mul]
  rw [mul_left_comm, ENNReal.mul_div_mul_left _ _ (by simpa using c0) (ENNReal.natCast_ne_top c)]
theorem bounded_secret [Fintype Sec'] (hg : Splits g) {B₀ D bound cap} :
    Bounded (pull N id g) B₀ D bound cap ↔ Bounded N B₀ D bound cap := by
  simp only [Bounded, fair_pull, chance_secret N g _ hg]

/-! ## The public part -/
variable [MeasurableSpace Pub'] [MeasurableSpace R] [Fintype R] (e : (Fin n → Pub) × R → Fin n → Pub')
/-- The view with the longer public parts, rebuilt from the shorter ones and the further coins. -/
def rebuild (t : ℕ) (h : View (Ω × R) Pub n k t) : View Ω Pub' n k t := ((h.1.1.1, e (h.1.2, h.1.1.2)), h.2)
omit [MeasurableSpace Ω] [MeasurableSpace Pub] [Fintype Pub] [MeasurableSpace Pub'] [MeasurableSpace R] [Fintype R] in
theorem used_rebuild (σ : ∀ t, View Ω Pub' n k t → Move n m A) :
    ∀ t h, used (fun t h => σ t (rebuild e t h)) t h = used σ t (rebuild e t h)
  | 0, _ => rfl
  | t + 1, h => by rw [used, used, used_rebuild σ t]; rfl
variable [MeasurableSingletonClass Pub] [MeasurableSingletonClass R] [Nonempty R] (Z : Environment Ω Pub' A n m k)
omit [Nonempty R] in
theorem measurable_rebuild (t : ℕ) : Measurable (rebuild (Ω := Ω) (k := k) e t) := by
  have := measurable_of_finite e
  unfold rebuild; fun_prop
/-- The environment that draws the forgotten parts itself. -/
def lower : Environment (Ω × R) Pub A n m k where
  coins := (Fintype.card R : ℝ≥0∞)⁻¹ • ∑ r, Z.coins.map fun ω => (ω, r)
  prob := ⟨by
    have := Z.prob
    simp only [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.map_apply measurable_prodMk_right .univ,
      Set.preimage_univ, measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩
  σ t h := Z.σ t (rebuild e t h)
  measurable t v := measurable_rebuild e t (Z.measurable t v)
  once t h i j a hm := by rw [used_rebuild]; exact Z.once t _ i j a hm
omit [Fintype Sec] in
theorem history_lower [Countable A] (he : ∀ α r i, f (e (α, r) i) = α i) (α β) :
    ∀ t, (history N T (lower e Z) α β t).map (rebuild e t) =
      (Fintype.card R : ℝ≥0∞)⁻¹ • ∑ r, history (pull N f id) T Z (e (α, r)) β t
  | 0 => by
    have m1 : Measurable fun ω : Ω × R => (((ω, α), Fin.elim0) : View (Ω × R) Pub n k 0) := by fun_prop
    have m2 := (measurable_rebuild e 0).comp m1
    rw [history, Measure.map_map (measurable_rebuild e 0) m1, lower, Measure.map_smul _ m2.aemeasurable, Measure.map_finset_sum' m2.aemeasurable]
    simp only [Measure.map_map m2 measurable_prodMk_right]; rfl
  | t + 1 => by
    let L (v : Move n m A) : Measure (Shown k) :=
      v.elim (Measure.dirac (0, 0)) fun v => attempt N (T v.1) v.2.2 (N.nonce (α v.1) (β v.1) v.2.1)
    have hL (v) : SFinite (L v) := by cases v <;> (simp only [L, Option.elim]; infer_instance)
    have h2 (r) : history (pull N f id) T Z (e (α, r)) β (t + 1) =
        (history (pull N f id) T Z (e (α, r)) β t).bind (next L (Z.σ t)) := by
      rw [history]; simp only [pull, he]; rfl
    have m1 := measurable_next hL ((lower e Z).measurable t)
    have m2 := measurable_next hL (Z.measurable t)
    change ((history N T (lower e Z) α β t).bind (next L ((lower e Z).σ t))).map _ = _
    ext S hS
    have hS' := measurable_rebuild e (t + 1) hS
    simp only [h2, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.bind_apply hS m2.aemeasurable]
    rw [Measure.map_apply (measurable_rebuild e _) hS, Measure.bind_apply hS' m1.aemeasurable, ← lintegral_finsetSum_measure,
      ← lintegral_smul_measure, ← history_lower he α β t,
      lintegral_map (f := fun h => next L (Z.σ t) h S) ((Measure.measurable_coe hS).comp m2) (measurable_rebuild e t)]
    refine lintegral_congr fun h => ?_
    rw [next_apply _ _ _ hS, next_apply _ _ _ hS']; rfl
theorem chance_lower [Countable A] [Fintype Pub'] (e : (Fin n → Pub) × R ≃ (Fin n → Pub'))
    (he : ∀ α r i, f (e (α, r) i) = α i) {S} (hS : MeasurableSet S) :
    chance (pull N f id) T Z t S = chance N T (lower e Z) t (rebuild e t ⁻¹' S) := by
  have h (α β) := congrArg (· S) (history_lower N f T e Z he α β t)
  simp only [Measure.map_apply (measurable_rebuild e t) hS, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul] at h
  simp only [chance, h, ← mul_sum]
  rw [← e.sum_comp, Fintype.sum_prod_type, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_right_comm,
    sum_congr rfl fun α _ => sum_comm, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inr (by simp)) (.inr (by simp)), mul_assoc]
omit [MeasurableSpace Ω] in
theorem bounded_public [Fintype Pub'] (hf : Splits f) {B₀ D bound cap} (h : Bounded N B₀ D bound cap) :
    Bounded (pull N f id) B₀ D bound cap := fun k hk A Ω _ _ n T B hB Z t Q hc hQ S hS => by
  obtain ⟨R, _, _, e, he⟩ := hf.pi (Fin n)
  let _ : MeasurableSpace R := ⊤
  have : MeasurableSingletonClass R := ⟨fun _ => trivial⟩
  have he α r := congrFun (he α r)
  rw [chance_lower N f T Z e he hS, chance_lower N f _ Z e he hS]
  exact h k hk A (Ω × R) n T B (by simpa only [fair_pull] using hB) (lower e Z) t Q hc
    (fun v => (congrArg card (used_rebuild e Z.σ t v)).trans_le (hQ _)) _ (measurable_rebuild e t hS)
end Refine.MoulinLines.Transfer
