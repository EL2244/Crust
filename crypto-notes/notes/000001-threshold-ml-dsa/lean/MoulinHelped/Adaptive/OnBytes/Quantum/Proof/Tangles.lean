import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.Plan
import MoulinHelped.Proof.LinkPlaceBase
/-! # Equal ciphertexts and equal secrets among all places -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed
open Classical Common Finset Function Shared.Games Moulin.Proof MeasureTheory
open _root_.Adaptive.Tables (Box)
open Quantum.Textbook (pr)
open scoped ENNReal

section
variable {A E C Y : Type} [Fintype A] [Nonempty A] [Fintype E] [Fintype C] [Nonempty C] (φ : E → A → C → Y) {c : ℝ}
theorem pair_rare (h : ∀ e x y, (unif C).toOuterMeasure {m | φ e x m = y} ≤ .ofReal c) {e e' : E} (ne : e' ≠ e) :
    (unif (A × (E → C))).toOuterMeasure {z | φ e z.1 (z.2 e) = φ e' z.1 (z.2 e')} ≤ .ofReal c := by
  rw [← MoulinHelped.Linking.Place.unif_lens (A := A × (E → C)) (fun z => z.2 e) (fun m z => (z.1, update z.2 e m))
    (fun z => by simp) (fun m z => by simp) (fun m m' z => by simp), PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' z, unif (A × (E → C)) z * .ofReal c := ENNReal.tsum_le_tsum fun z => mul_le_mul' le_rfl (by
        rw [PMF.toOuterMeasure_map_apply]
        refine le_of_eq_of_le (congrArg _ ?_) (h e z.1 (φ e' z.1 (z.2 e')))
        ext m; simp [update_of_ne ne])
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem some_pair_rare (c0 : 0 ≤ c) (h : ∀ e x y, pr (unif C) (φ e x · = y) ≤ c) (P : A × (E → C) → Prop)
    (hP : ∀ z, P z → ∃ e e', e' ≠ e ∧ φ e z.1 (z.2 e) = φ e' z.1 (z.2 e')) : pr (unif (A × (E → C))) P ≤ (Fintype.card E : ℝ) ^ 2 * c := by
  have h' e x y : (unif C).toOuterMeasure {m | φ e x m = y} ≤ .ofReal c := by
    refine (ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) c0).2 (h e x y)
    exact ((unif C).toOuterMeasure.mono (Set.subset_univ _)).trans_eq (((unif C).toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  let S (p : E × E) : Set (A × (E → C)) := {z | p.2 ≠ p.1 ∧ φ p.1 z.1 (z.2 p.1) = φ p.2 z.1 (z.2 p.2)}
  calc _ ≤ (unif (A × (E → C))).toOuterMeasure (⋃ p, S p) := measure_mono fun z hz => by
        obtain ⟨e, e', u⟩ := hP z hz; exact Set.mem_iUnion.2 ⟨(e, e'), u⟩
    _ ≤ ∑' p, (unif (A × (E → C))).toOuterMeasure (S p) := measure_iUnion_le _
    _ ≤ ∑' _ : E × E, ENNReal.ofReal c := ENNReal.tsum_le_tsum fun p => by
        by_cases ne : p.2 = p.1
        · have : S p = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hz.1 ne
          rw [this, measure_empty]; exact zero_le
        · exact (measure_mono fun z hz => hz.2).trans (pair_rare φ h' ne)
    _ = _ := by
        rw [tsum_fintype, sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), sq,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; push_cast; rfl
end

variable {G : Setup}
theorem card_spot (k : Kit G) : (Fintype.card (Spot k) : ℝ) = places k := by simp [places]
theorem Spread.nonneg {K : Kem} {c s : ℝ} (h : Spread K c s) : 0 ≤ c ∧ 0 ≤ s :=
  ⟨le_trans ENNReal.toReal_nonneg ((h 0).1 []), le_trans ENNReal.toReal_nonneg ((h 0).2 0)⟩
theorem Spread.ct {K : Kem} {c s : ℝ} (h : Spread K c s) (x : Dig) (y : Bytes) : pr (unif MoulinMajority.Coins) (fun m => (K.enc (K.gen x).1 m).1 = y) ≤ c := by
  have := (h x).1 y
  rwa [pr, PMF.toOuterMeasure_map_apply] at this
theorem Spread.key {K : Kem} {c s : ℝ} (h : Spread K c s) (x : Dig) (y : MoulinMajority.Coins) :
    pr (unif MoulinMajority.Coins) (fun m => (K.enc (K.gen x).1 m).2 = y) ≤ s := by
  have := (h x).2 y
  rwa [pr, PMF.toOuterMeasure_map_apply] at this
theorem few_two (k : Kit G) : (box k).Few 2 := fun pub d x _ => by
  refine (Set.ncard_le_ncard_of_injOn pub.2 (t := {x.1.rtake 1568, (x.1.rdrop 1571).rtake 1568}) (fun e he => ?_)
    (fun e _ e' _ u => d e e' u) (Set.toFinite _)).trans ((Set.ncard_insert_le ..).trans (by simp))
  simpa [tails] using he.2
theorem tangles : Tangles := fun G k c s h => by
  refine ⟨?_, ?_, rfl, few_two k⟩
  · rw [← card_spot]
    unfold Box.twins
    refine @some_pair_rare _ _ _ _ (_) inferInstance (_) (_) inferInstance (fun (e : Spot k) (x : Party G → Dig) m => (k.K.enc (k.K.gen (x e.1.1.2)).1 m).1) _ h.nonneg.1
      (fun e x y => h.ct _ y) _ fun z hz => ?_
    simp only [Box.Distinct, not_forall] at hz
    obtain ⟨e, e', u, ne⟩ := hz
    exact ⟨e, e', fun v => ne v.symm, u⟩
  · rw [← card_spot]
    unfold Box.clashes
    refine @some_pair_rare _ _ _ _ (_) inferInstance (_) (_) inferInstance (fun (e : Spot k) (x : Party G → Dig) m => (k.K.enc (k.K.gen (x e.1.1.2)).1 m).2) _ h.nonneg.2
      (fun e x y => h.key _ y) _ fun z hz => ?_
    obtain ⟨e, e', ne, u⟩ := hz
    exact ⟨e, e', ne, u.symm⟩
end MoulinHelped.Adaptive.OnBytes.Superposed
