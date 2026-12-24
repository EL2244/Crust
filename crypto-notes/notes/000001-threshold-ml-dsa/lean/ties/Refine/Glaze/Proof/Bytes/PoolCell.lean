import Refine.Glaze.Proof.Bytes.TapeHop
import Refine.Glaze.Proof.Bytes.Mean
import Refine.Glaze.Proof.Game.Spool
/-! # Two laws of tapes -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup} {α β : Type}
open scoped ENNReal

section
variable {ι : Type} {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
theorem map_one {C : Type} {U : C → Type} [∀ c, MeasurableSpace (U c)] (l : (c : C) → Measure (U c)) [∀ c, IsProbabilityMeasure (l c)]
    (φ : (c : C) → ((i : ι) → X i) → U c) (m : ∀ c, Measurable (φ c)) (D : C → Set ι) (r : ∀ c f f', (∀ i ∈ D c, f i = f' i) → φ c f = φ c f')
    (ap : ∀ c d, c ≠ d → Disjoint (D c) (D d)) (law : ∀ c, (Measure.infinitePi μ).map (φ c) = l c) :
    (Measure.infinitePi μ).map (fun f c => φ c f) = Measure.infinitePi l := by
  have up {γ : Type} [MeasurableSpace γ] {ψ : ((i : ι) → X i) → γ} (h : Measurable ψ) :
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).map (fun p => ψ p.1) = (Measure.infinitePi μ).map ψ := by
    conv_rhs => rw [← Measure.fst_prod (μ := Measure.infinitePi μ) (ν := Measure.infinitePi μ), Measure.fst, Measure.map_map h measurable_fst]
    rfl
  rw [← up (Measurable.of_eval m)]
  exact Cells.map_cells μ μ l (fun c p => φ c p.1) (fun c => (m c).comp measurable_fst) D (fun _ => ∅) (fun c p p' e _ => r c _ _ e)
    (fun c d n => ⟨ap c d n, Set.disjoint_empty _⟩) fun c => (up (m c)).trans (law c)
/-- What reads the coordinates in D is independent of what reads the others. -/
theorem lintegral_split {W T : Type} [MeasurableSpace W] [MeasurableSpace T] (ν : Measure W) [IsProbabilityMeasure ν] (D : Set ι)
    (F : (((i : ι) → X i) × W) × T → ℝ≥0∞) (hF : Measurable F) (τ : ((i : ι) → X i) → T) (hτ : Measurable τ)
    (rτ : ∀ f f', (∀ i ∈ D, f i = f' i) → τ f = τ f') (rF : ∀ f f' w s, (∀ i ∉ D, f i = f' i) → F ((f, w), s) = F ((f', w), s)) :
    ∫⁻ t, F (t, τ t.1) ∂(Measure.infinitePi μ).prod ν = ∫⁻ s, ∫⁻ t, F (t, s) ∂(Measure.infinitePi μ).prod ν ∂(Measure.infinitePi μ).map τ := by
  have G : Measurable fun t : ((i : ι) → X i) × W => F (t, τ t.1) := hF.comp (measurable_id.prodMk (hτ.comp measurable_fst))
  rw [lintegral_map hF.lintegral_prod_left' hτ, lintegral_prod _ G.aemeasurable]
  conv_lhs => rw [← Cells.map_mix μ D]
  rw [lintegral_map G.lintegral_prod_right' (Cells.measurable_mix D)]
  refine (lintegral_prod _ (G.lintegral_prod_right'.comp (Cells.measurable_mix D)).aemeasurable).trans (lintegral_congr fun a => ?_)
  refine Eq.trans (lintegral_congr fun b => lintegral_congr fun w => ?_)
    (lintegral_prod _ (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm
  show F ((Cells.mix D (a, b), w), τ (Cells.mix D (a, b))) = F ((b, w), τ a)
  rw [rτ (Cells.mix D (a, b)) a fun i hi => if_pos hi, rF (Cells.mix D (a, b)) b w _ fun i hi => if_neg hi]
end
theorem map_toPMF {Ω γ : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Tape₇ Y} (hf : Measurable f)
    [IsProbabilityMeasure (μ.map f)] (π : Tape₇ Y → γ) (v : γ) : (μ.map f).toPMF.map π v = μ {ω | π (f ω) = v} := by
  letI : MeasurableSpace γ := ⊤
  rw [← PMF.toMeasure_apply_singleton _ _ (show MeasurableSet {v} from trivial), ← PMF.toMeasure_map _ _ measurable_from_top,
    Measure.toPMF_toMeasure, Measure.map_apply measurable_from_top MeasurableSpace.measurableSet_top,
    Measure.map_apply hf MeasurableSpace.measurableSet_top]
  rfl

/-! ## The tape of a stream -/
theorem law_vals (B : ℕ) : Law (pooled B (B * Y.ρ.K)) (valsLaw Y B) := law_pooled B _
def tapeIn (f : Flow) : Tape₇ Y := ⟨fun B => ((pooled B (B * Y.ρ.K) f 0).map (·.1)).getD 0, string Y.L f 0⟩
theorem measurable_tapeIn : Measurable (tapeIn (Y := Y)) := by
  have up : Measurable fun (f : Flow) (_ : Spot) => f := Measurable.of_eval fun _ => measurable_id
  refine measurable_to_countable' fun t => ?_
  rw [show tapeIn ⁻¹' {t} = (⋂ B : Fin (2 ^ 16), (fun (f : Flow) (_ : Spot) => f) ⁻¹' {h | readAt default (pooled B (B * Y.ρ.K)) 0 h = t.rows B}) ∩
      (fun (f : Flow) (_ : Spot) => f) ⁻¹' {h | string Y.L (h default) 0 = t.pre} from Set.ext fun f => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun e => e ▸ ⟨fun _ => rfl, rfl⟩, fun ⟨a, b⟩ => congrArg₂ Tape₇.mk (funext a) b⟩]
  exact (MeasurableSet.iInter fun B : Fin (2 ^ 16) => up ((sampled 0 default (law_vals (Y := Y) B) 0).1 (t.rows B))).inter (up (string_meas _ default _))
instance : IsProbabilityMeasure (flows.map (tapeIn (Y := Y))) := (Measure.isProbabilityMeasure_map_iff measurable_tapeIn.aemeasurable).2 inferInstance
def streamLaw (Y : Setup) : PMF (Tape₇ Y) := (flows.map tapeIn).toPMF
theorem stream_ends : ∀ᵐ f ∂flows, ∀ B : Fin (2 ^ 16), ∃ j, pooled B (B * Y.ρ.K) f 0 = some ((tapeIn (Y := Y) f).rows B, j) :=
  ae_all_iff.2 fun B => (show ∀ᵐ f ∂flows, f ∈ ⋃ a, gives (pooled B (B * Y.ρ.K)) 0 a from (law_vals B).stops 0).mono fun f e => by
    obtain ⟨a, j, e⟩ := Set.mem_iUnion.1 e
    exact ⟨j, by simp only [tapeIn, e]; rfl⟩
theorem stream_rows (B) : (streamLaw Y).map (·.1 B) = valsLaw Y B := PMF.ext fun v => by
  rw [streamLaw, map_toPMF flows measurable_tapeIn, ← (law_vals B).mass 0 v]
  refine measure_congr ((stream_ends (Y := Y)).mono fun f e => propext ⟨fun r => ?_, fun ⟨j, r⟩ => ?_⟩)
  · obtain ⟨j, e⟩ := e B
    exact ⟨j, (show (tapeIn (Y := Y) f).rows B = v from r) ▸ e⟩
  · show ((pooled B (B * Y.ρ.K) f 0).map (·.1)).getD 0 = v
    rw [r]; rfl
theorem stream_good : ∀ᵐ f ∂flows, ∀ B : Fin (2 ^ 16), ∃ j,
    pooled B (B * Y.ρ.K) f 0 = some ((tapeIn (Y := Y) f).rows B, j) ∧ (tapeIn (Y := Y) f).rows B ∈ (valsLaw Y B).support := by
  have sup (B : Fin (2 ^ 16)) : ∀ᵐ f ∂flows, ∀ v, v ∉ (valsLaw Y B).support → f ∉ gives (pooled B (B * Y.ρ.K)) 0 v :=
    ae_all_iff.2 fun v => by
      by_cases c : v ∈ (valsLaw Y B).support
      · exact .of_forall fun _ n => (n c).elim
      · exact (measure_eq_zero_iff_ae_notMem.1 (((law_vals B).mass 0 v).trans (not_not.1 c))).mono fun _ n _ => n
  filter_upwards [stream_ends (Y := Y), ae_all_iff.2 sup] with f e s B
  exact (e B).imp fun j e => ⟨e, by_contra fun n => s B _ n ⟨j, e⟩⟩
theorem stream_pre : (streamLaw Y).map (·.2) = Common.unif (Pre Y) := PMF.ext fun x => by
  rw [streamLaw, map_toPMF flows measurable_tapeIn, ← begins_mass x]
  congr 1
  ext f
  simp only [begins, glue, Set.mem_setOf_eq, Finset.mem_range, funext_iff, tapeIn, string, Nat.zero_add]
  exact ⟨fun a n hn => by rw [dif_pos hn]; exact a ⟨n, hn⟩, fun a n => (a n n.isLt).trans (dif_pos n.isLt)⟩
def tapesAt (h : Spot → Flow) (x : Idx Y) : Tape₇ Y := tapeIn (h (pooling x))
theorem measurable_tapesAt : Measurable (tapesAt (Y := Y)) := Measurable.of_eval fun _ => measurable_tapeIn.comp (measurable_pi_apply _)
theorem tapes_law (inj : Injective (pooling (Y := Y))) : streams.map tapesAt = Common.Threshold.Witness.drawn fun _ : Idx Y => streamLaw Y :=
  map_one (fun _ => flows) _ (fun x h => tapesAt h x) (fun _ => measurable_tapeIn.comp (measurable_pi_apply _)) (fun x => {pooling x})
    (fun _ _ _ e => congrArg tapeIn (e _ rfl)) (fun _ _ n => Set.disjoint_singleton.2 fun e => n (inj e)) fun x => by
      rw [streamLaw, Measure.toPMF_toMeasure]
      conv_rhs => rw [← Measure.infinitePi_map_eval (fun _ : Spot => flows) (pooling x), Measure.map_map measurable_tapeIn (measurable_pi_apply _)]
      rfl

/-! ## The tape of independent values -/
instance (B : ℕ) : MeasurableSpace (Vals Y B) := ⊤
theorem measurable_mk : Measurable fun r : Rows₇ Y => (⟨r, 0⟩ : Tape₇ Y) := measurable_to_countable' fun t => by
  rw [show (fun r : Rows₇ Y => (⟨r, 0⟩ : Tape₇ Y)) ⁻¹' {t} = (⋂ B, (fun r : Rows₇ Y => r B) ⁻¹' {t.rows B}) ∩ {_r | 0 = t.pre} from Set.ext fun r => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact ⟨fun e => e ▸ ⟨fun _ => rfl, rfl⟩, fun ⟨a, b⟩ => congrArg₂ Tape₇.mk (funext a) b⟩]
  exact (MeasurableSet.iInter fun B => measurable_pi_apply (X := fun B : Fin (2 ^ 16) => Vals Y B) B MeasurableSpace.measurableSet_top).inter (.const _)
abbrev rowsLaw (Y : Setup) : Measure (Rows₇ Y) := Measure.infinitePi fun B : Fin (2 ^ 16) => (valsLaw Y B).toMeasure
instance : IsProbabilityMeasure ((rowsLaw Y).map fun r => (⟨r, 0⟩ : Tape₇ Y)) := (Measure.isProbabilityMeasure_map_iff measurable_mk.aemeasurable).2 inferInstance
def apartLaw (Y : Setup) : PMF (Tape₇ Y) := ((rowsLaw Y).map fun r => (⟨r, 0⟩ : Tape₇ Y)).toPMF
theorem apart_rows (B) : (apartLaw Y).map (·.1 B) = valsLaw Y B := PMF.ext fun v => by
  rw [apartLaw, map_toPMF _ measurable_mk, ← PMF.toMeasure_apply_singleton _ _ (show MeasurableSet {v} from trivial),
    ← Measure.infinitePi_map_eval (fun B : Fin (2 ^ 16) => (valsLaw Y B).toMeasure) B, 
    Measure.map_apply (measurable_pi_apply B) MeasurableSpace.measurableSet_top]
  rfl
abbrev poolAt₇ (x : Idx Y) (B : ℕ) : Y.Point := .inr (.pool x.1 x.2.1 x.2.2 B)
/-- Such tapes put back into the tables give the law of the tables. -/
theorem put_apart {F : Y.Tables → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ g, ∫⁻ τ, F (put τ g) ∂Common.Threshold.Witness.drawn (fun _ : Idx Y => apartLaw Y) ∂Common.Threshold.Witness.drawn biased = ∫⁻ g, F g ∂Common.Threshold.Witness.drawn biased := by
  let rows (x : Idx Y) (g : Y.Tables) : Rows₇ Y := fun B => g (poolAt₇ x B)
  have mr (x) : Measurable (rows x) := Measurable.of_eval fun B => measurable_pi_apply (poolAt₇ x B)
  have law : (Common.Threshold.Witness.drawn (biased (Y := Y))).map (fun g x => (⟨rows x g, 0⟩ : Tape₇ Y)) = Common.Threshold.Witness.drawn fun _ : Idx Y => apartLaw Y :=
    map_one _ _ (fun x g => (⟨rows x g, 0⟩ : Tape₇ Y)) (fun x => measurable_mk.comp (mr x)) (fun x => {z | ∃ B, z = poolAt₇ x B})
      (fun x f f' e => congrArg (Tape₇.mk · 0) (funext fun B => e _ ⟨_, rfl⟩))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ n => Set.disjoint_left.2 fun z ⟨_, a⟩ ⟨_, b⟩ => n (by cases a.symm.trans b; rfl)) fun x => by
        rw [apartLaw, Measure.toPMF_toMeasure, rowsLaw, ← map_one (fun z => (biased (Y := Y) z).toMeasure) (fun B : Fin (2 ^ 16) => (valsLaw Y B).toMeasure)
          (fun B g => g (poolAt₇ x B)) (fun B => measurable_pi_apply (poolAt₇ x B)) (fun B => {poolAt₇ x B}) (fun _ _ _ e => e _ rfl)
          (fun _ _ n => Set.disjoint_singleton.2 fun e => n (Fin.ext (Streams.Ora₅.pool.inj (Sum.inr.inj e)).2.2.2))
          (fun B => Measure.infinitePi_map_eval (fun z => (biased (Y := Y) z).toMeasure) (poolAt₇ x B)), Measure.map_map measurable_mk (mr x)]
        rfl
  have mt : Measurable fun (g : Y.Tables) x => (⟨rows x g, 0⟩ : Tape₇ Y) := Measurable.of_eval fun x => measurable_mk.comp (mr x)
  let D : Set Y.Point := {z | ∃ x B, B < 2 ^ 16 ∧ z = poolAt₇ x B}
  have e (g' g : Y.Tables) : put (fun x => ⟨rows x g', 0⟩) g = Cells.mix D (g', g) := funext fun z => by
    unfold put Cells.mix
    split
    · split
      · exact (if_pos ⟨(_, _, _), _, ‹_›, rfl⟩).symm
      · exact (if_neg fun ⟨_, _, l, e⟩ => by cases e; contradiction).symm
    · rename_i n
      exact (if_neg fun ⟨_, _, _, e⟩ => n _ _ _ _ e).symm
  conv_rhs => rw [Common.Threshold.Witness.drawn, ← Cells.map_mix _ D]
  rw [lintegral_map hF (Cells.measurable_mix D), ← law]
  refine Eq.trans (lintegral_congr fun g => ?_) (lintegral_prod_symm _ (hF.comp (Cells.measurable_mix D)).aemeasurable).symm
  exact (lintegral_map (hF.comp (measurable_put.comp (measurable_id.prodMk measurable_const))) mt).trans
    (lintegral_congr fun g' => congrArg F (e g' g))

end Refine.Glaze.Play
