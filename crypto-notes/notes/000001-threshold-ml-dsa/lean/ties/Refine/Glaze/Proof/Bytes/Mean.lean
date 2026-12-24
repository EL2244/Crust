import Refine.Glaze.Proof.Bytes.Spread
import Refine.Glaze.Proof.Bytes.Weights
import Refine.Glaze.Proof.Game.Typed
/-! # The mean over streams and tables -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed)
variable {Y : Setup} (cl : (z : Y.Point) → Place.spots (.inl z) ≠ [] → Cell z)

abbrev Cells₆ (Y : Setup) : Place Y ⊕ Spot → Type := Cells.Held (Place.Val Y) (Pre Y)
instance (c : Place Y ⊕ Spot) : MeasurableSpace (Cells₆ Y c) := ⊤
instance (c : Place Y ⊕ Spot) : DiscreteMeasurableSpace (Cells₆ Y c) := ⟨fun _ => trivial⟩
instance (c : Place Y ⊕ Spot) : Countable (Cells₆ Y c) := by cases c <;> infer_instance
instance : IsProbabilityMeasure flows := by unfold flows; infer_instance
def placeAt (t : (Spot → Flow) × Y.Tables) : (c : Place Y) → Place.Val Y c
  | .inl z => if h : Place.spots (.inl z) = [] then t.2 z else (cl z h).rd t.1 (t.2 z)
  | .inr seed => readAt (weighing seed) (weightsAt (2 ^ 16)) 0 t.1
def valueAt (t : (Spot → Flow) × Y.Tables) : Y.Tables
  | .inl (.inr (.inl (.inr (.weights seed n)))) => if h : n < 2 ^ 16 then placeAt cl t (.inr seed) ⟨n, h⟩ else t.2 (weightAt seed n)
  | z => placeAt cl t (.inl z)
def cellAt : (c : Place Y ⊕ Spot) → (Spot → Flow) × Y.Tables → Cells₆ Y c
  | .inl c, t => (placeAt cl t c, c.spots.map fun y => string Y.L (t.1 y) 0)
  | .inr y, t => if ownerOf (Y := Y) y = none then string Y.L (t.1 y) 0 else 0
abbrev cellLaw (Y : Setup) := Cells.law (V := Place.Val Y) ownerOf Place.law behind' (Common.unif (Pre Y)) (fun _ => none) (fun _ => none, fun _ => none)
abbrev both₆ (Y : Setup) := streams.prod (Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure)

theorem place_eq {z : Y.Point} (h : Place.spots (.inl z) ≠ []) : Place.spots (.inl z) = spots z :=
  have ⟨_, m⟩ := List.exists_mem_of_ne_nil _ h
  Place.spots_inl (Place.mem_inl m).1
theorem value_own (t) {z : Y.Point} (h : ¬ Point.Weighs z) : valueAt cl t z = placeAt cl t (.inl z) := by
  unfold valueAt
  split
  exacts [(h rfl).elim, rfl]
theorem value_weight (t) {s : Dig} {n : ℕ} (l : n < 2 ^ 16) : valueAt cl t (weightAt s n) = placeAt cl t (.inr s) ⟨n, l⟩ := by
  rw [valueAt, dif_pos l]
theorem biased_plain {z : Y.Point} (h : Place.spots (.inl z) = []) : biased z = Streams.oracles Y.N z := by
  unfold biased
  split
  · refine if_neg fun c => ?_
    simp only [Place.spots, spots, if_pos c] at h
    cases h
  · rfl
theorem string_meas (L : ℕ) (y : Spot) (x : Fin L → Fin 256) : MeasurableSet {h : Spot → Flow | string L (h y) 0 = x} := by
  rw [show {h : Spot → Flow | string L (h y) 0 = x} = ⋂ m : Fin L, (fun h : Spot → Flow => h y (0 + m)) ⁻¹' {x m} from
    Set.ext fun h => by simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]; exact funext_iff]
  exact MeasurableSet.iInter fun m => ((measurable_pi_apply _).comp (measurable_pi_apply y)) (measurableSet_singleton _)
theorem list_meas (L : ℕ) : ∀ (l : List Spot) (x), MeasurableSet {h : Spot → Flow | l.map (fun y => string L (h y) 0) = x}
  | [], x => by simp only [List.map_nil]; exact MeasurableSet.const _
  | y :: l, [] => by simp
  | y :: l, a :: x => by simp only [List.map_cons, List.cons.injEq]; exact (string_meas L y a).inter (list_meas L l x)
theorem point_set (z : Y.Point) (h : Place.spots (.inl z) ≠ []) (v x) : cellAt cl (.inl (.inl z)) ⁻¹' {(v, x)} =
    ⋃ w, {f | (cl z h).rd f w = v ∧ prefixes z f = x} ×ˢ ((fun g : Y.Tables => g z) ⁻¹' {w}) := by
  ext t; simp [cellAt, placeAt, h, prefixes, ← place_eq h]
theorem plain_set (z : Y.Point) (h : Place.spots (.inl z) = []) (v x) : cellAt cl (.inl (.inl z)) ⁻¹' {(v, x)} =
    {_f | [] = x} ×ˢ ((fun g : Y.Tables => g z) ⁻¹' {v}) := by
  ext t; simp [cellAt, placeAt, h, and_comm]
theorem weights_set (seed : Dig) (v x) : cellAt cl (.inl (.inr seed)) ⁻¹' {(v, x)} = {f | readAt (weighing seed) (weightsAt (2 ^ 16)) 0 f = v ∧
    [weighing seed].map (fun y => string Y.L (f y) 0) = x} ×ˢ Set.univ := by
  ext t
  rw [Set.mem_preimage, Set.mem_singleton_iff, cellAt, Place.spots_inr, Prod.mk.injEq]
  exact (and_iff_left trivial).symm
theorem at_point (z : Y.Point) (w) : MeasurableSet ((fun g : Y.Tables => g z) ⁻¹' {w}) := measurable_pi_apply z MeasurableSet.of_discrete
theorem cell_meas (c : Place Y ⊕ Spot) : Measurable (cellAt cl c) := by
  refine measurable_to_countable' fun x => ?_
  rcases c with (z | seed) | y
  · obtain ⟨v, x⟩ := x
    by_cases h : Place.spots (.inl z) = []
    · rw [plain_set cl z h]; exact (MeasurableSet.const _).prod (at_point z v)
    · rw [point_set cl z h]
      exact MeasurableSet.iUnion fun w => (((cl z h).meas w v).inter (list_meas _ _ x)).prod (at_point z w)
  · obtain ⟨v, x⟩ := x
    rw [weights_set]
    exact (((sampled Y.L _ (law_weights _) 0).1 v).inter (list_meas _ _ x)).prod .univ
  · by_cases h : ownerOf (Y := Y) y = none
    · exact (show cellAt cl (.inr y) ⁻¹' {x} = Prod.fst ⁻¹' {h | string Y.L (h y) 0 = x} from Set.ext fun t => by simp [cellAt, h]) ▸
        measurable_fst (string_meas _ y x)
    · exact (show cellAt cl (.inr y) ⁻¹' {x} = {_t | 0 = x} from Set.ext fun t => by simp [cellAt, h]) ▸ MeasurableSet.const _
theorem mass_at (z : Y.Point) (w) : Measure.infinitePi (fun z => (Streams.oracles Y.N z).toMeasure) ((fun g : Y.Tables => g z) ⁻¹' {w}) =
    Streams.oracles Y.N z w := by
  rw [← Measure.map_apply (measurable_pi_apply z) MeasurableSet.of_discrete, Measure.infinitePi_map_eval,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
theorem cell_marginal (c : Place Y ⊕ Spot) : (both₆ Y).map (cellAt cl c) = (cellLaw Y c).toMeasure := by
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply (cell_meas cl c) MeasurableSet.of_discrete, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
  have e (c : Place Y) (v x) : cellLaw Y (.inl c) (v, x) = c.law v * behind' c v x := by
    show (c.law.bind fun v => (behind' c v).map (v, ·)) (v, x) = _
    rw [PMF.bind_apply, tsum_eq_single v fun u hu => by rw [PMF.map_apply]; simp [hu.symm], PMF.map_apply, tsum_eq_single x fun u hu => by simp [hu.symm]]
    simp
  rcases c with (z | seed) | y
  · obtain ⟨v, x⟩ := x
    rw [e, Place.law]
    by_cases h : Place.spots (.inl z) = []
    · rw [plain_set cl z h, Measure.prod_prod, mass_at, biased_plain h, behind', if_pos h, PMF.pure_apply, mul_comm]
      by_cases c : x = []
      · simp [c]
      · simp [c, Ne.symm c]
    · rw [point_set cl z h, measure_iUnion, behind', if_neg h, ← (cl z h).law v x]
      · exact tsum_congr fun w => by rw [Measure.prod_prod, mass_at, mul_comm]
      · exact fun a b n => Set.disjoint_left.2 fun t p p' => n (p.2.symm.trans p'.2)
      · exact fun w => (((cl z h).meas w v).inter (list_meas _ _ x)).prod (at_point z w)
  · obtain ⟨v, x⟩ := x
    rw [e, weights_set, Measure.prod_prod, measure_univ, mul_one, (sampled Y.L _ (law_weights _) 0).2.2, law_inr, behind', Place.spots_inr,
      exact_weights]
  · by_cases h : ownerOf (Y := Y) y = none
    · rw [show cellAt cl (.inr y) ⁻¹' {x} = ((fun h : Spot → Flow => h y) ⁻¹' {f | string Y.L f 0 = x}) ×ˢ Set.univ from
        Set.ext fun t => by simp [cellAt, h], Measure.prod_prod, measure_univ, mul_one]
      have m : MeasurableSet {f : Flow | string Y.L f 0 = x} :=
        (Measurable.of_eval (f := fun f : Flow => fun _ : Spot => f) fun _ => measurable_id) (string_meas Y.L y x)
      rw [← Measure.map_apply (measurable_pi_apply y) m, streams, Measure.infinitePi_map_eval]
      simp only [cellLaw, Cells.law, h, if_true, Option.elim_none]
      rw [← begins_mass x]
      congr 1
      ext f
      simp only [begins, glue, Set.mem_setOf_eq, Finset.mem_range, funext_iff, string, Nat.zero_add]
      exact ⟨fun a n hn => by rw [dif_pos hn]; exact a ⟨n, hn⟩, fun a n => (a n n.isLt).trans (dif_pos n.isLt)⟩
    · rw [show cellAt cl (.inr y) ⁻¹' {x} = {_t | 0 = x} from Set.ext fun t => by simp [cellAt, h]]
      simp only [cellLaw, Cells.law, h, if_false, PMF.pure_apply]
      by_cases c : x = 0
      · simp [c]
      · simp [c, Ne.symm c]
theorem cells_law (a : Apart₆ Y) : (both₆ Y).map (fun t c => cellAt cl c t) = Common.Threshold.Witness.drawn (cellLaw Y) := by
  refine Cells.map_cells (fun _ => flows) _ _ (cellAt cl) (cell_meas cl)
    (fun | .inl c => {y | y ∈ c.spots} | .inr y => {y' | y' = y ∧ ownerOf (Y := Y) y = none}) (fun | .inl c => {z | c = .inl z} | .inr _ => ∅) ?_ ?_ (cell_marginal cl)
  · rintro (z | y) p p' e e'
    · refine Prod.ext ?_ (List.map_congr_left fun y hy => by rw [e y hy])
      show placeAt cl p z = placeAt cl p' z
      rcases z with z | seed
      · rw [placeAt, placeAt, e' z rfl]
        split
        exacts [rfl, (cl z _).near _ _ _ fun y hy => e y ((place_eq ‹_›).symm ▸ hy :)]
      · rw [placeAt, placeAt, readAt, readAt, e _ (show _ ∈ Place.spots (Y := Y) (.inr seed) by rw [Place.spots_inr]; exact List.mem_singleton_self _)]
    · simp only [cellAt]
      split
      exacts [by rw [e y ⟨rfl, ‹_›⟩], rfl]
  · rintro (z | y) (z' | y') n
    · have n : z ≠ z' := fun e => n (by rw [e])
      exact ⟨Set.disjoint_left.2 fun y b b' => n (a.1 _ _ y b b'), Set.disjoint_left.2 fun y b b' => n (b.trans b'.symm)⟩
    · exact ⟨Set.disjoint_left.2 fun y b b' => anyOf_none b'.2 z (b'.1 ▸ b), Set.disjoint_empty _⟩
    · exact ⟨Set.disjoint_left.2 fun y b b' => anyOf_none b.2 z' (b.1 ▸ b'), Set.empty_disjoint _⟩
    · exact ⟨Set.disjoint_left.2 fun x b b' => n (by rw [← b.1, ← b'.1]), Set.disjoint_empty _⟩
/-- On the cells of streams and tables, a program reads the values and the first bytes. -/
theorem fixed_cells (t : (Spot → Flow) × Y.Tables) (Q : OnBoth Y Prop) :
    fixed (fun c => cellAt cl c t) ((Q.via toPlaces).via (Cells.toCells ownerOf fun c y => c.spots.idxOf y)) =
      fixed (paired (valueAt cl t) fun y => string Y.L (t.1 y) 0) Q := by
  let w : (y : Place Y ⊕ Spot) → Cells.Both (Place.Val Y) (Pre Y) y | .inl c => placeAt cl t c | .inr y => string Y.L (t.1 y) 0
  refine (fixed_through (w := w) (fun y => ?_) _).trans (fixed_through (fun y => ?_) Q)
  · rcases y with z | y
    · rfl
    unfold Cells.toCells
    dsimp only
    cases e : ownerOf (Y := Y) y with
    | none => exact congrArg PMF.pure (if_pos e)
    | some z =>
      have m : y ∈ z.spots := anyOf_some (P := fun z : Place Y => y ∈ z.spots) e
      refine congrArg PMF.pure ?_
      show (z.spots.map fun y => string Y.L (t.1 y) 0).getD _ 0 = string Y.L (t.1 y) 0
      rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_iff.2 m), List.getElem_map, List.getElem_idxOf]
  · rcases y with z | y
    swap; · rfl
    refine (fixed_through (w := placeAt cl t) (fun _ => rfl) _).trans
      (fixed_grouped (w := fun | .inl z => valueAt cl t z | .inr s => placeAt cl t (.inr s)) ?_ (fun _ n => (value_weight cl t n.isLt).symm) (.inl z))
    rintro (z | s) n
    swap; · rfl
    show _ = valueAt cl t z
    unfold valueAt
    split
    · rw [dif_neg fun l => n _ rfl ⟨_, _, l, rfl⟩, placeAt, dif_pos (by rw [Place.spots])]
    · rfl
theorem mean_eq (a : Apart₆ Y) (Q : OnBoth Y Prop) : ∫⁻ t, fixed (paired (valueAt cl t) fun y => string Y.L (t.1 y) 0) Q True ∂both₆ Y =
    Common.lazy biased (Prod.fst <$> Q.serve fillAt (fun _ => none, fun _ => none)) (fun _ => none) True := by
  have M : Measurable fun t c => cellAt cl c t := Measurable.of_eval (cell_meas cl)
  have s : Prod.fst <$> Q.serve fillAt (fun _ => none, fun _ => none) = (Prod.fst <$> Q.serve fillOn (fun _ => none, fun _ => none)).via spread := by
    rw [Common.via_map, Common.via_serve]; rfl
  rw [s, ← split_places, Common.via_map, ← places_filled, Cells.filled_eq _ _ _ _ _ _ _ _ (fun _ c => (c rfl).elim), lazy_eq_lintegral, ← cells_law cl a]
  erw [lintegral_map (measurable_fixed ((Q.via toPlaces).via (Cells.toCells ownerOf fun c y => c.spots.idxOf y)) True) M]
  exact lintegral_congr fun t => by rw [← fixed_cells]

end Refine.Glaze.Play
