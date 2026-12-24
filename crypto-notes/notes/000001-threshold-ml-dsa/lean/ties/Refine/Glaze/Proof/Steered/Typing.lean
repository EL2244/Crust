import Refine.Glaze.Proof.Steered.Mean
import Refine.Glaze.Proof.Bytes.Top
/-! # The typed table of the game on bytes -/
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
variable {Y : Setup}

theorem typing_at (cl : (z : Y.Point) → Place.spots (.inl z) ≠ [] → Cell z) :
    ∃ T : Typing Y, T.Φ = fun t => put (tapesAt t.1) (valueAt cl t) := by
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  have sort (z : Y.Point) : ¬ Point.Weighs z ∨ ∃ s n, z = weightAt s n := by
    unfold Point.Weighs
    split
    exacts [.inr ⟨_, _, rfl⟩, .inl nofun]
  have place (c : Place Y) {β : Type} [MeasurableSpace β] (f : Place.Val Y c → β) : Measurable fun t => f (placeAt cl t c) :=
    (measurable_from_top (f := fun x : Cells₆ Y (.inl c) => f x.1)).comp (cell_meas cl (.inl c))
  have good : ∀ᵐ h ∂streams, ∀ z : Y.Point, ∀ n : Place.spots (.inl z) ≠ [], ∀ w ∈ (Streams.oracles Y.N z).support,
      (cl z n).rd h w ∈ (Streams.oracles Y.N z).support ∧ ∀ (X : Outer) B, Gives (X.over h) B z ((cl z n).rd h w) :=
    ae_all_iff.2 fun z => ae_all_iff.2 fun n => (cl z n).gives
  have fine : ∀ᵐ h ∂streams, ∀ s : Dig, ∀ n : Fin (2 ^ 16),
      Exact (Y := Y) h (weightAt s n) (readAt (weighing s) (weightsAt (2 ^ 16)) 0 h n) :=
    ae_all_iff.2 fun s => ((sampled 0 (weighing s) (law_weights _) 0).2.1).mono fun h e => (exact_weights s _).ge e
  have same (t) (z : Y.Point) (e : spots z = []) : valueAt cl t z = t.2 z := by
    rcases sort z with w | ⟨s, n, rfl⟩
    · rw [value_own cl t w]; exact dif_pos ((Place.spots_inl w).trans e)
    · rw [valueAt, dif_neg fun l => by rw [spots_weight l] at e; cases e]
  have meas : Measurable (valueAt cl) := Measurable.of_eval fun z => by
    rcases sort z with w | ⟨s, n, rfl⟩
    · simp only [value_own cl _ w]; exact place (.inl z) id
    · by_cases l : n < 2 ^ 16
      · simp only [value_weight cl _ l]; exact @place (.inr s) _ ⊤ (· ⟨n, l⟩)
      · simp only [valueAt, dif_neg l]; exact (measurable_pi_apply _).comp measurable_snd
  have near (h g g' z) (e : g z = g' z) : valueAt cl (h, g) z = valueAt cl (h, g') z := by
    rcases sort z with w | ⟨s, n, rfl⟩
    · simp only [value_own cl _ w, placeAt, e]
    · by_cases l : n < 2 ^ 16
      · simp only [value_weight cl _ l, placeAt]
      · simp only [valueAt, dif_neg l]; exact e
  have same' (t) (z : Y.Point) (e : spots z = [] ∧ atPool z = false) : put (tapesAt t.1) (valueAt cl t) z = t.2 z := (put_other _ _ e.2).trans (same t z e.1)
  refine ⟨⟨fun t => put (tapesAt t.1) (valueAt cl t), measurable_put.comp ((measurable_tapesAt.comp measurable_fst).prodMk meas),
    fun t x => same' t _ ⟨rfl, rfl⟩, fun h g g' z e => ?_, ?_⟩, rfl⟩
  · unfold put
    split
    · split
      exacts [rfl, near _ _ _ _ e]
    · exact near _ _ _ _ e
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae good, Measure.quasiMeasurePreserving_fst.ae fine,
    Measure.quasiMeasurePreserving_snd.ae (drawn_ae (Y := Y)), Measure.quasiMeasurePreserving_fst.ae (tapes_end (Y := Y))] with t g1 g3 g2 g4
  have drawn (z) : valueAt cl t z ∈ (Streams.oracles Y.N z).support := by
    rcases sort z with w | ⟨s, n, rfl⟩
    · rw [value_own cl t w, placeAt]
      split
      exacts [g2 z, (g1 z ‹_› _ (g2 z)).1]
    · exact PMF.mem_support_uniformOfFintype _
  obtain ⟨d, arg⟩ := reread_drawn (h := t.1) g2 drawn (same t) fun z ⟨x, f, e⟩ => by
    have w : ¬ Point.Weighs z := by subst e; nofun
    rw [value_own cl t w, placeAt]
    split
    · rename_i n; exact (reread_same _ _ ((Place.spots_inl w).symm.trans n)).symm
    · exact (cl z ‹_›).own _ _ ⟨x, f, e⟩
  refine ⟨fun z => ?_, arg, fun K B => reads_over (fun z e => (same' t z e).trans (reread_same _ _ e.1).symm) (K.reads _ B d) arg (fun x B l => ?_)
    fun z e X B => ?_, fun K K' A e => ?_⟩
  · unfold put
    split
    · split
      exacts [(g4 (_, _, _) ⟨_, ‹_›⟩).choose_spec.2, drawn _]
    · exact drawn z
  · rw [put, dif_pos l]
    exact (g4 x ⟨B, l⟩).imp fun _ e => e.1
  · rw [put_other _ _ (by unfold atPool; split; exacts [(e rfl).elim, rfl])]
    rcases sort z with w | ⟨s, n, rfl⟩
    · have n : Place.spots (.inl z) ≠ [] := (Place.spots_inl w).symm ▸ e
      rw [value_own cl t w, placeAt, dif_neg n]; exact (g1 z n _ (g2 z)).2 X B
    · have l : n < 2 ^ 16 := by by_contra l; exact e (if_neg l)
      rw [value_weight cl t l, placeAt]
      exact g3 s ⟨n, l⟩ _ fun _ _ => rfl
  · unfold winsBytes winsTold
    rw [setup_law, setup_law]
    simp only [run_same (same' t) K K' e, wins_same (same' t)]
def cellsOf (cells : ∀ z : Y.Point, spots z ≠ [] → ¬ Point.Weighs z → Nonempty (Cell z)) (z : Y.Point) (h : Place.spots (.inl z) ≠ []) : Cell z :=
  (cells z (place_eq h ▸ h) (Place.mem_inl (List.exists_mem_of_ne_nil _ h).choose_spec).1).some

end Refine.Glaze.Play
