import Refine.Glaze.Proof.Bytes.PoolRun
import Refine.Glaze.Proof.Bytes.PoolCell
/-! # The table, with tapes for the streams of Pool1 -/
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
variable (cl : (z : Y.Point) → Place.spots (.inl z) ≠ [] → Cell z)

instance (y : Y.Point ⊕ Spot) : MeasurableSpace (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y) := ⊤
instance (y : Y.Point ⊕ Spot) : DiscreteMeasurableSpace (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y) := ⟨fun _ => trivial⟩
instance (y : Y.Point ⊕ Spot) : Countable (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y) := by cases y <;> infer_instance
/-- The table of the game on streams, with values and first bytes of Pool1 from the tapes. -/
def tableAt (p : ((Spot → Flow) × Y.Tables) × (Idx Y → Tape₇ Y)) :=
  paired (put p.2 (valueAt cl p.1)) (putPre (fun x => (p.2 x).pre) fun y => string Y.L (p.1.1 y) 0)
theorem measurable_value : Measurable (valueAt cl) := Measurable.of_eval fun z => by
  have place (c : Place Y) : Measurable fun t => placeAt cl t c := fun E _ =>
    cell_meas cl (.inl c) (t := Prod.fst ⁻¹' E) MeasurableSpace.measurableSet_top
  unfold valueAt
  split
  · split
    · rename_i s n h
      have cut {N : ℕ} {γ Ω : Type} [MeasurableSpace Ω] (f : Ω → Fin N → γ) (hf : @Measurable _ _ _ ⊤ f) (n) : @Measurable _ _ _ ⊤ fun t => f t n :=
        fun E _ => hf (t := (· n) ⁻¹' E) MeasurableSpace.measurableSet_top
      exact cut _ (place (.inr s)) _
    · exact (measurable_pi_apply _).comp measurable_snd
  · exact place _
theorem measurable_table : Measurable (tableAt cl) := Measurable.of_eval fun y => by
  rcases y with z | y
  · exact (measurable_pi_apply z).comp (measurable_put.comp (measurable_snd.prodMk ((measurable_value cl).comp measurable_fst)))
  · simp only [tableAt, paired, putPre]
    cases idxOf (Y := Y) y with
    | none => exact @measurable_to_countable' _ _ ⊤ _ _ _ fun x => (measurable_fst.comp measurable_fst) (string_meas _ y x)
    | some x =>
      have m : Measurable fun p : ((Spot → Flow) × Y.Tables) × (Idx Y → Tape₇ Y) => p.2 x := (measurable_pi_apply _).comp measurable_snd
      exact fun E _ => m (show MeasurableSet ((fun t : Tape₇ Y => t.pre) ⁻¹' E) from trivial)
theorem table_off (a : Apart₆ Y) {f f' : Spot → Flow} (g τ) (e : ∀ y ∉ Set.range (pooling (Y := Y)), f y = f' y) :
    tableAt cl ((f, g), τ) = tableAt cl ((f', g), τ) := by
  have place (c : Place Y) : placeAt cl (f, g) c = placeAt cl (f', g) c := by
    rcases c with z | seed
    · rw [placeAt, placeAt]
      split
      exacts [rfl, (cl z _).near _ _ _ fun y hy => e y fun ⟨x, w⟩ => a.2 z y hy (w ▸ rfl)]
    · rw [placeAt, placeAt, readAt, readAt]
      dsimp only
      rw [e _ fun ⟨x, w⟩ => absurd (Prod.mk.inj w).1 (by decide)]
  have value : valueAt cl (f, g) = valueAt cl (f', g) := funext fun z => by
    unfold valueAt
    simp only [place]
  unfold tableAt
  rw [value]
  refine congrArg _ (funext fun y => ?_)
  unfold putPre
  cases w : idxOf (Y := Y) y with
  | none => exact congrArg (string Y.L · 0) (e y fun ⟨x, u⟩ => anyOf_none w x u)
  | some x => rfl
theorem table_at (t : (Spot → Flow) × Y.Tables) :
    tableAt cl (t, tapesAt t.1) = paired (put (tapesAt t.1) (valueAt cl t)) fun y => string Y.L (t.1 y) 0 := by
  refine congrArg _ (funext fun y => ?_)
  unfold putPre
  cases w : idxOf (Y := Y) y with
  | none => rfl
  | some x => rw [← idx_eq w]; rfl

/-! ## The values of Pool1 as constants -/
def subP (τ : Idx Y → Tape₇ Y) (z : Y.Point) : OnPoints Y (Streams.Hashes₅ Y.N z) := (fun v => put τ (update (fun z => put τ
  (fun z => (Streams.oracles Y.N z).support_nonempty.some) z) z v) z) <$> call z
theorem fixed_sub (τ) (g : Y.Tables) (z) : fixed g (subP τ z) = .pure (put τ g z) := by
  show PMF.pure _ = _
  unfold put
  split
  · split <;> simp only [update_self]
  · simp only [update_self]
theorem sub_other (τ) {z : Y.Point} (h : atPool z = false) : subP τ z = call z := by
  unfold subP
  simp only [put_other _ _ h, update_self]
  exact id_map' _
def subB (τ : Idx Y → Tape₇ Y) : (y : Y.Point ⊕ Spot) → OnBoth Y (Cells.Both (Streams.Hashes₅ Y.N) (Pre Y) y)
  | .inl z => raise (subP τ z)
  | .inr y => call (R := Cells.Both (Streams.Hashes₅ Y.N) (Pre Y)) (.inr y)
theorem sub_fill (τ) (Q : OnBoth Y α) (t) : (Q.via (subB τ)).serve fillAt t = (Q.serve fillAt t).via (subP τ) := by
  rw [Common.serve_via, Common.via_serve]
  refine congrArg (Q.serve · t) (funext fun y => funext fun t => ?_)
  rcases y with z | y
  · rfl
  rw [subB, Common.serve_call]
  unfold fillAt fillOn fillIn Cells.fill
  dsimp only
  cases e : ownerOf (Y := Y) y with
  | none => cases t.2 y <;> rfl
  | some c =>
    dsimp only
    cases t.1 c
    swap; · rfl
    have m := anyOf_some (P := fun c : Place Y => y ∈ c.spots) e
    have : (spread c).via (subP τ) = spread c := by
      rcases c with z | s
      · refine (Common.via_call ..).trans (sub_other τ ?_)
        unfold atPool
        split
        exacts [(nomatch m), rfl]
      · rw [spread, Common.via_each]
        exact congrArg _ (funext fun n => (Common.via_call ..).trans (sub_other τ rfl))
    simp only [Option.elim_none, Common.via_bind, Common.via_call, this, Common.via_sample, Common.via_pure]
/-- For fixed tapes, the mean is that of the game whose table holds them. -/
theorem mean_tapes [Ear Y] (a : Apart₆ Y) (K : Funs Y) (A : Reader Y) (τ) : ∫⁻ t, fixed (tableAt cl (t, τ)) (opened₆ K.φ A) True ∂both₆ Y =
    ∫⁻ g, fixed (put τ g) (Y.model.game Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled fun x => (A x).via (ansPool fun z => (τ z).pre))))) True
      ∂Common.Threshold.Witness.drawn biased := by
  have one (t) : fixed (tableAt cl (t, τ)) (opened₆ K.φ A) = fixed (paired (valueAt cl t) fun y => string Y.L (t.1 y) 0)
      ((opened₆ K.φ fun x => (A x).via (ansPool fun z => (τ z).pre)).via (subB τ)) := by
    rw [fixed_through (w := paired (put τ (valueAt cl t)) fun y => string Y.L (t.1 y) 0) fun y => ?_, tableAt, fixed_opened, fixed_opened]
    · simp only [ans_answered]
    · rcases y with z | y
      exacts [(fixed_through (w := valueAt cl t) (fun _ => rfl) _).trans (fixed_sub ..), rfl]
  simp only [one]
  rw [mean_eq cl a, sub_fill, ← Common.via_map, filled_game, lazy_eq_lintegral]
  exact lintegral_congr fun g => congrArg (fun p : PMF Prop => p True) (fixed_through (fixed_sub τ g) _)

end Refine.Glaze.Play
