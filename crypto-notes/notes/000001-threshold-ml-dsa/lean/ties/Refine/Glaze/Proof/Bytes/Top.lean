import Refine.Glaze.Proof.Bytes.PoolMean
import Refine.Glaze.Proof.Bytes.Apart
/-! # From streams of bytes to typed oracles -/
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

theorem pooling_inj (row : Y.ρ ∈ rows) : Injective (pooling (Y := Y)) := fun a b e => by
  have hN : Y.ρ.N < 2 ^ 16 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> norm_num
  have := Reader.parts (Prod.mk.inj e).2
  simp only [List.cons.injEq, and_true] at this
  exact Prod.ext (Reader.str_same this.1) (Prod.ext (Reader.str_same this.2.1) (Reader.party_same (G := Y.G) hN this.2.2))
def Ending (Y : Setup) (h : Spot → Flow) : Prop := ∀ x : Idx Y, ∀ B : Fin (2 ^ 16), ∃ j,
  pooled B (B * Y.ρ.K) (h (pooling x)) 0 = some ((tapesAt h x).rows B, j) ∧ (tapesAt h x).rows B ∈ (valsLaw Y B).support
theorem tapes_end : ∀ᵐ h ∂streams, Ending Y h := ae_all_iff.2 fun x => by
  have := stream_good (Y := Y)
  rw [← Measure.infinitePi_map_eval (fun _ : Spot => flows) (pooling x)] at this
  exact ae_of_ae_map (measurable_pi_apply (pooling x)).aemeasurable this
/-- The table that prover and verifier read holds values that the oracles can give. -/
theorem reread_drawn {h : Spot → Flow} {g₀ g : Y.Tables} (hg₀ : Y.Drawn g₀) (hg : Y.Drawn g) (same : ∀ z, spots z = [] → g z = g₀ z)
    (own : ∀ z, Point.Argues z → g z = reread h g₀ z) :
    Y.Drawn (reread h g₀) ∧ ∀ a, (∀ l r, a ≠ .tree l r) → argued g a = argued (reread h g₀) a := by
  refine ⟨fun z => ?_, fun a n => ?_⟩
  · rcases z with (_ | _ | a) | _ <;> try exact hg₀ _
    by_cases f : Argument.Formed a
    · rw [← own _ ⟨a, f, rfl⟩]; exact hg _
    · exact (reread_off h g₀ f).symm ▸ hg₀ _
  · by_cases f : Argument.Formed a
    · exact own _ ⟨a, f, rfl⟩
    · refine (same _ ?_).trans (reread_off h g₀ f).symm
      cases a <;> first | exact (n _ _ rfl).elim | exact if_neg f
theorem bytes_put (c : Carried) (m : Muted) (K : Calls Y) (A : Reader Y) {R} (row : Y.ρ ∈ rows) (hs : Y.Δ.Sound R) (hC : Y.C.card < Y.ρ.T)
    {h : Spot → Flow} {g₀ g : Y.Tables} (hg₀ : Y.Drawn g₀) (ends : Ending Y h) (k : Y.Drawn g ∧ (∀ z, spots z = [] → g z = g₀ z) ∧
      ∀ z, spots z ≠ [] → ∀ (X : Outer) B, Gives (X.over h) B z (g z)) (own : ∀ z, Point.Argues z → g z = reread h g₀ z) :
    winsBytes K A (h, g₀) ≤ fixed (put (tapesAt h) g) (Y.model.game Y.C (Y.model.unapproved 0)
      (toModel K (mute K fun x => (A x).via (answered fun y => string Y.L (h y) 0)))) True := by
  have dry {z : Y.Point} (e : spots z ≠ []) : atPool z = false := by
    unfold atPool
    split
    exacts [(e rfl).elim, rfl]
  obtain ⟨d, arg⟩ := reread_drawn hg₀ k.1 k.2.1 own
  refine bytes_le c m K A row hs hC d (fun z => ?_) (fun z e => (put_other _ _ e.2).trans (k.2.1 z e.1)) arg (fun x B l => ?_) fun z e X B => ?_
  · unfold put
    split
    · split
      exacts [(ends (_, _, _) ⟨_, ‹_›⟩).choose_spec.2, k.1 _]
    · exact k.1 z
  · rw [put, dif_pos l]
    exact (ends x ⟨B, l⟩).imp fun _ e => e.1
  · rw [put_other _ _ (dry e)]
    exact k.2.2 z e X B
theorem lifted_of (c : Carried) (m : Muted) (a : ∀ Y : Setup, Y.ρ ∈ rows → Apart₆ Y)
    (cells : ∀ (Y : Setup) (z : Y.Point), spots z ≠ [] → ¬ Point.Weighs z → Nonempty (Cell z)) : Lifted := by
  intro Y K A R row hs hC
  have right := fill_calls (Y := Y) Sum.isRight (fun y => 1 * y.isRight.toNat) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => .inl fun _ => rfl)
    fun _ => le_rfl
  refine ⟨fun q w M h => ⟨?_, fun x => And.intro (filled_left (h x).1 (h x).2.1) (filled_calls right (h x).2.2)⟩, mask_counts K.toFuns A⟩
  let cl (z : Y.Point) (h : Place.spots (.inl z) ≠ []) : Cell z :=
    (cells Y z (place_eq h ▸ h) (Place.mem_inl (List.exists_mem_of_ne_nil _ h).choose_spec).1).some
  haveI : IsProbabilityMeasure streams := by unfold streams; infer_instance
  have good : ∀ᵐ h ∂streams, ∀ z : Y.Point, ∀ n : Place.spots (.inl z) ≠ [], ∀ w ∈ (Streams.oracles Y.N z).support,
      (cl z n).rd h w ∈ (Streams.oracles Y.N z).support ∧ ∀ (X : Outer) B, Gives (X.over h) B z ((cl z n).rd h w) :=
    ae_all_iff.2 fun z => ae_all_iff.2 fun n => (cl z n).gives
  have fine : ∀ᵐ h ∂streams, ∀ s : Dig, ∀ n : Fin (2 ^ 16),
      Exact (Y := Y) h (weightAt s n) (readAt (weighing s) (weightsAt (2 ^ 16)) 0 h n) :=
    ae_all_iff.2 fun s => ((sampled 0 (weighing s) (law_weights _) 0).2.1).mono fun h e => (exact_weights s _).ge e
  letI := listeningDry Y
  refine mean_le cl (a Y row) (pooling_inj row) K A (fun x => (h x).1) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae good, Measure.quasiMeasurePreserving_fst.ae fine,
    Measure.quasiMeasurePreserving_snd.ae (drawn_ae (Y := Y)), Measure.quasiMeasurePreserving_fst.ae (tapes_end (Y := Y))] with t g1 g3 g2 g4
  rw [fixed_opened]
  have sort (z : Y.Point) : ¬ Point.Weighs z ∨ ∃ s n, z = weightAt s n := by
    unfold Point.Weighs
    split
    exacts [.inr ⟨_, _, rfl⟩, .inl nofun]
  refine bytes_put c m K A row hs hC g2 g4 ?_ fun z ⟨x, f, e⟩ => ?_
  swap
  · have w : ¬ Point.Weighs z := by subst e; nofun
    rw [value_own cl t w, placeAt]
    split
    · rename_i n; exact (reread_same _ _ ((Place.spots_inl w).symm.trans n)).symm
    · exact (cl z ‹_›).own _ _ ⟨x, f, e⟩
  refine ⟨fun z => ?_, fun z e => ?_, fun z e X B => ?_⟩ <;> rcases sort z with w | ⟨s, n, rfl⟩
  · rw [value_own cl t w, placeAt]
    split
    exacts [g2 z, (g1 z ‹_› _ (g2 z)).1]
  · exact PMF.mem_support_uniformOfFintype _
  · rw [value_own cl t w]; exact dif_pos ((Place.spots_inl w).trans e)
  · rw [valueAt, dif_neg fun l => by rw [spots_weight l] at e; cases e]
  · have n : Place.spots (.inl z) ≠ [] := (Place.spots_inl w).symm ▸ e
    rw [value_own cl t w, placeAt, dif_neg n]; exact (g1 z n _ (g2 z)).2 X B
  · have l : n < 2 ^ 16 := by by_contra l; exact e (if_neg l)
    rw [value_weight cl t l, placeAt]
    exact g3 s ⟨n, l⟩ _ fun _ _ => rfl

end Refine.Glaze.Play
