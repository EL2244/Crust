import Refine.Nunatak.Proof.Joined.MeanTable
import Refine.Nunatak.Proof.Keygen.Game.Mean
/-! # The mean over the three families of tables -/
noncomputable section
namespace Refine.Nunatak.Joined
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open _root_.Nunatak.Engine (B32 PairKey)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Whole (onEither fixed_aside none' odds_fixed)
open scoped ENNReal

variable {B : Keygen.Hashes}
abbrev Tables (B : Keygen.Hashes) := Keygen.Game.Tables B × Whole.Tables
abbrev tables (B : Keygen.Hashes) : Measure (Tables B) := (Keygen.Game.tables B).prod Whole.uniform
def at' (p : Low B Prop) (T : Tables B) : ℝ≥0∞ := fixed (onEither (onEither T.1 T.2.1) T.2.2) p True
theorem odds_onT (p : Low B Prop) (T : Tables B) : Code.odds (p.via (onT T)) = at' p T := by
  rw [odds_fixed, Whole.fixed_via none' (onEither (onEither T.1 T.2.1) T.2.2) (onT T) fun _ _ _ => rfl]; rfl
theorem measurable_at (p : Low B Prop) : Measurable (at' p) := by
  letI : ∀ x, MeasurableSpace (Two (Mid B) Nunatak.Engine.Wire.Hash.Reply x) := fun _ => ⊤
  haveI : ∀ x, DiscreteMeasurableSpace (Two (Mid B) Nunatak.Engine.Wire.Hash.Reply x) := fun _ => ⟨fun _ => trivial⟩
  haveI : ∀ x, Countable (Two (Mid B) Nunatak.Engine.Wire.Hash.Reply x) := fun
    | .inl (.inl y) => inferInstanceAs (Countable y.Reply)
    | .inl (.inr z) => inferInstanceAs (Countable z.Reply)
    | .inr y => inferInstanceAs (Countable y.Reply)
  refine (Threshold.Witness.measurable_fixed p True).comp (Measurable.of_eval ?_)
  rintro ((y | z) | y)
  exacts [(measurable_pi_apply y).comp measurable_fst, (measurable_pi_apply z).comp (measurable_fst.comp measurable_snd),
    (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)]
instance : IsProbabilityMeasure Whole.uniform := by unfold Whole.uniform; infer_instance
theorem pr_twice (p : Low B Prop) : (Env.random Nunatak.Engine.Keygen.Call.law).Pr (twice p) = (∫⁻ T, at' p T ∂tables B).toReal := by
  unfold Env.Pr
  rw [Env.law_random, Threshold.Witness.lazy_eq_lintegral, lintegral_prod _ (measurable_at p).aemeasurable]
  refine congrArg _ (lintegral_congr fun T => ?_)
  have m : Measurable fun y : Whole.Tables => at' p (T, y) := (measurable_at p).comp measurable_prodMk_left
  rw [Whole.uniform]
  erw [lintegral_prod _ m.aemeasurable]
  show fixed T (twice p) True = _
  rw [twice, fixed_aside]
  simp only [fixed_aside]; rfl
theorem mean_ne_top (p : Low B Prop) : ∫⁻ T, at' p T ∂tables B ≠ ⊤ :=
  ((lintegral_mono fun T => PMF.coe_le_one _ _).trans_lt (by simp)).ne
theorem above_le (f : Tables B → ℝ) (p p' : Low B Prop) (one : ∀ T, ENNReal.ofReal (f T) ≤ 1)
    (h : ∀ T, Keygen.Game.Points B T.1 → .ofReal (f T) ≤ at' p T + at' p' T) :
    (⨅ (u : Tables B → ℝ≥0∞) (_ : Measurable u) (_ : ∀ T, .ofReal (f T) ≤ u T), ∫⁻ T, u T ∂tables B).toReal ≤
      (∫⁻ T, at' p T ∂tables B).toReal + (∫⁻ T, at' p' T ∂tables B).toReal := by
  obtain ⟨S, sub, mS, zero⟩ := exists_measurable_superset_of_null (ae_iff.1 (Keygen.Game.points (B := B)))
  have mS' : MeasurableSet (Prod.fst ⁻¹' S : Set (Tables B)) := measurable_fst mS
  have m : Measurable fun T => at' p T + at' p' T := (measurable_at p).add (measurable_at p')
  refine toReal_le_add (mean_ne_top p) (mean_ne_top p') ((iInf_le _ fun T => at' p T + at' p' T +
    (Prod.fst ⁻¹' S).indicator 1 T).trans ((iInf_le _ (m.add (measurable_one.indicator mS'))).trans ((iInf_le _ fun T => ?_).trans ?_)))
  · by_cases x : Keygen.Game.Points B T.1
    · exact (h T x).trans le_self_add
    · dsimp only
      rw [Set.indicator_of_mem (show T ∈ Prod.fst ⁻¹' S from sub x)]; exact (one T).trans le_add_self
  · dsimp only
    rw [lintegral_add_left m, lintegral_add_left (measurable_at p), lintegral_indicator_one mS', ← Set.prod_univ,
      Measure.prod_prod, zero, zero_mul, add_zero]
theorem fixed_bind_le {Q α : Type} {R : Q → Type} (G : (x : Q) → R x) {f f' : α → Prog Q R Prop}
    (h : ∀ a, fixed G (f a) True ≤ fixed G (f' a) True) (p : Prog Q R α) : fixed G (p >>= f) True ≤ fixed G (p >>= f') True := by
  induction p with
  | ret a => exact h a
  | draw l k ih =>
    show (l.bind fun b => fixed G (k b >>= f)) True ≤ (l.bind fun b => fixed G (k b >>= f')) True
    rw [PMF.bind_apply, PMF.bind_apply]
    exact ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b) _
  | ask x k ih => exact ih _
variable (D : Whole.Outside) (F : Prf B) (c : Party) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
theorem snd_le (strong) (A : Adversary B) (T) : at' (Prod.snd <$> flat D F c e e' h g strong A) T ≤ at' (flat' D F c e e' h g A) T := by
  unfold at' flat flat'
  rw [_root_.map_bind]
  refine fixed_bind_le _ (fun r => ?_) _
  have never {p : Low B (Prop × Prop)} (n : Leaves (fun r => ¬ r.2) p) (x : ℝ≥0∞) :
      fixed (onEither (onEither T.1 T.2.1) T.2.2) (Prod.snd <$> p) True ≤ x := (Keygen.Game.fixed_never (E := Prod.snd) _ n).le.trans zero_le
  split
  · exact never id _
  rename_i o
  unfold tail tail'
  rcases keptAt r.2 r.1.1.1 (c + 1) with _ | u <;> rcases keptAt r.2 r.1.1.1 (c + 2) with _ | v <;> dsimp only
  · exact never id _
  · exact never (Code.leaves_map (Nunatak.Whole.leaves_all (fun _ => id) _)) _
  · exact never (Code.leaves_map (Nunatak.Whole.leaves_all (fun _ => id) _)) _
  · split
    · rw [if_pos ⟨o, ‹_›⟩, Functor.map_map]
    · exact never id _
/-- **The claim from its form on fixed tables.** -/
theorem carried_of (t : Tabled) : Carried := fun W h g B C D e e' K kg c strong A ⟨r₁, r₂, r₃, r₄⟩ short => by
  unfold chance forgery Nunatak.Whole.Bytes.chance Nunatak.Whole.Bytes.realPr
  erw [outer_eq, forged_eq, pr_twice, pr_twice]
  refine above_le _ _ _ (fun T => (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)) fun T p => ?_
  refine (Env.ofReal_pr _ _).le.trans ((t W h g B C D _ c strong A T r₁ r₂ short p).trans
    (((clean_near T kg c h g r₃ r₄ strong A).odds_le (F := fun b => b.1 ∨ b.2) (fun _ _ x => x) fun _ => .inl).trans ?_))
  refine le_trans ?_ (add_le_add_right (snd_le D _ c e e' h g strong A T) _)
  rw [← odds_onT, ← odds_onT, via_map, via_map]
  generalize (flat D _ c e e' h g strong A).via (onT T) = q
  refine (Env.ofReal_pr world.env _).ge.trans ((ENNReal.ofReal_le_ofReal
    (Env.pr_le_add_of_imp world.env q (B := Prod.fst) (C := Prod.snd) fun _ _ x => x)).trans (ENNReal.ofReal_add_le.trans (le_of_eq ?_)))
  exact congrArg₂ (· + ·) (Env.ofReal_pr _ _) (Env.ofReal_pr _ _)

end Refine.Nunatak.Joined
