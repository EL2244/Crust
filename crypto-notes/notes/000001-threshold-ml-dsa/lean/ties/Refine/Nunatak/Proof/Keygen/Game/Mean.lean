import Refine.Nunatak.Proof.Keygen.Game.Defs
import Common.Threshold.Proof.Average
import Common.Tools.Given
import Common.Tools.Calls
/-! # The mean over the tables -/
noncomputable section
namespace Refine.Nunatak.Keygen.Game
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen Function MeasureTheory
open Wire (world)
open scoped ENNReal

theorem field_large : 2 ^ 16 < Fintype.card field.E := by
  have : Fintype.card field.E = q ^ 11 := (Fintype.card_congr (Equiv.refl FqE)).trans card_FqE
  rw [this]; norm_num [q]
theorem exists_point : ∃ z : field.E, ¬ Engine.Check.IsNode field.nodes z := by
  by_contra h
  have s : Surjective fun k : Fin (2 ^ 16) => field.nodes k := fun z => by
    obtain ⟨k, l, e⟩ := not_not.1 (not_exists.1 h z)
    exact ⟨⟨k, l⟩, e⟩
  have := Fintype.card_le_of_surjective _ s
  rw [Fintype.card_fin] at this
  exact absurd field_large this.not_gt
instance : Countable (ChainItem field) :=
  Injective.countable (f := fun | .dg g => Sum.inl g | .pre w => Sum.inr (Sum.inl w) | .pt x => Sum.inr (Sum.inr x))
    fun a b e => by cases a <;> cases b <;> simp_all
variable {B : Hashes}
instance (z : Call field (kem B)) : DiscreteMeasurableSpace z.Reply := ⟨fun _ => trivial⟩
instance (z : Call field (kem B)) : Countable z.Reply := by cases z <;> infer_instance
abbrev tables (B : Hashes) : Measure (Tables B) := Measure.infinitePi fun z => (Call.law z).toMeasure
theorem supported (z : Call field (kem B)) : ∀ᵐ T ∂tables B, T z ∈ (Call.law z).support := by
  refine (measurePreserving_eval_infinitePi (fun z : Call field (kem B) => (Call.law z).toMeasure)
    z).quasiMeasurePreserving.ae (p := (· ∈ (Call.law z).support)) ?_
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete, Set.disjoint_left]
  exact fun v hv n => n hv
/-- No point of almost all tables is a node. -/
theorem points : ∀ᵐ T ∂tables B, Points B T := by
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun h => (supported (.chain s h)).mono fun T hv => ?_
  obtain ⟨z, hz⟩ := exists_point
  simp only [Call.law, Bind.bind, Pure.pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨_, -, _, -, x, hx, e⟩ := hv
  rw [e]
  exact given_passes (test := fun z => ¬ Engine.Check.IsNode field.nodes z)
    (event_ne_zero_iff.2 ⟨z, hz, PMF.mem_support_uniformOfFintype z⟩) hx

variable {Yb : Type} [Fintype Yb] [Nonempty Yb] (h : Coded) (F : Str32 → Name → Rec Yb × KRec field) (c : Party)
theorem realPr_eq (A : Engine.Keygen.Wire.Adversary field (kem B) Yb) :
    Engine.Keygen.Wire.realPr (code h) (padName B) (linkMac B) F c expandA A =
      (∫⁻ T, fixed T (wireGame h F c A) True ∂tables B).toReal := by
  unfold Engine.Keygen.Wire.realPr Engine.Keygen.Wire.chance Env.Pr
  rw [Env.law_random, Threshold.Witness.lazy_eq_lintegral]
  refine congrArg _ (lintegral_congr fun T => congrArg (fun p => fixed T p True) (congrArg (Prog.via · _) (funext fun x => ?_)))
  rcases x with _ | e
  exacts [rfl, e.elim]
omit [Fintype Yb] [Nonempty Yb] in
theorem mean_eq {α : Type} (p : Tables B → world.Prog α) (E : α → Prop) :
    mean (fun T => world.Pr (E <$> p T)) = (∫⁻ T, fixed (fun _ => ()) (E <$> p T) True ∂tables B).toReal := by
  unfold mean
  simp only [world_pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
/-- What the moves must meet for each table with no node as a point. -/
def Steps : Prop := Words64 → ∀ (h : Coded) (B : Hashes) (C : Outside B) (T : Tables B) (Yb : Type) [Fintype Yb] [Nonempty Yb]
  (F : Str32 → Name → Rec Yb × KRec field) (c : Party), Points B T → Takes B → Expands B F →
  ∃ Inv, Inv ⟨[], false⟩ [] [] ∧ ∀ m, Matched h C T F c Inv m
theorem carried_of (S : Steps) : Carried := fun W h B C Yb _ _ F c A t e => by
  unfold chance
  rw [realPr_eq, mean_eq]
  refine congrArg _ (lintegral_congr_ae (points.mono fun T p => ?_))
  obtain ⟨Inv, start, step⟩ := S W h B C T Yb F c p t e
  exact congrArg (· True) (perTable h C T F c start step A)
theorem secure_of (h : Carried) (k : Counted) (r : Engine.Keygen.Wire.Realizes) : Secure :=
  fun W z B C Yb _ _ F c A n d q t e a b o => by
  obtain ⟨k₁, k₂, k₃, -⟩ := k B Yb c A n d q 0 a b o
  dsimp only
  rw [h W z B C Yb F c A t e]
  exact r field (kem B) Yb padLength (code z) (padName B) (linkMac B) F expandA c (toWire c A) n d q field_large
    (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) k₁)
    (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) k₂) k₃
theorem secureRead_of (h : Carried) (k : Counted) (r : Engine.Keygen.Wire.RealizesRead) : SecureRead :=
  fun W z B C Yr Yb _ _ _ _ rd F c A n d q t e a b o => by
  obtain ⟨k₁, k₂, k₃, -⟩ := k B Yb c A n d q 0 a b o
  dsimp only
  rw [h W z B C Yb (Engine.Keygen.Wire.readBy rd F) c A t e]
  exact r field (kem B) Yr Yb rd padLength (code z) (padName B) (linkMac B) F expandA c (toWire c A) n d q field_large
    (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) k₁)
    (.of_le (fun x => by rcases x with _ | x <;> [simp; cases x <;> simp]) k₂) k₃

end Refine.Nunatak.Keygen.Game
