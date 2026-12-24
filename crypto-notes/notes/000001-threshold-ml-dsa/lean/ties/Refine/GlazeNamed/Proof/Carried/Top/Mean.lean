import Refine.GlazeNamed.Proof.Carried.Base
import Common.Threshold.Proof.Average
import Common.Hops.Proof.Basic
/-! # The mean over tables, and the counts of the front -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed drawn)
variable {Y : Setup} {α β : Type}

instance : Countable (Twist .spec) := by
  have : Countable Rotation.spec.Word := inferInstanceAs (Countable (Fin 257 → Fin 129 → Spec.Words))
  exact Function.Injective.countable (f := fun w : Twist .spec => (w.word, w.coins, w.shift, w.shift')) (by
    rintro ⟨⟩ ⟨⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl)
instance : Countable Sealed :=
  Function.Injective.countable (f := fun w : Sealed => (w.col, w.more, w.mask, w.salt)) (by
    rintro ⟨⟩ ⟨⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl)
instance (z : Y.Point) : DiscreteMeasurableSpace (Streams.Hashes₈ Y.N z) := ⟨fun _ => trivial⟩
instance (z : Y.Point) : Countable (Streams.Hashes₈ Y.N z) := by
  rcases z with ((_ | (z | z) | z) | z) | z
  · infer_instance
  · cases z <;> infer_instance
  · cases z <;> first | infer_instance | exact inferInstanceAs (Countable (Twist .spec))
  · cases z <;> infer_instance
  · cases z <;> first | infer_instance | exact inferInstanceAs (Countable (Fin Y.L → Fin 256))
  · cases z <;> infer_instance
deriving instance Countable for Ora₂
instance : Countable Shown := inferInstance
instance : Countable Glaze.Game.Opened := inferInstance
instance : Countable Later := inferInstance
instance : Countable Test := inferInstance
instance {Γ : Game} : Countable (Name Γ) := inferInstance
instance : Countable (Test × Later) := inferInstance
instance : Countable (Common.Seed × Test × Later) := inferInstance
instance : Countable (Glaze.Game.Opened × Common.Seed × Test × Later) := inferInstance
instance : Countable (Common.Seed × Glaze.Game.Opened × Common.Seed × Test × Later) := inferInstance
instance {Γ : Game} : Countable (Start Γ) := inferInstance
deriving instance Countable for Ora₃
deriving instance Countable for Streams.Ora₅
deriving instance Countable for Size
deriving instance Countable for Row
deriving instance Countable for Named.Ora₇

/-- The points beside those of Ora, at which each value can come. -/
def thin : ((Bytes ⊕ Ora₂ Y.G ⊕ Ora₃ Y.G) ⊕ Streams.Ora₅ Y.G) ⊕ Named.Ora₇ → Y.Point :=
  Sum.map (Sum.map (Sum.map id (Sum.map .inr id)) id) id
theorem drawn_iff (g : Y.Tables) : Y.Drawn g ↔ ∀ z, g (thin z) ∈ (Streams.laws₈ Y.N (thin z)).support := by
  refine ⟨fun h z => h _, fun h z => ?_⟩
  rcases z with ((x | (z | z) | z) | z) | z
  · exact h (.inl (.inl (.inl x)))
  · cases z <;> exact PMF.mem_support_uniformOfFintype _
  · exact h (.inl (.inl (.inr (.inl z))))
  · exact h (.inl (.inl (.inr (.inr z))))
  · exact h (.inl (.inr z))
  · exact h (.inr z)
theorem drawn_ae : ∀ᵐ g ∂drawn (Streams.laws₈ Y.N), Y.Drawn g := by
  simp only [drawn_iff]
  refine ae_all_iff.2 fun y => ?_
  generalize thin y = z
  have : ∀ᵐ v ∂(Streams.laws₈ Y.N z).toMeasure, v ∈ (Streams.laws₈ Y.N z).support := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    exact Set.disjoint_left.2 fun _ a b => b a
  rw [← Measure.infinitePi_map_eval (fun z => (Streams.laws₈ Y.N z).toMeasure) z] at this
  exact ae_of_ae_map (measurable_pi_apply z).aemeasurable this
theorem measurable_drawn : MeasurableSet {g : Y.Tables | Y.Drawn g} := by
  rw [show {g : Y.Tables | Y.Drawn g} = ⋂ z, (fun g : Y.Tables => g (thin z)) ⁻¹' (Streams.laws₈ Y.N (thin z)).support from
    Set.ext fun _ => by simp only [Set.mem_setOf_eq, drawn_iff, Set.mem_iInter, Set.mem_preimage]]
  exact MeasurableSet.iInter fun z => measurable_pi_apply _ MeasurableSet.of_discrete
theorem chance_le (K : Calls Y) (A : Player Y) (p : Prog Y.Point (Streams.Hashes₈ Y.N) Prop)
    (h : ∀ g, Y.Drawn g → wins K g A ≤ fixed g p True) : chance K A ≤ (Common.Env.random (Streams.laws₈ Y.N)).Pr p := by
  rw [Common.Env.Pr, Common.Env.law_random, lazy_eq_lintegral]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ?_) ?_
  · exact (lintegral_mono fun g => PMF.coe_le_one _ _).trans (by simp)
  let u (g : Y.Tables) : ENNReal := if Y.Drawn g then fixed g p True else 1
  refine (iInf_le _ u).trans ((iInf_le _ (Measurable.ite measurable_drawn (measurable_fixed p True) measurable_const)).trans
    ((iInf_le _ fun g => ?_).trans (lintegral_congr_ae ?_).le))
  · dsimp only [u]
    split
    · exact h g ‹_›
    · exact PMF.coe_le_one _ _
  · exact drawn_ae.mono fun g hg => if_pos hg

/-! ## Counts -/
theorem calls_serve {Q Q' σ : Type} {V : Q → Type} {V' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {c : ℕ}
    {h : (x : Q) → σ → Prog Q' V' (V x × σ)} (hh : ∀ x s, Common.Law.Calls o' (h x s) (c * (o x).toNat)) (p : Prog Q V α) :
    ∀ n s, Common.Law.Calls o p n → Common.Law.Calls o' (p.serve h s) (c * n) := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n s c b hb => ih b n s (c b hb)
  | ask x k ih =>
    exact fun n s e => Common.Hop.calls_le (hh x s) (fun r => ih r.1 _ r.2 (e.2 r.1)) (by rw [← Nat.mul_add, Nat.add_sub_cancel' e.1])
theorem front_oracles (φ k) (y : Y.Point ⊕ Move Y) (t) :
    Common.Law.Calls Common.Threshold.Move.isOracle (front φ k y t) (1 * y.isLeft.toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨i, r, file, kept⟩ | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold front
    dsimp only
    repeat' split
    all_goals first | trivial | (cases opening₁ S.1 _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩) | skip
    all_goals cases carried φ t i S.1 _ _ _ <;>
      first | trivial | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem front_moves (φ k) (y : Y.Point ⊕ Move Y) (t) :
    Common.Law.Calls (!·.isOracle) (front φ k y t) (2 * y.isRight.toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨i, r, file, kept⟩ | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold front
    dsimp only
    repeat' split
    all_goals first | trivial | (cases opening₁ S.1 _ <;> first | trivial | exact ⟨one_le_two, fun _ => trivial⟩) | skip
    all_goals cases carried φ t i S.1 _ _ _ <;>
      first | trivial | exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨one_le_two, fun _ => trivial⟩
  · exact ⟨one_le_two, fun _ => trivial⟩
  · exact ⟨one_le_two, fun _ => trivial⟩
theorem front_counts (K : Calls Y) (A : Player Y) {q M : ℕ} (h : Counted₅ A q M) (x) :
    Common.Law.Calls Common.Threshold.Move.isOracle (toModel K A x) q ∧ Common.Law.Calls (!·.isOracle) (toModel K A x) (2 * M) :=
  ⟨Common.Hop.calls_le (m := 0) (calls_serve (front_oracles _ _) _ _ _ (h x).1) (fun _ => trivial) (by omega),
    Common.Hop.calls_add (m := 0) (calls_serve (front_moves _ _) _ _ _ (h x).2) fun _ => trivial⟩

end Refine.Glaze.Play
