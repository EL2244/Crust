import Refine.Glaze.Proof.Carried.Base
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
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Threshold.Witness (lazy_eq_lintegral measurable_fixed drawn)
variable {Y : Setup} {α β : Type}

instance : Countable (Twist .spec) := by
  have : Countable Rotation.spec.Word := inferInstanceAs (Countable (Fin 257 → Fin 129 → Spec.Words))
  exact Function.Injective.countable (f := fun w : Twist .spec => (w.word, w.coins, w.shift, w.shift')) (by
    rintro ⟨⟩ ⟨⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl)
instance : Countable Sealed :=
  Function.Injective.countable (f := fun w : Sealed => (w.col, w.more, w.mask, w.salt)) (by
    rintro ⟨⟩ ⟨⟩ e; simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, rfl, rfl⟩ := e; rfl)
instance (z : Y.Point) : DiscreteMeasurableSpace (Streams.Hashes₅ Y.N z) := ⟨fun _ => trivial⟩
instance (z : Y.Point) : Countable (Streams.Hashes₅ Y.N z) := by
  rcases z with (_ | (z | z) | z) | z
  · infer_instance
  · cases z <;> infer_instance
  · cases z <;> first | infer_instance | exact inferInstanceAs (Countable (Twist .spec))
  · cases z <;> infer_instance
  · cases z <;> first | infer_instance | exact inferInstanceAs (Countable (Fin Y.L → Fin 256))
deriving instance Countable for Ora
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

theorem drawn_ae : ∀ᵐ g ∂drawn (Streams.oracles Y.N), Y.Drawn g := by
  refine ae_all_iff.2 fun z => ?_
  have : ∀ᵐ v ∂(Streams.oracles Y.N z).toMeasure, v ∈ (Streams.oracles Y.N z).support := by
    rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
    exact Set.disjoint_left.2 fun _ a b => b a
  rw [← Measure.infinitePi_map_eval (fun z => (Streams.oracles Y.N z).toMeasure) z] at this
  exact ae_of_ae_map (measurable_pi_apply z).aemeasurable this
theorem measurable_drawn : MeasurableSet {g : Y.Tables | Y.Drawn g} := by
  rw [show {g : Y.Tables | Y.Drawn g} = ⋂ z, (fun g : Y.Tables => g z) ⁻¹' (Streams.oracles Y.N z).support from Set.ext fun _ => by
    simp [Setup.Drawn]]
  exact MeasurableSet.iInter fun z => measurable_pi_apply z MeasurableSet.of_discrete
theorem chance_le (K : Calls Y) (A : Player Y) (p : Prog Y.Point (Streams.Hashes₅ Y.N) Prop)
    (h : ∀ g, Y.Drawn g → wins K g A ≤ fixed g p True) : chance K A ≤ (Common.Env.random (Streams.oracles Y.N)).Pr p := by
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
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold front
    dsimp only
    repeat' split
    all_goals first | trivial | (cases opening₁ S _ <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩) | skip
    all_goals cases carried φ t i S _ _ _ <;>
      first | trivial | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem front_moves (φ k) (y : Y.Point ⊕ Move Y) (t) :
    Common.Law.Calls (!·.isOracle) (front φ k y t) (2 * y.isRight.toNat) := by
  rcases y with z | ⟨i, S, x⟩ | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · unfold front
    dsimp only
    repeat' split
    all_goals first | trivial | (cases opening₁ S _ <;> first | trivial | exact ⟨one_le_two, fun _ => trivial⟩) | skip
    all_goals cases carried φ t i S _ _ _ <;>
      first | trivial | exact ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩ | exact ⟨one_le_two, fun _ => trivial⟩
  · exact ⟨one_le_two, fun _ => trivial⟩
theorem front_counts (K : Calls Y) (A : Player Y) {q M : ℕ} (h : Counted₅ A q M) (x) :
    Common.Law.Calls Common.Threshold.Move.isOracle (toModel K A x) q ∧ Common.Law.Calls (!·.isOracle) (toModel K A x) (2 * M) :=
  ⟨Common.Hop.calls_le (m := 0) (calls_serve (front_oracles _ _) _ _ _ (h x).1) (fun _ => trivial) (by omega),
    Common.Hop.calls_add (m := 0) (calls_serve (front_moves _ _) _ _ _ (h x).2) fun _ => trivial⟩

end Refine.Glaze.Play
