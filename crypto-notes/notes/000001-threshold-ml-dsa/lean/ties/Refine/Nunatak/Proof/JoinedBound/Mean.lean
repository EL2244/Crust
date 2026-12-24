import Refine.Nunatak.Proof.JoinedBound.MeanTable
import Refine.Nunatak.Proof.Joined.Mean
/-! # The mean over the three families of tables, for a pair -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function MeasureTheory
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Keygen.Bind (Unbound chance_eq law_leaves)
open Refine.Nunatak.Keygen (kem field expandA)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Whole (onEither)
open scoped ENNReal

variable {B : Keygen.Hashes} (D : Whole.Outside) (F : Prf B) (c : Party) (keys : Identity) (e : B32 ≃ gfField.E) (e' : B32 ≃ etaMac.F)
  (h : Engine.Exchange.Coded) (g : Keygen.Game.Coded)
theorem forged_le (J strong) (A : Adversary B) (T) :
    at' ((fun r => Counts c J (r.1.1, r.2.1.2) (r.2.2.map (·.note))) <$> flat D F c keys e e' h g J strong A) T ≤
      at' ((fun r => Counts c J r.1 (r.2.map (·.note))) <$> flat' D F c keys e e' h g A) T := by
  unfold at' flat flat'
  rw [_root_.map_bind, _root_.map_bind]
  refine fixed_bind_le _ (fun r => ?_) _
  rw [Functor.map_map, Functor.map_map]
  have never {p : Low B ((Prop × Prop) × Both B)} (n : Leaves (fun y => ¬ y.1.2) p) (x : ℝ≥0∞) :
      fixed (onEither (onEither T.1 T.2.1) T.2.2) ((fun y => Counts c J (r.1.1.1, y.1.2) (y.2.map (·.note))) <$> p) True ≤ x :=
    (Keygen.Game.fixed_never _ (Code.leaves_mono n fun _ y w => y w.1.1)).le.trans zero_le
  unfold tail tail'
  rcases keptAt (fused c r.2 r.1.1.1) 0 (c + 1) with _ | u <;> rcases keptAt (fused c r.2 r.1.1.1) 0 (c + 2) with _ | v <;> dsimp only
  · exact never id _
  · exact never (Code.leaves_map (Nunatak.Whole.leaves_all (fun _ => id) _)) _
  · exact never (Code.leaves_map (Nunatak.Whole.leaves_all (fun _ => id) _)) _
  · split
    · rw [Functor.map_map, Functor.map_map]
    · exact never id _
/-- **The claim from its form on fixed tables.** -/
theorem carried_of (t : Tabled) : Carried := fun W h g B C D e e' K kg c keys J strong A ⟨r₁, r₂, r₃, r₄⟩ ks short => by
  intro F
  let E (r : (ℕ × Prop) × (Prop × Prop) × Both B) : Prop := r.1.2 ∧ (r.2.1.1 ∨ r.2.1.2)
  have first := above_le (fun T => world.Pr (game C D T c keys J strong A)) (E <$> flat D F c keys e e' h g J strong A) (pure False)
    (fun T => (Env.ofReal_pr _ _).le.trans (PMF.coe_le_one _ _)) fun T p => by
      refine (Env.ofReal_pr _ _).le.trans ((t W h g B C D _ c keys J strong A T r₁ r₂ ks short p).trans
        (((clean_near T kg c keys h g r₃ r₄ J strong A).odds_le (F := E) (fun _ _ x => x) fun _ x => ⟨x.1, .inl x.2⟩).trans ?_))
      rw [← odds_onT, via_map]
      exact le_self_add
  have zero : (∫⁻ T, at' (B := B) (pure False) T ∂tables B).toReal = 0 := by
    rw [show (at' (B := B) (pure False)) = fun _ => 0 from funext fun _ => (show PMF.pure False True = 0 by simp)]; simp
  rw [zero, add_zero, ← pr_twice, twice_map] at first
  have last : (Env.random Nunatak.Engine.Keygen.Call.law).Pr ((fun r => Counts c J (r.1.1, r.2.1.2) (r.2.2.map (·.note))) <$>
      twice (flat D F c keys e e' h g J strong A)) ≤ model c keys F g (Counts c J) (forged D c e e' h A) := by
    unfold model
    rw [chance_eq]
    erw [forged_eq]
    rw [← twice_map, ← twice_map, pr_twice, pr_twice]
    exact ENNReal.toReal_mono (mean_ne_top _) (lintegral_mono (forged_le D F c keys e e' h g J strong A))
  have both (X : ℕ × Prop → _ → Prop) : model c keys F g X (forging D c e e' h strong A) =
      (Env.random Nunatak.Engine.Keygen.Call.law).Pr ((fun r => X (r.1.1, r.2.1.1) (r.2.2.map (·.note))) <$>
        twice (flat D F c keys e e' h g J strong A)) := by
    unfold model
    rw [chance_eq]
    erw [outside_eq D F c keys e e' h g J]
    rw [Functor.map_map]
  refine first.trans (le_trans ?_ (add_le_add (add_le_add (both (Counts c J)).ge (both fun _ => Unbound c).ge) last))
  refine (Env.pr_le_add_of_imp _ _ (B := fun r => Counts c J (r.1.1, r.2.1.1) (r.2.2.map (·.note)) ∨ Unbound c (r.2.2.map (·.note)))
    fun r hr x => ?_).trans (add_le_add (Env.pr_le_add_of_imp _ _ fun _ _ x => x) le_rfl)
  rcases law_leaves _ (flat_counts D F c keys e e' h g J strong A) r hr x.1 with w | u
  · exact x.2.imp (fun y => .inl ⟨⟨y, w.1.2⟩, w.2⟩) fun y => ⟨⟨y, w.1.2⟩, w.2⟩
  · exact .inl (.inr u)

end Refine.Nunatak.Joined.Bound
