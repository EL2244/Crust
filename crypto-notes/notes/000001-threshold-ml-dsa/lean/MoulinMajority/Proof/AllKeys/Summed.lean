import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Model.AllKeys
import MoulinMajority.Proof.Reduction.EndAll
import MoulinMajority.Proof.Reduction.MoveAll
import MoulinMajority.Proof.Reduction.OneAll
open Common Common.Hop Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner MoulinMajority.Reduction
open Classical Finset Function Shared.Games Common
open Common.Hop (Tools tools)
open Common (Game)
open scoped ENNReal

theorem idle (C : Caps) (s r pk T) (u : IdealSigner.Use) (set) :
    Reduction.code (bare C) .real s r pk T u (⟨[], []⟩, set) = pure none ∧
    Reduction.simulate (bare C) r pk T u (⟨[], []⟩, set) = pure none := by
  cases u <;> simp [Reduction.code, Reduction.simulate, IdealSigner.use, bare, Attempts.get]

theorem unguard_bare (C : Caps) (B : Reduction.Inner) : (Reduction.core (bare C) .real false).chance B ≤
    (Reduction.plain (bare C) fun A => keyLaw.map (Common.image A)).chance B := by
  refine on_le _ (fun _ σ s => σ.2 = s ∧ s.tries = ⟨[], []⟩) (fun g F F' u => ?_) (fun g x σ s F F' e u => ?_)
    (fun g a σ s e => ?_) B
  · simp only [Shared.Gauss.Core.fixed_sample, fixed_pure, PMF.bind_map, comp_def, avg_bind, avg_pure]
    exact avg_le_avg fun A _ => avg_le_avg fun s _ => u _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨k, ⟨A, T, named, t, set⟩⟩ := σ
    obtain ⟨rfl, e⟩ := e
    dsimp only at e; subst e
    rcases x with y | ⟨cls, rho⟩ | v
    · simp only [Reduction.reply, fixed_map, avg_map]
      exact avg_le_avg fun r _ => u _ _ _ ⟨rfl, rfl⟩
    · simp only [Reduction.reply, fixed_map, avg_map, fixed_pure, avg_pure]
      refine u _ _ _ ⟨rfl, ?_⟩
      cases named <;> rfl
    · rcases named with _ | ⟨cls, rho⟩
      · simp only [Reduction.reply, fixed_map, avg_map, fixed_pure, avg_pure]
        exact u _ _ _ ⟨rfl, rfl⟩
      · simp only [Reduction.reply, (idle C k cls.row _ T v set).1, (idle C k cls.row _ T v set).2, fixed_map, avg_map,
          fixed_pure, avg_pure]
        exact u _ _ _ ⟨rfl, rfl⟩
  · obtain ⟨e, -⟩ := e
    subst e; rw [fixed_map, map_true, ← avg_true]
    have one (b d : Bool) : indB (b && d) ≤ indB b := by cases b <;> cases d <;> simp [indB]
    exact avg_le_avg fun b _ => one ..

theorem summed : Summed := by
  intro C a D h1 h2
  refine (Reduction.splits tools (bare C) D).trans (sum_le_sum fun κ _ => ?_)
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have c := (plants tools (bare C) ((oneKey (bare C) κ).run D)).trans (unguard_bare C _)
  have e := (c.trans (Reduction.to_key _ _)).trans (add_le_add (Reduction.to_sis _ _) le_rfl)
  refine (tests tools _ _).trans ((moves_step tools _ _ a h1 h2).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (chance_nonneg _ _) (e.trans_eq (by ring)) θ)
      (Real.rpow_nonneg (Chain.psibar_nonneg a) _))))
end MoulinMajority.AllKeys
