import MoulinHelped.Witness.Controls.GamePass
import MoulinHelped.Witness.Controls.RunShowBlindPads
import MoulinHelped.Witness.Controls.RunShowPass
open Shared.Gauss Moulin
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem pass_kept (T : Table G3) (δ : Party G3 → ℕ → Pair) (W : World G3) (a : PrepRun G3) (κ : PrepResult G3) (I : SessionId G3)
    (F : (Response G3 × World G3) × (U1 G3).σ → ℝ≥0∞) (Q : Fp → ℝ≥0∞) (hQ : ∑ g, Q g ≤ 1)
    (hF : ∀ u (v : Fp), F ((.quiet, { W with committed := W.committed ++ [(I, u)] }), ((some v, false) : (U1 G3).σ)) = Q v)
    (hlost : ∀ z o, F (z, ((o, true) : (U1 G3).σ)) = 0)
    (hn : a.transcript.task.receivers = ∅) (ho : a.transcript.task.padSet a.party = univ) (hr : a.transcript.sid = some I) (hp : W.committed.lookup I = none)
    (hi : ∃ n ∈ W.index a.transcript, n < G3.maxRuns) :
    avg ((World.commit W (redrawnMode T δ) a κ) s1) F ≤ (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  simp only [World.commit, hr, Option.elim, hp, Option.isSome_none, Bool.false_eq_true, if_false, redrawnMode, fixedMode,
    fixDith, Mode.fixT, mode']
  split_ifs with hS
  · simp only [Functor.map, StateT.map, bind, StateT.bind, pure, PMF.pure_bind]
    erw [PMF.pure_bind, avg_pmf_pure]
    exact le_trans (le_of_eq (hlost _ _)) bot_le
  · simp only [Functor.map, StateT.map, bind, StateT.bind, Above.pick, pure, PMF.map_bind]
    simp only [Tool.Hyb.avg_bind', avg_pmf_pure]
    simp only [U1, s1, Transcript.after_t, Task.after_new, hn, avg_pmf_pure]
    have hown (u : Party G3 → OutputShares) :
        ({ runs := W.runs, tags := W.tags, tables := W.tables, committed := W.committed ++ [(I, u)] } : World G3).own a =
          W.own a := rfl
    simp only [hown, lookup_snoc _ _ _ hp, Option.getD_some, Pi.add_apply, Pi.single_eq_same, Prod.fst_add]
    refine (Tool.Hyb.avg_mono _ fun aim => ?_).trans (Tool.Hyb.avg_const _ _).le
    simp only [PMF.pure_map, avg_pmf_pure, Option.isNone_none, and_true, if_true]
    have hnot : a.party ∉ a.transcript.task.receivers := by rw [hn]; exact Finset.notMem_empty _
    have hP : W.pads a.transcript a.party = univ := by
      rw [World.pads_old W hnot, ← Task.side_old hnot, ho, show G3.corrupt = ∅ from rfl, Finset.sdiff_empty]
    simp only [World.added, Pi.add_apply, Pi.single_eq_same, Prod.fst_add, ho, hP, ← add_assoc]
    refine le_trans (le_of_eq (congrArg _ (funext fun π => hF _ _))) ?_
    exact pad_shift_le a.party _ Q hQ

end MoulinHelped.Ablation.Game
