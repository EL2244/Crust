import Sylvanite.Witness.TokDesk.Odds
import Sylvanite.Witness.TokDesk.RunsA
import Sylvanite.Witness.TokDesk.RunsB
import Sylvanite.Witness.TokDesk.RunsC
import Sylvanite.Witness.TokDesk.RunsD
import Sylvanite.Proof.Impl.Tokens.DeskFacts
import Sylvanite.Proof.Math.Ind.Core
/-! The losses, and what they mean for simulators. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Desk.Weak
open Final hiding Bytes
open Final.Model

/-- For every simulator, some adversary tells the client from the ideal one. -/
def Unlike (μ : Kind') : Prop := ∀ Y : Simulation M₀ Empty Empty.elim, ∃ A,
  1 / 4 ≤ gap (game (μ Impl.Tok.Cl.L) A true) (law (Y.play feed lim 600 day K A) true)

theorem quarter {a b c : ℝ≥0∞} (h : 1 / 2 ≤ gap a b) : 1 / 4 ≤ gap a c ∨ 1 / 4 ≤ gap b c := by
  by_contra n
  simp only [not_or, not_le] at n
  have := h.trans_lt ((Ind.gap_trans a c b).trans_lt (ENNReal.add_lt_add n.1 (by rw [gap, sup_comm]; exact n.2)))
  rw [show (1 / 4 + 1 / 4 : ℝ≥0∞) = 1 / 2 by
    rw [← ENNReal.add_halves (1 / 2), div_eq_mul_inv (1 / 2), one_div 2, ← ENNReal.mul_inv (by simp) (by simp), one_div]; norm_num] at this
  exact lt_irrefl _ this

theorem Loses.unlike {μ} : Loses μ → Unlike μ := fun ⟨A, _, h⟩ Y =>
  (quarter h).elim (⟨_, ·⟩) fun g => ⟨_, (facts feed lim 600 day K Y le_rfl).1 A ▸ g⟩
theorem LosesOne.unlike {μ} : LosesOne μ → Unlike μ := fun ⟨A, _, h⟩ Y =>
  (quarter h).elim (⟨_, ·⟩) fun g => ⟨_, (facts feed lim 600 day K Y le_rfl).2.1 A ▸ g⟩

theorem start_no_file (j : Job) (P c f u n) : (j.start P c f u n).1 ≠ .file := by
  unfold Job.start; dsimp only; repeat' split
  all_goals simp

/-- The ideal client asks for no list at a start. -/
theorem never_file (Y : Simulation M₀ Empty Empty.elim) (h f j) (l : List (Query lists)) (s) (p : List View) :
    (fun o => last .file ((p ++ o.1).map blank)) <$> wrap (ideal feed lim 600 day K Y) (script see (l ++ [.start h f j])) s =
      (fun _ => false) <$> wrap (ideal feed lim 600 day K Y) (script see (l ++ [.start h f j])) s := by
  induction l generalizing s p with
  | nil =>
    obtain ⟨s, σ⟩ := s
    simp only [List.nil_append, script, wrap_bind, wrap_call, ideal, pure_bind, map_pure]
    refine congrArg Comp.pure (decide_eq_false ?_)
    simp only [see, List.map_append, List.map_singleton, List.getLast?_concat, Option.some.injEq]
    repeat' split
    rotate_left; iterate 2 simp [blank]
    rename_i x c _ _
    have := start_no_file x day c.1 f (s.now.1 + j) (s.now.1 + c.2.lead + j)
    generalize (Job.start ..).1 = o at this ⊢
    cases o <;> simp_all [blank]
  | cons q l ih =>
    simp only [List.cons_append, script, wrap_bind, wrap_call, map_bind, wrap_map, Functor.map_map]
    exact congrArg _ (funext fun o => by simpa only [List.append_assoc, List.singleton_append] using ih o.2 (p ++ [see q o.1]))

theorem fetching_unlike : Unlike fetching := fun Y => ⟨_, by
  have := congrArg law (never_file Y 1 (bytes (ask 111).text).deref 0 (bare fetchingRun).dropLast ({ now := (0, ()) }, Y.init) [])
  refine le_trans (by gcongr; norm_num) (gap_half (sure fetching_run) ?_)
  simp only [Simulation.play, wrap_map, Functor.map_map]
  erw [this]
  simp [law, PMF.map_apply]⟩

theorem weak_lose : ∀ μ ∈ [demanding, keyGated, countGated, tagged, repeating, oneShelf, keeping, hasty, locked, sticky, timeless,
    opening, thrifty, punctual, loyal, dateless, unleased, eager, clocked, cramped, telling, twice, bare'], Loses μ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨loses_of_shape demanding_run, loses_of_shape keyGated_run, loses_of_shape countGated_run, loses_of_shape tagged_run,
    loses_of_shape repeating_run, loses_of_shape oneShelf_run, loses_of_shape keeping_run, loses_of_shape hasty_run,
    loses_of_shape locked_run, loses_of_shape sticky_run, loses_of_shape timeless_run, loses_of_shape opening_run,
    loses_of_shape thrifty_run, loses_of_shape punctual_run, loses_of_shape loyal_run, loses_of_shape dateless_run,
    loses_of_shape unleased_run, loses_of_shape eager_run, loses_of_shape clocked_run, loses_of_shape cramped_run,
    loses_of_shape telling_run, loses_of_link twice_run, loses_of_link bare_run⟩

theorem masked_lose : (∀ μ ∈ [noTried, noKept, noLease, noNext, noNow, noLead], Loses μ) ∧ ∀ μ ∈ [noTried, noKept, telling], LosesOne μ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨loses_of_shape tried_run, loses_of_shape kept_run, loses_of_shape lease_run, loses_of_shape next_run, loses_of_shape now_run,
    loses_of_shape turn_run⟩, loses_one tried_one, loses_one kept_one, loses_one telling_one⟩

end Sylvanite.Tok.Desk.Weak
