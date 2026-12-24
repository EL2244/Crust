import Refine.SeedEngine.Proof.After.Base
import Refine.SeedEngine.Proof.Plan.Reduced
/-! # The calls that read and give elements modulo p and lists of lane numbers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

theorem stillOpen_true {r : run.Run} (n : Usize) (g : StillOpen r n) : run.Run.open_until r n ⦃ b => b = true ⦄ := by
  have e : r.done ≤ n := by have := g.2; scalar_tac
  unfold run.Run.open_until
  simp only [stageEq_eq, bind_tc_ok]
  rcases g.1 with c | c <;> simp [c, e]

theorem givesShort_holds : GivesShort := by
  intro r i
  refine ⟨fun h => ?_, fun l h0 g h4 hr h5 => ?_, fun l h0 h1 h2 h3 h4 => ?_⟩
  · unfold run.Run.p store.Store.point
    step as ⟨d, e⟩
    rw [← e]
    cases d <;> simp only [store.Data.p] <;> first | exact empty_spec _ | simp [deref_val]
  · obtain ⟨h1, h2, h3⟩ := g
    unfold run.Run.give_p run.Run.impl.given
    simp only [bind_assoc_eq]
    step with node_at i h1 as ⟨n, hn⟩
    simp only [hn, ringEq_eq, h2, h4, bind_tc_ok, decide_true, if_true]
    step with stillOpen_true _ h5 as ⟨b, hb⟩
    rw [show massert (b = true) = ok () by simp [massert, hb], bind_tc_ok]
    step with node_at i h1 as ⟨n', hn'⟩
    rw [show massert (l.len = n'.count) = ok () by
      simp only [massert]; rw [if_pos (UScalar.eq_of_val_eq (by rw [hn', h3]; simp))], bind_tc_ok,
      Range.reduced_ok (show InRange .P26 (.P l) from hr), bind_tc_ok]
    step as ⟨_, back, _, e⟩
    simp [e]
  · unfold run.Run.give_picks
    step with shown_at i h1 as ⟨n, hn⟩
    subst hn
    step with stillOpen_true _ h4 as ⟨b, hb⟩
    rw [show massert (b = true) = ok () by simp [massert, hb], bind_tc_ok,
      show massert ((shown r.plan i.val).given = true) = ok () by simp [massert, h2], bind_tc_ok,
      show massert (l.len = (shown r.plan i.val).count) = ok () by
        simp only [massert]; rw [if_pos (UScalar.eq_of_val_eq (by rw [h3]; simp))], bind_tc_ok]
    step as ⟨_, back, _, e⟩
    simp [e]

end Refine.SeedEngine.Batch.Proof.After
