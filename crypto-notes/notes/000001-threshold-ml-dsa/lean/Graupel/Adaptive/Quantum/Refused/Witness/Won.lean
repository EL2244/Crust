import Common.Threshold.Proof.Idle
import Graupel.Adaptive.Quantum.Refused.Proof
import Graupel.Adaptive.Quantum.Refused.Witness.Spec
import Graupel.Adaptive.Quantum.Witness.StrongGames
import Graupel.Adaptive.Whole.Witness.Claims
/-! # Proof that the stricter strong games are won after a refused command -/
noncomputable section
namespace Graupel.Adaptive.Strong.Refused
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Graupel.Falls
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type}
theorem behind_spoilt (i run) (A : Threshold.Adversary (scheme F T N) α) :
    (Refused.sieve F T N).run (spoilt F T N i run A) = (Refused.sieve F T N).run A := by
  funext y
  rw [Refused.sieve, run_eq, run_eq, spoilt, serve_seq, _root_.map_bind, map_eq_pure_bind _ (Prog.serve _ (A y) _)]
  refine congrArg _ (funext fun r => ?_)
  rw [serve_seq, serve_call]
  simp only [host, Model.sieve]
  split_ifs with a b
  · rfl
  · exact (b trivial).elim
  · rfl
theorem free (win : List Mark → Goal (scheme F T N) α) (i run A) :
    Refused.success F T N win (spoilt F T N i run A) = Refused.success F T N win A := by
  rw [Refused.transfer, behind_spoilt, ← Refused.transfer]
theorem lost_log (w : Log (scheme F T N)) (i run) (C : Finset Party) (c : ∀ j ∈ C, w.Corrupt j) (sub : insert i C ⊆ (committee T N).parties)
    (many : T ≤ #(insert i C)) (pk) (s : w.Started i run (.reshare ⟨pk, committee T N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))) :
    ¬ (model F T N).Protects w true ⟨pk, committee T N⟩ := fun p => by
  refine Nat.not_lt_zero _ (p.2 ⟨pk, ⟨0, ∅, ()⟩⟩ (.next .first ⟨.inr (0, ∅), ?_⟩))
  rw [if_pos rfl]
  refine many.trans (card_le_card fun j m => mem_filter.2 ⟨sub m, ?_⟩)
  rcases mem_insert.1 m with rfl | m
  · exact .inl ⟨j, rfl, run, s⟩
  · exact .inr fun hn => hn.2 ⟨j, rfl, c j m, fun z => z.1⟩
open Graupel.Adaptive.Control Graupel.Adaptive.Strong.Control
open Graupel.Control (asks breaker)
theorem won_strict (C : Finset Party) (msg i run) (few : #C < T) :
    1 ≤ Refused.success F T N (hashGoal F T N) (spoilt F T N i run (doubled F T N (winner F T N C msg))) ∧
    1 ≤ Refused.success F T N (pointGoal F T N) (spoilt F T N i run (copies F T N 1 (winner F T N C msg))) := by
  have w : 1 ≤ forgeHashes F T N (doubled F T N (winner F T N C msg)) :=
    (Adaptive.Control.won E F T N C msg few).2.2.2.symm.le.trans (plainWins E F T N _)
  rw [free, free]
  exact ⟨w.trans ((transfers_hold E F T N).2.2 _), (w.trans (offHashOffPoint E F T N _)).trans ((transfers_hold E F T N).2.1 _)⟩
theorem still (P : α → Prop) (p : Prog Oracle Oracle.Ans α) (h : Leaves P p) (s) :
    Leaves (fun r => P r.1 ∧ r.2 = s) ((Adaptive.Control.lifted F T N (asks F T N p)).serve (Strong.answer F T N) s) := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lost_play (msg) (i : Party) (mem : i.val < N) :
    forgeHashes F 1 N (spoilt F 1 N i 0 (doubled F 1 N (winner F 1 N ∅ msg))) = 0 := by
  unfold forgeHashes Strong.success
  refine Common.Threshold.Witness.Idle.pr_zero _ _ (Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun d _ => ?_)
  show Leaves _ ((spoilt F 1 N i 0 (doubled F 1 N (winner F 1 N ∅ msg)) (d.1, fun _ => none)).serve (Strong.answer F 1 N)
    (⟨⟨d.1, []⟩, d.2.1, d.2.2⟩, []) >>= fun r => hashGoal F 1 N r.2.2 r.1 r.2.1)
  rw [spoilt, serve_seq, LawfulMonad.bind_assoc]
  refine Leaves.bind (P := fun r => r.1.1.origin = ⟨d.1.pk, committee 1 N⟩ ∧ r.2 = (⟨⟨d.1, []⟩, d.2.1, d.2.2⟩, [])) ?_ fun r ⟨a, b⟩ => ?_
  · simp only [doubled, winner, toList_empty, Adaptive.Control.falls, pure_bind, Finset.notMem_empty, false_imp_iff, implies_true, if_true, id_map']
    rw [serve_map, map_eq_pure_bind]
    refine Leaves.bind (still F 1 N (fun f : Forgery types => f.origin = ⟨d.1.pk, committee 1 N⟩) _ ?_ _) fun r u => u
    repeat (first | exact rfl | refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ?_)
  · rw [serve_seq, serve_call, b, Strong.answer, Common.Threshold.Refused.Proof.answer_step, if_pos ⟨by simp [Log.Corrupt], ⟨by simp [blocks, Log.add], by
      have : attempts F 1 N (Log.add ⟨d.1, []⟩ (.step i 0 (.inl (.reshare ⟨d.1.pk, committee 1 N⟩ ⟨0, ∅, ()⟩ (.inr (0, ∅)))) Output.refused [])) = ∅ := by
        ext x; simp [attempts, Log.Started, Log.add]; intro _ _ _ _ _ e; cases e
      exact this ▸ by simp⟩, fun _ t ⟨o, n, m⟩ => by simp at m⟩]
    intro c
    obtain ⟨⟨f, s⟩, _⟩ := r
    show Leaves _ (hashGoal F 1 N _ (f, s) ⟨Log.add ⟨d.1, []⟩ (.step i 0 _ Output.refused []), _, _⟩)
    simp only [hashGoal, Model.valid, LawfulMonad.bind_assoc, pure_bind]
    refine Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ =>
      Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => fun ⟨⟨_, p⟩, _⟩ => ?_
    have a' : f.origin = ⟨d.1.pk, committee 1 N⟩ := a
    rw [a'] at p
    exact lost_log F 1 N _ i 0 ∅ (by simp) (by simpa [committee] using mem) (by simp) _ ⟨_, _, List.mem_cons_self ..⟩ p
theorem won : Won := fun _ F N msg i =>
  ⟨fun T run => ⟨fun _ win A => free F T N win i run A, fun C few => won_strict F T N C msg i run few⟩, lost_play F N msg i⟩
end Graupel.Adaptive.Strong.Refused
