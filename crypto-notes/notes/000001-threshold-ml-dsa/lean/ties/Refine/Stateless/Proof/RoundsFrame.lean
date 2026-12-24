import Refine.Stateless.Proof.RoundsBase
/-! # The frames of the early rounds -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless

variable [nunatak_stateless.Ext] {F : _ × Bool} {k : keys.Keys}
theorem open_bytes_kept {r : party.Run} {e} (h : (kept r, r.done) = F) : Part (party.Run.open_bytes r e) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.open_bytes
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
omit [nunatak_stateless.Ext] in
theorem receive_dealt_kept {r : party.Run} {x} (h : (kept r, r.done) = F) : Part (party.Run.receive_dealt r x) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.receive_dealt
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
theorem proof_round_kept {r : party.Run}  (h : (kept r, r.done) = F) : Part (party.Run.proof_round r k) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.proof_round
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
theorem hear_other_kept {r : party.Run} {x} (h : (kept r, r.done) = F) : Part (party.Run.hear_other r k x) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.hear_other
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
theorem hear_dealer_kept {r : party.Run} {x a} (h : (kept r, r.done) = F) : Part (party.Run.hear_dealer r k x a) fun y => (kept y.2.1, y.2.1.done) = F := by
  unfold party.Run.hear_dealer
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
theorem hear_proofs_kept {r : party.Run} {p} (h : (kept r, r.done) = F) : Part (party.Run.hear_proofs r k p) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.hear_proofs
  repeat' first
    | with_reducible refine Part.use (hear_other_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (hear_dealer_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
theorem dealer_proof_kept {r : party.Run}  (h : (kept r, r.done) = F) : Part (party.Run.dealer_proof r k) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.dealer_proof
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
theorem verdicts_same (r : party.Run) (k p) : Part (party.Run.verdicts r k p) fun y => y.2 = r := by
  unfold party.Run.verdicts
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
  all_goals rfl
theorem unmask_same (r : party.Run) (k x) : Part (party.Run.unmask r k x) fun y => y.2 = r := by
  unfold party.Run.unmask
  repeat' first

    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
  all_goals rfl

omit [nunatak_stateless.Ext] in
theorem add_part (x y : Usize) : Part (x + y) fun z => z.val = x.val + y.val := fun z e => by
  have := UScalar.add_equiv x y
  simp only [e] at this
  exact this.2.1
theorem evaluator_kept {r : party.Run} {p v} (hr : r.round.val ≤ r.exchanges.val + 2) (h : (kept r, r.done) = F) :
    Part (party.Run.evaluator_round r k p v) fun y => (kept y.2, y.2.done) = F := by
  unfold party.Run.evaluator_round
  repeat' first
    | with_reducible refine Part.use (add_part _ _) fun _ _ => ?_
    | with_reducible refine Part.use (verdicts_same _ _ _) fun ⟨_, _⟩ e => ?_; dsimp only at e; subst e
    | with_reducible refine Part.use (open_bytes_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (receive_dealt_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (proof_round_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.use (hear_proofs_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
  all_goals (exfalso; scalar_tac)
theorem dealer_kept {r : party.Run} {p} : Part (party.Run.dealer_round r k p) fun y => kept y.2 = kept r := by
  unfold party.Run.dealer_round
  have h : (kept r, r.done) = (kept r, r.done) := rfl
  generalize hF : (kept r, r.done) = F at h
  repeat' first
    | with_reducible refine Part.use (dealer_proof_kept (by assumption)) fun _ _ => ?_
    | with_reducible refine Part.tried (fun _ _ => ?_) fun _ _ => ?_
    | with_reducible refine Part.bind fun _ _ => ?_
    | with_reducible refine Part.pair ?_
    | with_reducible refine Part.ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine Part.ret ?_
    | assumption
  all_goals first | rfl | exact congrArg Prod.fst (Eq.trans (by assumption) hF.symm)
theorem early (r : party.Run) (p v y r') : (party.Run.dealer_round r k p = ok (y, r') → Early r r') ∧
    (r.round.val ≤ r.exchanges.val + 2 → party.Run.evaluator_round r k p v = ok (y, r') → Early r r' ∧ r'.done = r.done) :=
  ⟨fun h => early_of (dealer_kept _ h), fun hr h =>
    ⟨early_of (congrArg Prod.fst (evaluator_kept hr rfl _ h)), congrArg Prod.snd (evaluator_kept hr rfl _ h)⟩⟩

end Refine.Stateless.Round
