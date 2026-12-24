import Refine.Pingo.Proof.Steps.Read
import Refine.PingoHelped.Proof.Steps.Stands
/-! # Steps that read -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs loop_turn)
variable {α β γ δ : Type}

variable {r : wire.Reader} {s : Bytes}

variable [glaze_helped.Ext]
theorem arrays_reads (h : Left r s) (N n : Usize) : Reading (fun a b => a.val.map (bytes ·.val) = b ∧ b.length = n.val)
    (glaze_helped.session.arrays N r n) r (many n.val (take N.val)) s := by
  unfold glaze_helped.session.arrays glaze_helped.session.arrays_loop
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × alloc.vec.Vec (Std.Array U8 N)) => x.1.b = r.b ∧ Left x.1 s ∧ x.2.val.map (bytes ·.val) = ys)
    _ n _ s ⟨rfl, h, rfl⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3⟩
    have : out.val.length = k.val := by rw [← hl, ← h3]; simp
    simp only [glaze_helped.session.arrays_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (take N.val s).run)]
    refine (array_reads h2 N).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      exact ⟨_, rfl, b1.trans h1, b3, by simp [ho, b2, ← h3]⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3⟩
    simp only [glaze_helped.session.arrays_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl⟩, h2⟩
theorem scores_reads (h : Left r s) (n : Usize) : Reading (fun a b => nats a.val = b ∧ b.length = n.val ∧ ∀ o ∈ b, o < 2 ^ 13)
    (glaze_helped.session.scores r n) r (many n.val score') s := by
  unfold glaze_helped.session.scores glaze_helped.session.scores_loop
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × alloc.vec.Vec U16) => x.1.b = r.b ∧ Left x.1 s ∧ nats x.2.val = ys ∧ ∀ o ∈ ys, o < 2 ^ 13)
    _ n _ s ⟨rfl, h, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3, h4⟩
    have : out.val.length = k.val := by rw [← hl, ← h3]; simp
    simp only [glaze_helped.session.scores_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (score' s).run)]
    refine (score_reads h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, b1.trans h1, b3, by rw [ho, nats_append, ← h3, ← b2.1]; rfl, fun o ho => ?_⟩
      rcases List.mem_append.1 ho with m | m
      exacts [h4 o m, List.mem_singleton.1 m ▸ b2.2]
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3, h4⟩
    simp only [glaze_helped.session.scores_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, ⟨h3, hl, h4⟩, h2⟩
theorem folding_reads (h : Left r s) : Reading (fun a b => Holds a.val b) (glaze_helped.session.read_folding r) r (many 19 element') s := by
  unfold glaze_helped.session.read_folding glaze_helped.session.read_folding_loop
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  rw [show many 19 element' = many params.FOLD.val element' by rw [f]]
  refine mapM_loop _ _ (fun ys s (x : wire.Reader × Std.Array field.Fe 19#usize) => x.1.b = r.b ∧ Left x.1 s ∧ Holds (x.2.val.take ys.length) ys)
    _ _ _ s ⟨rfl, h, by simp [Holds]⟩ ?_ ?_
  · rintro k it it' ⟨r1, out⟩ ys s hk e hl ⟨h1, h2, h3⟩
    simp only [glaze_helped.session.read_folding_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [← Option.map_id' (x := (element' s).run)]
    refine (field_reads h2).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
      step as ⟨o, ho⟩
      refine ⟨_, rfl, b1.trans h1, b3, ?_⟩
      have l : out.val.length = 19 := by simp
      have : o.val.take (ys ++ [v]).length = out.val.take ys.length ++ [u] := by
        rw [ho, List.length_append, List.length_singleton, hl, Array.set_val_eq, List.take_succ_eq_append_getElem (by simp; omega)]
        simp [List.take_set_of_le]
      rw [this]; exact h3.snoc b2
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨_, rfl, b1.trans h1, rfl⟩
  · rintro it it' ⟨r1, out⟩ ys s e hl ⟨h1, h2, h3⟩
    simp only [glaze_helped.session.read_folding_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by rwa [List.take_of_length_le (by simp; omega)] at h3, h2⟩
theorem other_reads (h : Left r s) (mine : Bool) (own : Slice U8) (n : Usize) : Reading (fun a b => bytes a.val = b)
    (glaze_helped.session.read_other mine own r n) r (if mine then pure (bytes own.val) else take n.val) s := by
  unfold glaze_helped.session.read_other
  cases mine
  · simp only [Bool.false_eq_true, if_false]
    unfold Reading
    rw [← Option.map_id' (x := (take n.val s).run)]
    refine (take_reads h n).map (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
    · simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq, spec_ok]
      exact ⟨b1, b2.1, b3⟩
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err, spec_ok]
      exact ⟨b1, trivial⟩
  · simp only [if_true, to_vec_eq, bind_tc_ok]
    exact Runs.ok (y := Except.ok _) ⟨rfl, rfl, h⟩

end Refine.PingoHelped
