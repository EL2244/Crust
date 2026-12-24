import Refine.Pingo.Proof.Steps.Roots.Open
import Refine.PingoHelped.Proof.Steps.Frame
/-! # The name of a pool and the steps of the engine -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes kappaWidths)
open ControlFlow
variable {Γ : Family} {σ β γ : Type}

theorem gave_err {S : glaze_helped.session.Pool → Stage → Prop} {q s} (h : S q s) (e : Abort) : Runs (ok (.Err e, q)) (some (.error e, s)) (Gave S) :=
  Runs.ok ⟨rfl, h⟩
theorem gave_ok {S : glaze_helped.session.Pool → Stage → Prop} {q s} (h : S q s) (out : alloc.vec.Vec U8) :
    Runs (ok (.Ok out, q)) (some (.ok (bytes out.val), s)) (Gave S) := Runs.ok ⟨rfl, h⟩

variable [glaze_helped.Ext] [Loose] {key : glaze_helped.key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c

include h
theorem due_step : glaze_helped.session.Pool.roots_due p ⦃ r => r = match s with | .coins _ e => O.verdict e | _ => false ⦄ := by
  have := h.2.2
  unfold glaze_helped.session.Pool.roots_due
  cases e : p.stage <;> rw [e] at this <;> cases s <;> first | exact this.elim | skip
  all_goals simp only [spec_ok]
  obtain ⟨-, rfl, -⟩ := this
  rw [c.meets.verdict, bind_tc_ok]
  split <;> simp_all

theorem coins_step (x : Slice U8) : Runs (glaze_helped.session.Pool.coins p x) (Signer.pooling (Signer.coins O) (bytes x.val) s) (Gave (Stands K O live key)) := by
  obtain ⟨hk, hl, this⟩ := h
  have en : Stands K O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  unfold glaze_helped.session.Pool.coins
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;> first | exact this.elim | exact Runs.ok ⟨rfl, en⟩ | skip
  rename_i pid e' _ _
  obtain ⟨rfl, rfl, lv⟩ := this
  simp only [c.meets.verdict, bind_tc_ok, Signer.pooling, Signer.coins, run_bind, run_need, arc_deref, hk, parts_eq]
  cases hv : O.verdict e'
  swap
  · simp only [if_true, Bool.true_eq_false, if_false]; exact gave_err en _
  simp only [Bool.false_eq_true, if_false, if_true, Option.bind_eq_bind, Option.bind_some, run_get, run_ends]
  have st := c.meets.step e' _ x lv
  rcases hy : O.step e' (bytes x.val) with _ | y <;> rw [hy] at st
  · rw [show engine.Engine.step_on e' (partsOf key) x = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st fun r hr => ?_)
    rcases r with (⟨e2, out⟩ | cs) | a <;> rcases y with a' | (y | y) <;> first | exact hr.elim | skip
    · obtain ⟨rfl, h2, h3⟩ := hr
      have := gave_ok (S := Stands K O live key) (q := { p with stage := .Coins pid y.1 }) (s := .coins (bytes pid.val) y.1) ⟨hk, hl, rfl, rfl, h3⟩ out
      rw [h2] at this; rw [branch_ok, bind_tc_ok]; exact this
    · rw [branch_ok, bind_tc_ok]; exact gave_err en _
    · cases (show a = a' from hr)
      rw [branch_err, bind_tc_ok]
      simp only [residual_err, bind_tc_ok]
      exact gave_err en _

theorem start_step (x : Slice U8) : Runs (glaze_helped.session.Pool.start p x) (Signer.pooling (K.start O) (bytes x.val) s) (Gave (Stands K O live key)) := by
  obtain ⟨hk, hl, this⟩ := h
  have en : Stands K O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  have m := c.words.max
  have sl := c.set_length
  have T17 := (Nm.row_small c.isKey.group.row.1).2.2.2
  have pl := c.isKey.set.2.2.2
  have jT := K.j.2
  unfold glaze_helped.session.Pool.start glaze_helped.session.Pool.listed
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;> first | exact this.elim | skip
  any_goals (simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]; exact gave_err en _)
  rename_i req fresh _ _
  obtain ⟨rfl, rfl, lr⟩ := this
  simp only [arc_deref, bind_tc_ok, hk, Signer.pooling, Signer.start, run_bind, run_get, run_need, Option.bind_eq_bind, Option.bind_some,
    bind_assoc, bytes_length]
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨i, hi⟩
  by_cases q : x.val.length = 32 * Γ.row.T
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg q]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]; exact gave_err en _
  rw [if_neg (by simp; scalar_tac), if_pos q]
  simp only [bind_assoc]
  refine Runs.step ?_; step as ⟨i3, h3⟩
  refine Runs.step ?_; step as ⟨w, hw1, hw2⟩
  rw [Nm.full_index, bind_tc_ok, ne_of_eq _ (slice_eq w _), bind_tc_ok]
  have same : w.val = fresh.to_slice.val ↔ ((bytes x.val).drop (32 * K.j)).take 32 = bytes fresh.val := by
    rw [← bytes_drop, ← bytes_take, bytes_inj, hw1, h3, ha, pl, to_slice_val]; simp [List.slice]
  by_cases q2 : w.val = fresh.to_slice.val
  swap
  · simp only [q2, decide_false, Bool.not_false, if_true, if_neg (mt same.2 q2), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact gave_err en _
  simp only [q2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_pos (same.1 q2), bind_assoc]
  refine Runs.step (spec_mono (pool_spec c.laws key.group.val.kid (alloc.vec.Vec.deref req) x (by simp [Short] at lr ⊢; omega)
    (by simp [Short]; omega)) fun pid hp => ?_)
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, arc_deref, hk, parts_eq]
  rw [deref_val, c.isKey.group.names.1] at hp
  have st := c.meets.start pid p.layout (by rw [hl.1, hl.2]; exact c.pos) (by rw [hl.1, hl.2]; exact c.most)
  rw [hl.1, hl.2, hp] at st
  rcases hy : O.start (poolName K.kid (bytes req.val) (bytes x.val)) K.blocks K.size with _ | y <;> rw [hy] at st
  · rw [show engine.Engine.start_on (partsOf key) pid p.layout = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st ?_)
    rintro _ ⟨⟨e1, out⟩, rfl, h1, h2, h3⟩
    simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
    have := gave_ok (S := Stands K O live key) (q := { p with stage := .Coins pid e1 }) (s := .coins _ y.1) ⟨hk, hl, hp, h1, h3⟩ out
    rw [show bytes out.val = y.2 from h2] at this; exact this

end Refine.PingoHelped
