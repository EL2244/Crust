import Refine.PingoHelped.Proof.Ahead.Values
import Refine.PingoHelped.Proof.Ahead.Names
import Refine.PingoHelped.Proof.Draws
/-! # Helpers ahead: the frame of a step -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
variable {Γ : Family}

variable [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live) {p s} (h : Stands key H O live p s)
include c
theorem Ctx.rigged {z} (hz : IsSizes z Γ H.Z) : Rigged H.rig (partsOf key) H.Z z :=
  ⟨c.c.words, ⟨_, c.c.isKey.parts⟩, c.c.isKey.group.row.2.2, hz⟩
omit [glaze_helped.Ext] c in
theorem parts_eq' : glaze_helped.session.parts key = ok (partsOf key) := by
  simp only [glaze_helped.session.parts, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, partsOf]
set_option linter.unusedSectionVars false in
theorem parts_eq : glaze_helped.session.parts key = ok (partsOf key) := parts_eq'
/-- The signers are the first places. -/
theorem Ctx.active : nats key.active.val = H.K.active ∧ H.K.active.length = Γ.row.active ∧ H.K.active = (signing Γ).map H.K.party ∧ H.key.turns = 1 := by
  have f := c.c.facts
  have e : H.K.active = (signing Γ).map H.K.party := by
    rw [Signer.active, if_pos c.named, signing, List.map_take, List.ofFn_eq_map]
  refine ⟨c.c.isKey.set.2.1, by rw [e, signing]; simp; omega, e, ?_⟩
  rw [Signer.turns, if_pos c.named]
theorem Ctx.place : key.place.val = H.K.j := c.c.isKey.set.2.2.2
theorem Ctx.row : OnRow key.group.val.d Γ.row := c.c.row
omit [glaze_helped.Ext] c in
theorem gave_err {S : glaze_helped.ahead.pool.Pool → Stage → Prop} {q s} (h : S q s) (e : Abort) : Runs (ok (.Err e, q)) (some (.error e, s)) (Gave S) :=
  Runs.ok ⟨rfl, h⟩
omit [glaze_helped.Ext] c in
theorem gave_ok {S : glaze_helped.ahead.pool.Pool → Stage → Prop} {q s} (h : S q s) (out : alloc.vec.Vec U8) {b} (e : bytes out.val = b) :
    Runs (ok (.Ok out, q)) (some (.ok b, s)) (Gave S) := Runs.ok ⟨e, h⟩
omit [glaze_helped.Ext] c in
theorem run_sure {β : Type} (x : Except Abort β) (s : Bytes) : (sure' x s).run = some (x.map (·, s)) := rfl
theorem signs_spec {q : pool.Pool} (hk : q.key.val = key) (hz : IsSizes q.z Γ H.Z) : pool.Pool.signs q = ok (decide (Signs H.rig)) := by
  have := c.place; have := hz.2.2.2.2.2.1
  unfold pool.Pool.signs
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, hk]
  congr 1
  exact decide_eq_decide.2 (by unfold Signs; constructor <;> intro _ <;> scalar_tac)

end Refine.PingoHelped.Ahead
