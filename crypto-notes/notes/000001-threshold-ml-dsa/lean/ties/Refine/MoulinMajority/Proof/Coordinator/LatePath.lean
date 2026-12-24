import Refine.MoulinMajority.Proof.Coordinator.Turn
import Refine.MoulinMajority.Proof.Prepare.Follows
open Common
/-! # A turn of a batch past the commit point, up to the follower's round -/
noncomputable section
namespace Refine.Moulin.Coordinator
open Rust hiding le
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Moulin hiding Parts Gives
open Moulin.Engine (nth)
abbrev Preparer' := coordinator.Preparing prepare.Either
variable {G : MoulinMajority.Setup} (X : Tables) {l : MoulinMajority.Link G} {f : MoulinMajority.Field G} {F : MoulinMajority.Form} {S : List (MoulinMajority.Party G)} {w : Words G} {ms : Messages}
  {s : Preparer'} {c : MoulinMajority.Outgoing G MoulinMajority.OutputShares} {due : Option MoulinMajority.Vals}

/-- What the tests of a turn need of the state s, which waits on the link l for the one field f. -/
structure BFront (s : Preparer') (S : List (MoulinMajority.Party G)) (l : MoulinMajority.Link G) (f : MoulinMajority.Field G) (F : MoulinMajority.Form) (c : MoulinMajority.Outgoing G MoulinMajority.OutputShares) (due : Option MoulinMajority.Vals)
    (y : Bytes) : Prop where
  (ok : RoundOk l) (single : Single l f F c) (group : GroupIs s.follower.early.ch.group l.task)
  (fields : FieldsAre { l with picks := y } s.follower.early.ch.fields.val)
  (set : SetIs (alloc.vec.Vec.deref s.task.group.old) l.task S) (due : DueIs l.task F (bytes s.due.val) due)
  (late : ¬ (s.follower.stage matches .Early _))
/-- The steps of a turn past the commit point after its tests, on the fields, the cuts and the bytes to keep. -/
def restB (s : Preparer') (fields : alloc.vec.Vec wire.Field) (group1 : group.Group) (cuts : alloc.vec.Vec wire.Cut)
    (v : alloc.vec.Vec U8) : Result (Turned Preparer' sign.Batch) := letI := X.ext; do
  let s6 ← Std.lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec U8)))
  let s7 ← Std.lift (Array.to_slice (Std.Array.empty (alloc.vec.Vec U8)))
  let out ← wire.reply (alloc.vec.Vec.deref fields) group1 (alloc.vec.Vec.deref cuts) s6 s7
  let v1 ← wire.Reply.shared out
  let (r2, p) ← prepare.Prepare.round (either X) s.follower (alloc.vec.Vec.deref v1)
  match r2 with
  | core.result.Result.Ok s9 =>
    match s9 with
    | Step.Send _ =>
      let b ← prepare.Prepare.is_early (either X) p
      if b then
        let r3 ← wire.Reply.Insts.CoreCloneClone.clone out
        let v2 ← alloc.vec.Vec.push s.replies r3
        ok (core.result.Result.Ok (coordinator.Turn.Reply out), { s with follower := p, replies := v2, due := v })
      else ok (core.result.Result.Ok (coordinator.Turn.Reply out), { s with follower := p, replies := (alloc.vec.Vec.new wire.Reply), due := v })
    | Step.Done o _ =>
      match o with
      | none =>
        let b ← prepare.Prepare.is_early (either X) p
        if b then
          let r3 ← wire.Reply.Insts.CoreCloneClone.clone out
          let v2 ← alloc.vec.Vec.push s.replies r3
          ok (core.result.Result.Ok (coordinator.Turn.Reply out), { s with follower := p, replies := v2, due := v })
        else ok (core.result.Result.Ok (coordinator.Turn.Reply out), { s with follower := p, replies := (alloc.vec.Vec.new wire.Reply), due := v })
      | some batch =>
        let i := alloc.vec.Vec.len batch.attempts
        let v2 ← coordinator.Preparing.turn_loop1 (either X) { start := 0#usize, «end» := i } s.task.group.kind
          s.task.group.old s.task.group.new s.task.group.f s.task.group.new_f s.task.group.k s.task.group.holders s.task.group.joining
          s.task.attempts s.task.extra s.task.audits s.task.params s.task.sealed s.task.parts s.on p s.strings
          s.nonces s.seeds s.commitments s.digests s.replies s.rounded s.desk v s.ended batch.attempts
        ok (core.result.Result.Ok (coordinator.Turn.Done { batch with attempts := v2 } out), { s with follower := p, due := v })
  | core.result.Result.Err abort => ok (core.result.Result.Err (coordinator.Failure.Abort abort), { s with follower := p, due := v })
theorem BFront.turn {y₀} (h : BFront s S l f F c due y₀) (hw : Hears l.task ms w) {Q : Turned Preparer' sign.Batch → Prop}
    (found : ∀ y Y (kept : Option (alloc.vec.Vec U8)), Tells l.task y Y →
      (if (formal l w S).Nonempty then Y = formal l w S else lateRound X l c due (cutAll l w) = .found Y) →
      Q (.Err (.Found y), kept.elim s fun v => { s with due := v }))
    (passed : ¬ (formal l w S).Nonempty → ∀ c₀ (fields : alloc.vec.Vec wire.Field) (cuts : alloc.vec.Vec wire.Cut) (kept : alloc.vec.Vec U8) a,
      FieldIs { l with picks := y₀ } c₀ f → fields.val = s.follower.early.ch.fields.val →
      CutsAre l cuts.val (cutAll l w) → (¬ ∃ j ∈ l.task.partyList, ∃ e ∈ due, MoulinMajority.unpack F (entryOf (cutAll l w j) 0) ≠ MoulinMajority.codeword l.task.f e (G.point j)) →
      MoulinMajority.fit G.point l.task.parties l.task.f (fun j => MoulinMajority.unpack F (entryOf (cutAll l w j) 0)) = some a →
      MoulinMajority.cut (MoulinMajority.Form.span F) (a 0) = a 0 → bytes kept.val = keptOf l.task f (a 0) → restB X s fields s.follower.early.ch.group cuts kept ⦃ Q ⦄) :
    coordinator.Preparing.turn (X := X.ext) (either X) s ms ⦃ Q ⦄ := by
  have h0 : l.fields[0]? = some f := by rw [h.single.fields]; rfl
  have ok' : RoundOk { l with picks := y₀ } := Near.ok (l' := l) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ h.ok
  unfold coordinator.Preparing.turn coordinator.Preparing.group prepare.Prepare.impl.early channel.Channel.impl.fields
  simp only [bind_tc_ok]
  refine spec_bind (to_vec_any _ field_clone _) fun fields ef => ?_
  rw [deref_val] at ef
  rw [group_clone, bind_tc_ok]
  have ne : prepare.Prepare.is_early (either X) s.follower = Result.ok false := by
    have := h.late; unfold prepare.Prepare.is_early; split <;> simp_all
  rw [ne, bind_tc_ok]
  refine spec_bind (take_spec ok' h.single.caps (by rw [deref_val, ef]; exact h.fields) h.group h.set hw) fun r hr => ?_
  change if (formal l w S).Nonempty then ∃ f, r = .Err (.Found f) ∧ Tells l.task f (formal l w S)
    else ∃ cuts : alloc.vec.Vec wire.Cut, r = .Ok cuts ∧ CutsAre l cuts.val (cutAll l w) at hr
  split_ifs at hr with e
  · obtain ⟨y, rfl, hy⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual, core.convert.FromSame.from]
    exact (spec_ok _).2 (found y _ none hy (if_pos e ▸ rfl))
  obtain ⟨cuts, rfl, hc⟩ := hr
  obtain ⟨n0, hf⟩ := forall₂_at (ef ▸ h.fields) h0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (alloc.vec.Vec.index_usize_spec fields 0#usize (by simpa using n0)) fun c₀ e₀ => ?_
  rw [show fields.val[0] = c₀ by rw [e₀]; rfl] at hf
  refine spec_bind (consistent_spec ok' h.set.plain h0 hf h.group h.single.valued h.single.senders h.single.form h.single.one
    h.single.small (m := cutAll l w) (by rwa [deref_val]) h.due) ?_
  rintro ⟨r, kept⟩ hr
  have lr := h.single.round X due w
  dsimp only at hr lr
  have bad {y Y} (a : r = .Err (.Found y)) (u : Tells l.task y Y) (v : lateRound X l c due (cutAll l w) = .found Y) :
      Q (.Err (.Found y), { s with due := kept }) := found y Y (some kept) u (if_neg e ▸ v)
  by_cases names : (l.task.partyList.filter fun j => ∃ e ∈ due, MoulinMajority.unpack F (entryOf (cutAll l w j) 0) ≠ MoulinMajority.codeword l.task.f e (G.point j)) ≠ []
  · rw [if_pos names] at hr lr
    obtain ⟨y, rfl, hy⟩ := hr
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact (spec_ok _).2 (bad rfl hy lr)
  rw [if_neg names] at hr lr
  revert hr lr
  cases ea : MoulinMajority.fit G.point l.task.parties l.task.f fun j => MoulinMajority.unpack F (entryOf (cutAll l w j) 0) with
  | none =>
    rintro ⟨y, rfl, hy⟩ lr
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact (spec_ok _).2 (bad rfl hy lr)
  | some a =>
    rintro ⟨values, rfl, h1, h2, h3⟩ -
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    exact passed e c₀ fields cuts kept a hf ef hc (fun ⟨j, hj, u⟩ => names (List.ne_nil_of_mem (List.mem_filter.2 ⟨hj, decide_eq_true u⟩)))
      ea h2 h3
end Refine.Moulin.Coordinator
