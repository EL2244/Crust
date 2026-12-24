import Refine.Stateless.Proof.RoundsCache
import Refine.Stateless.Proof.RoundsSeal
import Refine.Stateless.Proof.LinkDecode
import Refine.Stateless.Proof.LinkReply
/-! # A party's answer -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions Classical nunatak_stateless

theorem same_bytes (v : Buf) (s : Slice U8) : alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global core.cmp.PartialEqU8 v s =
    ok (decide (bytes v.val = bytes s.val)) := by
  unfold alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq
  split
  · rw [core.cmp.listEq_lawful _ fun x y => by simp]; simp [bytes_inj]
  · rename_i c
    rw [decide_eq_false fun e => c (by rw [bytes_inj.1 e])]
theorem flat_le {α : Type} (l : List (List α)) (c : ℕ) (h : ∀ x ∈ l, x.length ≤ c) : l.flatten.length ≤ l.length * c := by
  rw [List.length_flatten]
  simpa using List.sum_le_card_nsmul (l.map List.length) c (by simpa using h)
theorem flagged_le (o : Option Buf) (h : ∀ m ∈ o, m.val.length < 2 ^ 31) : (flagged (o.map (bytes ·.val))).length ≤ 2 ^ 31 + 5 := by
  cases o with
  | none => simp [flagged]
  | some m => have := h m rfl; simp [flagged]; omega
variable [nunatak_stateless.Ext] {T : Streams}
theorem replay_eq (k : keys.Keys) (ds : Slice link.Delivery) (r : party.Run) (first : link.Reply) {y}
    (h : through k ds.val (r, first) = ok y) : party.replay r k ds first = ok y := by
  refine eq_of_spec ?_
  unfold party.replay party.replay_loop
  let I (i : ℕ) (z : party.Run × link.Reply × Bool × Abort) : Prop :=
    if z.2.2.1 then through k (ds.val.drop i) (z.1, z.2.1) = ok y else y = .Err z.2.2.2
  refine spec_bind (index_loop _ I (I ds.val.length) _ _ _ (by simp) (by simpa [I] using h) ?_ ?_) ?_
  · rintro i it it' ⟨r, p, b, w⟩ hi en h
    have hi : i.val < ds.val.length := by simpa using hi
    simp only [party.replay_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    cases b
    · exact (spec_ok _).2 ⟨_, rfl, h⟩
    simp only [I, if_true, List.drop_eq_getElem_cons hi, through] at h
    obtain ⟨⟨z, r'⟩, e, h⟩ := of_bind h
    simp only [if_true]
    step as ⟨d, ed⟩
    simp only [party.Run.step_into, ed, e, bind_tc_ok, Std.uncurry_apply_pair]
    cases z <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok, Std.uncurry_apply_pair] at h ⊢
    · exact (spec_ok _).2 ⟨_, rfl, h⟩
    · exact (spec_ok _).2 ⟨_, rfl, (Result.ok_injective h).symm⟩
  · rintro it it' ⟨r, p, b, w⟩ en h
    simp only [party.replay_loop.body, en, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  rintro ⟨r, p, b, w⟩ h
  cases b <;> simp only [I, List.drop_length, through, if_true, Bool.false_eq_true, if_false] at h
  · exact (spec_ok _).2 h.symm
  · exact (spec_ok _).2 (Result.ok_injective h)
/-- The state that handle leaves. -/
def After (drop : Bool) (x : party.Party) (req : link.Request) (y : Res (party.Run × link.Reply)) (z : Res link.Reply)
    (x' : party.Party) : Prop :=
  match y with
  | .Ok (r, reply) => z = .Ok reply ∧ x' = ⟨x.keys, if drop && r.done then none else some r⟩
  | .Err a => z = .Err a ∧ x'.keys = x.keys ∧ (a = .Cache → req matches .Next .. ∧ x' = x)
theorem handle_eq (D : Draws T) (x : party.Party) (req : link.Request) {y} (h : asked T x req = ok y) :
    ∃ z x', party.Party.handle x req = ok (z, x') ∧ After true x req y z x' := by
  suffices ∃ z x', party.Party.handle_true x req = ok (z, x') ∧ After false x req y z x' by
    obtain ⟨z, x', e, a⟩ := this
    unfold party.Party.handle
    rcases y with ⟨r, p⟩ | b
    · obtain ⟨rfl, rfl⟩ := a
      refine ⟨_, _, ?_, rfl, rfl⟩
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, party.Party.drop_finished]
      cases c : r.done <;> simp [c]
    · obtain ⟨rfl, a⟩ := a
      exact ⟨_, x', by simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_err, try_err], rfl, a⟩
  unfold party.Party.handle_true
  cases req with
  | Start s l =>
    have e : party.Run.start x.keys s l.deref = ok y := h
    have n := start_free _ e
    rcases y with ⟨r, p⟩ | a <;> simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, try_err]
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl, rfl, fun c => (n a rfl c).elim⟩
  | Replay s l ds =>
    obtain ⟨w, e, h⟩ := of_bind (show (party.Run.start x.keys s l.deref >>= _) = ok y from h)
    have n := start_free _ e
    rcases w with ⟨r, p⟩ | a <;> simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, try_err] at h ⊢
    · have n := through_free _ _ _ _ h
      rw [replay_eq x.keys ds.deref r p (by rwa [deref_val])]
      rcases y with ⟨r, p⟩ | a <;> simp only [bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, try_err]
      · exact ⟨_, _, rfl, rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl, rfl, fun c => (n a rfl c).elim⟩
    · cases Result.ok_injective h
      exact ⟨_, _, rfl, rfl, rfl, fun c => (n a rfl c).elim⟩
  | Next v d =>
    obtain ⟨k, c⟩ := x
    rcases c with _ | r
    · cases Result.ok_injective (show ok (.Err .Cache) = ok y from h)
      exact ⟨_, _, by simp [party.Party.follows], rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (next_view_spec D r.view d.slots)
    simp only [asked, ← ha, ne_eq, bytes_inj] at h
    simp only [party.Party.follows, ea, bind_tc_ok, array_eq]
    split at h
    · rename_i c
      cases Result.ok_injective h
      refine ⟨_, _, ?_, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      by_cases b : a = v
      · simp [b, c.resolve_left (by simp [b])]
      · simp [b]
    · rename_i c
      have b : a = v := by ext1; exact (not_not.1 fun e => c (.inl e)).symm
      have f : r.done = false := by simpa using fun e => c (.inr e)
      simp only [through] at h
      obtain ⟨⟨z, r'⟩, e, h⟩ := of_bind h
      have n := step_free _ e
      simp only [b, f, decide_true, if_true, bind_tc_ok, Bool.false_eq_true, not_false_eq_true, core.option.Option.take,
        Std.uncurry_apply_pair, core.option.Option.ok_or, branch_ok, e]
      cases z <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok, Std.uncurry_apply_pair] at h ⊢ <;>
        cases Result.ok_injective h
      · exact ⟨_, _, rfl, rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl, rfl, fun c => (n _ rfl c).elim⟩
/-- The end of an answer, after handle. -/
def ends (rq : Slice U8) (z : Res link.Reply) (x : party.Party) : Result (Res Buf × party.Party) :=
  match z with
  | .Ok reply => do
    let a ← link.answers x.keys.kd rq
    let v ← link.Reply.encode { reply with answers := a }
    ok (.Ok v, x)
  | .Err a => ok (.Err a, if a = .Cache then x else { x with cache := none })
theorem answer_eq (x : party.Party) (rq ctx msg : Slice U8) (req) (e : link.Request.decode rq = ok (.Ok req)) (ap : Buf)
    (ef : link.formatted ctx msg = ok (some ap)) :
    party.Party.answer x rq ctx msg = if ∃ m ∈ names x req, m ≠ bytes ap.val then
      ok (.Err (match req with | .Next .. => .Cache | _ => .Unapproved), x) else
      party.Party.handle x req >>= fun y => ends rq y.1 y.2 := by
  obtain ⟨k, c⟩ := x
  unfold party.Party.answer
  cases req <;> rcases c with _ | r <;> simp only [e, ef, core.option.Option.ok_or, deref_val, bind_tc_ok, branch_ok,
    clone_vec core.clone.CloneU8 (fun _ => rfl),
    Std.uncurry_apply_pair, same_bytes, names, Option.mem_def, Option.some.injEq, exists_eq_left', Option.map_some,
    Option.map_none, reduceCtorEq, false_and, exists_false, decide_eq_true_eq, if_true, if_false, ne_eq, ite_not]
  all_goals
    try split
  all_goals first
    | rfl
    | refine bind_congr fun ⟨z, x⟩ => ?_
      rcases z with p | a
      · rfl
      · cases a <;> simp [ends]
theorem _root_.Refine.Stateless.named (hw : Words64) (D : Draws T) : NamedAnswers T := fun x rq ctx msg y x' hl e => by
  have big := big hw
  obtain ⟨d, ed, hd⟩ := spec_imp_exists (answers_spec D x'.keys.kd rq (by omega) (by omega))
  refine ⟨d, hd, ?_⟩
  unfold party.Party.answer_named
  rw [e, bind_tc_ok, Std.uncurry_apply_pair]
  cases y <;> simp [ed]
theorem _root_.Refine.Stateless.answers (hw : Words64) (D : Draws T) : Answers T := by
  intro x rq ctx msg hl
  have big := big hw
  obtain ⟨o, ef, hf⟩ := spec_imp_exists (formatted_spec ctx msg)
  refine ⟨fun h => ?_, fun req e => ⟨fun h => ?_, fun ap hap => ?_⟩⟩
  · obtain ⟨r, e, hr⟩ := spec_imp_exists (request_decode_spec rq)
    rw [h] at hr
    cases r <;> simp only [Gives, Option.elim] at hr
    unfold party.Party.answer
    simp only [e, hr, bind_tc_ok, branch_err, try_err]
  · obtain rfl : o = none := by simpa [h] using hf
    unfold party.Party.answer
    simp only [e, ef, core.option.Option.ok_or, bind_tc_ok, branch_ok, branch_err, try_err]
  obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 (hf.trans hap)
  refine ⟨fun h => by rw [answer_eq x rq ctx msg req e v ef, if_pos h]; cases req <;> rfl, fun y h ey => ?_⟩
  obtain ⟨z, x', ez, hz⟩ := handle_eq D x req ey
  rw [answer_eq x rq ctx msg req e v ef, if_neg (by simpa using h), ez, bind_tc_ok]
  rcases y with ⟨r, reply⟩ | a
  · obtain ⟨rfl, rfl⟩ := hz
    intro told ht hn hs
    simp only [ends]
    refine spec_bind (answers_spec D x.keys.kd rq (by omega) (by omega)) fun a ea => ?_
    refine spec_bind (reply_encode_spec { reply with answers := a } told ht ?_) fun v ev => (spec_ok _).2 ⟨rfl, v, rfl, ?_⟩
    · have l₁ := flat_le ((reply.out.val.map (·.map (bytes ·.val))).map flagged) (2 ^ 31 + 5) (by
        simp only [List.mem_map, exists_exists_and_eq_and]
        rintro _ ⟨o, ho, rfl⟩
        exact flagged_le o (hs o (List.mem_cons_of_mem _ ho)))
      have l₂ := flat_le (List.zipWith (fun z f => reportBytes z f.bytes) reply.report.val told) 645 (by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨h₁, h₂⟩ : i < reply.report.val.length ∧ i < told.length := by simpa using hi
        have := told_length told[i]
        have d := flat_le (reply.report.val[i].directed.val.map (bytes ·.val)) 32 (by simp)
        simp only [List.getElem_zipWith, reportBytes, List.length_append, bytes_length, List.flatMap_def, List.length_map] at d ⊢
        simp only [Std.Array.property] at d ⊢
        scalar_tac)
      have l₃ := flagged_le reply.signature (hs _ List.mem_cons_self)
      dsimp only
      have l₄ : reply.out.val.length = 3 := reply.out.property
      simp only [List.length_append, bytes_length, le_length, List.length_singleton, List.flatMap_def, List.length_map, l₄,
        List.length_zipWith, ht.length_eq, min_self, show a.val.length = 64 from a.property] at l₁ l₂ ⊢
      generalize (flagged _).length = j at l₃ ⊢
      omega
    · rw [ev, ea, ht.length_eq, replyBytes, List.length_zipWith, ht.length_eq, min_self]; rfl
  · obtain ⟨rfl, hk, hc⟩ := hz
    simp only [ends]
    by_cases c : a = .Cache
    · rw [if_pos c, if_pos ⟨c, (hc c).1⟩, (hc c).2]
    · rw [if_neg c, if_neg fun h => c h.1, hk]

end Refine.Stateless.Round
