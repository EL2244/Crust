import MoulinCores.Witness.Forgetful

/-! # Control: a nonce that is tested again

The replies are written ones (`plainReply`), and no run of the true vault. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
variable {last : ℕ}
attribute [local irreducible] rest
attribute [local simp] At Book.Free Book.mark Book.setStatus Book.setPhase Book.close unspend passed Whole forall_party Item.batch forall_slot
  exists_slot univ_slot Request.blockAt tiny_grid Profile.sure points Seen.Allows Seen.note Seen.plan Seen.Ready Seen.ReadAll
  fit_zero plainReply Ask.refuse middle_inside

def IsNonce : Item (tiny last) → Prop | .nonce _ => True | _ => False
/-- A verdict on a nonce that was tested before. -/
def TestsAgain (s : Seen (tiny last)) (x : Ask (tiny last)) : Prop := ∃ a v, x = .verdict a v ∧ (s.plan a).nonce ∈ s.tested
/-- The steps after `w₁`, up to the verdict, with the kit `κ`. -/
def finish (n : ℕ) (κ : Name) : List (Call (tiny 0)) :=
  [.act n (.open 0 0 κ), .act n (.tell 0 0 middle 0), .act n (.release 0 0), .act n (.ask 0)]
/-- Two attempts on one nonce, each with a new block and a kit of its own, run to their verdicts. -/
def nonceScript : List (Call (tiny 0)) := [.key] ++ makeKit 0 ++ makeKit 1 ++ makeNonce 2 ++ makeAttempt 3 (2, 0) none ++ finish 3 (0, 0) ++
  makeAttempt 4 (2, 0) none ++ finish 4 (1, 0)

set_option maxHeartbeats 1000000 in
theorem nonce_hits : Hits ⟨2, 2⟩ TestsAgain (aroundForgetful IsNonce ∅ ⟨2, 2⟩ (script nonceScript)) {} := by
  rw [around_script]
  simp only [nonceScript, finish, makeKit, makeNonce, makeAttempt, List.cons_append, List.nil_append, if_true]
  refine at_key id ?_
  refine at_propose (at_join oneKit (by simp) ?_)
  refine at_kit (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass oneKit (by simp) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_propose (at_join oneKit (by simp) ?_)
  refine at_kit (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass oneKit (by simp) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_propose (at_join oneNonce (by simp) ?_)
  refine at_nonce (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass oneNonce (by simp) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_propose (at_join (oneAttempt (2, 0) none) (by simp) ?_)
  refine at_block (2, 0) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_start (2, 0) none (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_enter (oneAttempt (2, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_round (oneAttempt (2, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass (oneAttempt (2, 0) none) (by simp) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_top (oneAttempt (2, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_hear (oneAttempt (2, 0) none) (by simp) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_open_only (2, 0) (0, 0) (by simp) (.inr ⟨by simp, ?_⟩)
  refine .inr ⟨by simp, ?_⟩
  refine .inr ⟨by simp, ?_⟩
  refine at_tell (oneAttempt (2, 0) none) (0, 0) (by simp [IsNonce]) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_release (2, 0) { msg := [], low := middle, kit := (0, 0) } (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_ask (oneAttempt (2, 0) none) { msg := [], low := middle, kit := (0, 0) } (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_propose (at_join (oneAttempt (2, 0) none) (by simp [IsNonce]) ?_)
  refine at_block (2, 0) (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  refine at_start (2, 0) none (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  refine at_enter (oneAttempt (2, 0) none) (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  refine at_round (oneAttempt (2, 0) none) (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  refine at_pass (oneAttempt (2, 0) none) (by simp [IsNonce]) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_top (oneAttempt (2, 0) none) (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  refine at_hear (oneAttempt (2, 0) none) (by simp [IsNonce]) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_open_only (2, 0) (1, 0) (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  refine .inr ⟨by simp [IsNonce], ?_⟩
  refine .inr ⟨by simp [IsNonce], ?_⟩
  refine at_tell (oneAttempt (2, 0) none) (1, 0) (by simp [IsNonce]) ?_
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_release (2, 0) { msg := [], low := middle, kit := (1, 0) } (by simp [IsNonce]) (.inr ⟨by simp [IsNonce], ?_⟩)
  try simp only [Book.mark, Book.setStatus, Book.setPhase, Book.close, unspend, passed, Whole, Seen.note, Seen.plan, update_idem, update_self,
    names_attempt, names_nonce, names_kit, new_attempt, new_nonce, new_kit, carries_attempt, carries_nonce, carries_kit, program_attempt,
    program_nonce, program_kit, reduceCtorEq, false_and, if_false, List.nil_append, List.cons_append]
  refine at_ask (oneAttempt (2, 0) none) { msg := [], low := middle, kit := (1, 0) } (by simp) ?_
  exact .inl ⟨_, _, rfl, by simp⟩

/-- Control: signers that do not keep the mark *spent* on a nonce have it tested twice, so they break the rules. -/
theorem nonces_must_stay_spent : (tiny 0).Ok ∧ Hits ⟨2, 2⟩ TestsAgain (aroundForgetful IsNonce ∅ ⟨2, 2⟩ (script nonceScript)) {} ∧
    ¬ Obeys ⟨2, 2⟩ (aroundForgetful IsNonce ∅ ⟨2, 2⟩ (script nonceScript)) {} :=
  ⟨tiny_ok 0, nonce_hits, nonce_hits.not_obeys fun _ _ ⟨_, _, e, h⟩ a => by subst e; exact a.2.2.2.1 h⟩

end MoulinCores.Witness
