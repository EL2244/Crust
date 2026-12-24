import MoulinCores.Witness.Steps

/-! # Controls: signers that forget a mark

Each adversary is a fixed list of calls under a profile in bounds. The honest code then comes to a call that breaks one named rule, after calls
that are all allowed. So the conclusion of `OneReader` fails. The replies are written ones (`plainReply`), as that claim allows, and no run of the true vault. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Finset Function Classical
variable {last : ℕ}
attribute [local irreducible] rest
attribute [local simp] At Book.Free Book.mark Book.setStatus Book.setPhase Book.close unspend passed Whole forall_party Item.batch forall_slot
  exists_slot univ_slot Request.blockAt tiny_grid Profile.sure points Seen.Allows Seen.note Seen.plan Seen.Ready Seen.ReadAll
  fit_zero plainReply Ask.refuse middle_inside

@[simp] theorem size_attempt (ν : Name) (c : Option Name) : (oneAttempt ν c : Request (tiny last)).size = 1 := rfl
@[simp] theorem size_nonce : (oneNonce : Request (tiny last)).size = 1 := rfl
@[simp] theorem size_kit : (oneKit : Request (tiny last)).size = 1 := rfl
@[simp] theorem program_attempt (ν : Name) (c : Option Name) : (oneAttempt ν c : Request (tiny last)).program = .attempts := rfl
@[simp] theorem program_nonce : (oneNonce : Request (tiny last)).program = .nonces := rfl
@[simp] theorem program_kit : (oneKit : Request (tiny last)).program = .kits := rfl

/-- Batch `n` makes one nonce. -/
def makeNonce (n : ℕ) : List (Call (tiny last)) := [.propose oneNonce, .act n (.join 0), .act n (.nonce 0 0), .act n (.pass 0 points)]
/-- Batch `n` makes one kit. -/
def makeKit (n : ℕ) : List (Call (tiny last)) := [.propose oneKit, .act n (.join 0), .act n (.kit 0 0), .act n (.pass 0 points)]
/-- Batch `n` prepares one attempt on the nonce `ν`, with a new block or the carried block `c`, and the signer takes a message and hears `w₁`. -/
def makeAttempt (n : ℕ) (ν : Name) (c : Option Name) : List (Call (tiny last)) :=
  [.propose (oneAttempt ν c), .act n (.join 0)] ++ (if c = none then [.act n (.block 0 0 ())] else []) ++
  [.act n (.start 0), .act n (.enter 0 0 0 0), .act n (.round 0 0 0 ()), .act n (.pass 0 points), .act n (.top 0 0 []), .act n (.hear 0 0 0)]

/-! ## Blocks -/
def IsBlock : Item (tiny last) → Prop | .block _ => True | _ => False
/-- An opening of a block that was read before. -/
def ReadsAgain (s : Seen (tiny last)) (x : Ask (tiny last)) : Prop :=
  ∃ a slots c, x = .low a slots c ∧ ∃ b ∈ slots, s.reader ((s.plan a).born b, b) ≠ none
/-- One attempt opens its block and is closed, and a second attempt carries this block and opens it. -/
def blockScript : List (Call (tiny 1)) := [.key] ++ makeNonce 0 ++ makeAttempt 1 (0, 0) none ++
  [.act 1 (.open 0 0 0), .act 1 (.close 0 0)] ++ makeAttempt 2 (0, 0) (some (1, 0)) ++ [.act 2 (.open 0 0 0)]

theorem block_hits : Hits ⟨2, 0⟩ ReadsAgain (aroundForgetful IsBlock ∅ ⟨2, 0⟩ (script blockScript)) {} := by
  rw [around_script]
  simp only [blockScript, makeNonce, makeAttempt, List.cons_append, List.nil_append, if_true, reduceCtorEq, if_false]
  refine at_key id (at_propose (at_join oneNonce (by simp) (at_nonce (by simp) (.inr ⟨by simp, ?_⟩))))
  refine at_pass oneNonce (by simp) (at_propose ?_)
  refine at_join (oneAttempt (0, 0) none) (by simp) ?_
  refine at_block (0, 0) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_start (0, 0) none (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_enter (oneAttempt (0, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_round (oneAttempt (0, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass (oneAttempt (0, 0) none) (by simp) ?_
  refine at_top (oneAttempt (0, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_hear (oneAttempt (0, 0) none) (by simp) ?_
  refine at_open_first (0, 0) none (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_close (oneAttempt (0, 0) none) (by simp) (at_propose ?_)
  refine at_join (oneAttempt (0, 0) (some (1, 0))) (by simp [IsBlock]) ?_
  refine at_start (0, 0) (some (1, 0)) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_enter (oneAttempt (0, 0) (some (1, 0))) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_round (oneAttempt (0, 0) (some (1, 0))) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass (oneAttempt (0, 0) (some (1, 0))) (by simp) ?_
  refine at_top (oneAttempt (0, 0) (some (1, 0))) (by simp [IsBlock]) (.inr ⟨by simp, ?_⟩)
  refine at_hear (oneAttempt (0, 0) (some (1, 0))) (by simp) ?_
  refine at_open_first (0, 0) (some (1, 0)) (by simp [IsBlock]) (.inl ⟨_, _, _, rfl, 0, mem_univ _, by simp⟩)

/-- Control: signers that do not keep the mark *spent* on a block open it in a second attempt, so they break the rules. -/
theorem blocks_must_stay_spent : (tiny 1).Ok ∧ Hits ⟨2, 0⟩ ReadsAgain (aroundForgetful IsBlock ∅ ⟨2, 0⟩ (script blockScript)) {} ∧
    ¬ Obeys ⟨2, 0⟩ (aroundForgetful IsBlock ∅ ⟨2, 0⟩ (script blockScript)) {} :=
  ⟨tiny_ok 1, block_hits, block_hits.not_obeys fun _ _ ⟨_, _, _, e, b, hb, h⟩ a => by subst e; exact h (a.2.2 b hb)⟩

/-! ## Kits -/
def IsKit : Item (tiny last) → Prop | .kit _ => True | _ => False
/-- A Mask with a kit that has masked a number before. -/
def MasksAgain (s : Seen (tiny last)) (x : Ask (tiny last)) : Prop := ∃ a v, x = .mask a v ∧ v.kit ∈ s.spentKits
/-- One attempt takes the kit and is closed, and a second attempt on the same nonce takes the same kit. -/
def kitScript : List (Call (tiny 0)) := [.key] ++ makeKit 0 ++ makeNonce 1 ++ makeAttempt 2 (1, 0) none ++
  [.act 2 (.open 0 0 (0, 0)), .act 2 (.close 0 0)] ++ makeAttempt 3 (1, 0) none ++ [.act 3 (.open 0 0 (0, 0))]

theorem kit_hits : Hits ⟨2, 0⟩ MasksAgain (aroundForgetful IsKit ∅ ⟨2, 0⟩ (script kitScript)) {} := by
  rw [around_script]
  simp only [kitScript, makeKit, makeNonce, makeAttempt, List.cons_append, List.nil_append, if_true]
  refine at_key id ?_
  refine at_propose (at_join oneKit (by simp) ?_)
  refine at_kit (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass oneKit (by simp) ?_
  refine at_propose (at_join oneNonce (by simp) ?_)
  refine at_nonce (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass oneNonce (by simp) ?_
  refine at_propose (at_join (oneAttempt (1, 0) none) (by simp) ?_)
  refine at_block (1, 0) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_start (1, 0) none (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_enter (oneAttempt (1, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_round (oneAttempt (1, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_pass (oneAttempt (1, 0) none) (by simp) ?_
  refine at_top (oneAttempt (1, 0) none) (by simp) (.inr ⟨by simp, ?_⟩)
  refine at_hear (oneAttempt (1, 0) none) (by simp) ?_
  refine at_open_only (1, 0) (0, 0) (by simp) (.inr ⟨by simp, ?_⟩)
  refine .inr ⟨by simp, ?_⟩
  refine .inr ⟨by simp, ?_⟩
  refine at_close (oneAttempt (1, 0) none) (by simp) ?_
  refine at_propose (at_join (oneAttempt (1, 0) none) (by simp [IsKit]) ?_)
  refine at_block (1, 0) (by simp [IsKit]) (.inr ⟨by simp [IsKit], ?_⟩)
  refine at_start (1, 0) none (by simp [IsKit]) (.inr ⟨by simp [IsKit], ?_⟩)
  refine at_enter (oneAttempt (1, 0) none) (by simp [IsKit]) (.inr ⟨by simp [IsKit], ?_⟩)
  refine at_round (oneAttempt (1, 0) none) (by simp [IsKit]) (.inr ⟨by simp [IsKit], ?_⟩)
  refine at_pass (oneAttempt (1, 0) none) (by simp [IsKit]) ?_
  refine at_top (oneAttempt (1, 0) none) (by simp [IsKit]) (.inr ⟨by simp [IsKit], ?_⟩)
  refine at_hear (oneAttempt (1, 0) none) (by simp [IsKit]) ?_
  refine at_open_only (1, 0) (0, 0) (by simp [IsKit]) (.inr ⟨by simp, ?_⟩)
  exact .inl ⟨_, _, rfl, by simp⟩

/-- Control: signers that do not keep the mark *spent* on a kit mask a second number with it, so they break the rules. -/
theorem kits_must_stay_spent : (tiny 0).Ok ∧ Hits ⟨2, 0⟩ MasksAgain (aroundForgetful IsKit ∅ ⟨2, 0⟩ (script kitScript)) {} ∧
    ¬ Obeys ⟨2, 0⟩ (aroundForgetful IsKit ∅ ⟨2, 0⟩ (script kitScript)) {} :=
  ⟨tiny_ok 0, kit_hits, kit_hits.not_obeys fun _ _ ⟨_, _, e, h⟩ a => by subst e; exact a.2.2.2.1 h⟩

end MoulinCores.Witness
