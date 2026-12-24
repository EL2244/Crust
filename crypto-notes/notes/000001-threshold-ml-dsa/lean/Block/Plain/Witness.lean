import Block.Plain.Main
import Block.Late.Witness.Lift
/-! # One ignored command voids the win of Block.secure, and not the win that reads no command

Two parties hold the key at `T = 2`, and party 1 is corrupt. After key generation the relay gives party 0 a command to move the key to a
committee that holds party 1 alone, which party 0 ignores, and then bets on a fixed signature. The positive chance is shown along one path,
on which the key and all masks are 0 and the hash is constant. -/
noncomputable section
namespace Block.Plain.Witness
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Block.Witness
open Block.Late.Witness (bet hand step_log grows lazy_never)
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit)
variable [kit : Kit]

/-- The command, with a value in place of a session that no party reads as a resharing. -/
def order (key : Key) : Command τ := .reshare ⟨key, com⟩ ⟨1, {1}, 1⟩ (.keygen 0)
/-- The relay hands in its bet if the game let the command run. -/
def mover (msg : Bytes) : Adversary (scheme caps) (Forgery τ) := fun _ => do
  let (key, _) ← keygen; let r ← call (Move.step (S := scheme caps) 0 1 (.inl (order key)))
  pure (hand msg key r.isSome (← bet msg key))
omit kit in
/-- **One relay wins the new game and never that of Block.secure.** -/
def Parts : Prop := ∀ [Kit] msg, 0 < (model caps).adv (.random Oracle.law) {1} (early _) (mover msg) ∧ forgery caps {1} (mover msg) = 0

omit kit in
theorem parts : Parts := fun msg => by
  constructor
  · let cmd : ℕ → Command τ | 0 => .keygen com (.keygen 0) | _ => order key0
    have one : One cmd := fun _ ⟨n, _, _, _, e⟩ => by cases n <;> cases e
    refine adv_pos (cmd := cmd) fun _ c A => .bind ((can_keygen one rfl A).mono ?_)
    rintro _ c ⟨rfl, B, -, A⟩
    refine .bind ((can_reply (n := 1) (o := none) (l := []) one A (.inr ⟨rfl, rfl, rfl⟩) (mem_pure _)).mono ?_)
    rintro _ c ⟨rfl, -, A⟩
    refine .bind (.bind ((can_oracle _).mono ?_)); rintro _ _ ⟨rfl, rfl⟩
    refine .bind ((can_plain (p := digest (fun y => call (Oracle.hash y)) _ _) (fun _ _ => trivial) _).mono ?_); rintro _ _ ⟨-, rfl⟩
    refine .bind ((can_oracle _).mono ?_); rintro _ c ⟨rfl, rfl⟩
    refine .pure (.pure ?_)
    simp only [hand, Option.isSome_some, if_true]
    refine mem_then True (mem_of_eq (fixed_verify 0)) (mem_true ⟨trivial, .inr ⟨0, mem_insert_self .., party.2 ⟨0, _,
      (A.told.started ..).2 ⟨rfl, two_pos, rfl⟩, (A.told.noted ..).2 ⟨rfl, by simp⟩⟩⟩, fun r _ ⟨_, _, p⟩ => ?_⟩)
    obtain ⟨n, -, p⟩ := party.1 p
    simpa using ((A.told.noted ..).1 p).2
  · rw [forgery, Model.adv, Env.Pr, Env.law_random, lazy_never, ENNReal.toReal_zero]
    intro s
    refine Leaves.bind (P := fun r => r.2.log.Corrupt 1 ∧ (r.1.origin.com.parties = ∅ ∨
      r.1.origin.com = com ∧ r.2.log.Started 0 1 (order r.1.origin.key))) ?_ fun ⟨f, g⟩ ⟨co, q⟩ => ?_
    · show Leaves _ (Prog.serve _ (mover msg ((), fun _ => none)) _)
      simp only [mover, serve_seq]
      refine Leaves.bind (grows caps _ _) fun ⟨⟨key, _⟩, c⟩ g₁ => ?_
      simp only [serve_seq, serve_call]
      refine Leaves.bind (step_log _ _ _ _ c) fun ⟨r, c'⟩ lg => Leaves.bind (grows caps _ _) fun ⟨sig, c₂⟩ g₂ => ?_
      cases r with
      | none => exact ⟨g₂ _ (lg ▸ g₁ _ (by simp)), .inl (by simp [hand])⟩
      | some o => exact ⟨g₂ _ (lg ▸ List.mem_cons_of_mem _ (g₁ _ (by simp))), .inr ⟨by simp [hand], o.1, o.2, g₂ _ (lg ▸ List.mem_cons_self)⟩⟩
    · simp only [Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc]
      refine Core.leaves_seq _ fun _ => Core.leaves_seq _ fun _ ⟨⟨_, born, fit⟩, _⟩ => ?_
      rcases q with q | ⟨e, st⟩
      · obtain ⟨_, h, _⟩ := born.resolve_left id; rw [q] at h; cases h
      obtain ⟨⟨key, _⟩, msg, sig⟩ := f
      obtain rfl := e
      have bad' (h) : ¬ (model caps).Honest g.log h 1 := fun q => q.2 ⟨1, rfl, co, fun z => z.1⟩
      have := (fit _ (.next (new := ⟨1, {1}, 1⟩) .first ⟨.keygen 0, le_trans (by decide : 2 ≤ #({0, 1} : Finset ℕ)) (card_le_card fun j hj =>
        mem_filter.2 ⟨hj, (mem_insert.1 hj).imp (by rintro rfl; exact ⟨0, rfl, 1, st⟩) fun e => by
          obtain rfl : j = 1 := mem_singleton.1 e
          exact bad' _⟩)⟩)).1
      exact not_le.2 this (card_pos.2 ⟨1, mem_filter.2 ⟨mem_singleton_self _, bad' _⟩⟩)
end Block.Plain.Witness
