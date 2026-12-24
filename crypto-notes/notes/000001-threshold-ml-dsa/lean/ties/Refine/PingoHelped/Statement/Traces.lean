import Refine.PingoHelped.Statement.Calls
/-! # Sequences of calls on one pool of the code -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Glaze (Runs)

section
variable {C ρ α : Type}
/-- The calls of l return in turn from the state p, each with a mark that says if it replied. -/
inductive Plays (run : C → ρ → Bool → ρ → Prop) : ρ → List (C × Bool) → Prop
  | nil (p) : Plays run p []
  | cons {c p r p' l} : run c p r p' → Plays run p' l → Plays run p ((c, r) :: l)
/-- The call x returns with the mark r and leaves the state p. -/
def marked (x : Result (core.result.Result α Abort × ρ)) (r : Bool) (p : ρ) : Prop := ∃ y, x = .ok (y, p) ∧ r = (y matches .Ok _)
/-- No two replies have one tag. -/
def Single (tag : C → Option (ℕ × ℕ)) (l : List (C × Bool)) : Prop := ((l.filter (·.2)).filterMap (tag ·.1)).Nodup
/-- Each reply of a step from number 2 on follows a reply that binds its block. -/
def After (tag : C → Option (ℕ × ℕ)) (Binds : C → ℕ → Prop) (l : List (C × Bool)) : Prop :=
  ∀ l₁ c l₂ i b, l = l₁ ++ (c, true) :: l₂ → tag c = some (i, b) → 2 ≤ i → ∃ d, (d, true) ∈ l₁ ∧ Binds d b
end
/-- The block that a request names, and the set V of a request of Reveal. -/
def blockOf (x : Slice U8) : ℕ := number ((bytes x.val).take 2)
def approversOf (x : Slice U8) : ℕ := number (((bytes x.val).drop 2).take 8)

/-- The public calls on a pool but stored and roots_due, which change nothing, with what the caller gives them. -/
inductive Move
  | start (x : Slice U8) | coins (x : Slice U8) | roots (x : Slice U8) (u : Std.Array U8 32#usize) | toss (x : Slice U8) | ready (x : Slice U8)
  | commit (x : Slice U8) (u : Std.Array U8 32#usize) | approve (x : Slice U8) (a : session.Approval) | help (x : Slice U8)
  | score (x : Slice U8) (u : Std.Array U8 32#usize) | prove (x : Slice U8) | answer (x : Slice U8) | ahead (b : Usize) | close (b : Usize)
namespace Move
def run [Ext] : Move → session.Pool → Bool → session.Pool → Prop
  | start x, p => marked (session.Pool.start p x) | coins x, p => marked (session.Pool.coins p x) | roots x u, p => marked (session.Pool.roots p x u)
  | toss x, p => marked (session.Pool.toss p x) | ready x, p => marked (session.Pool.ready p x) | commit x u, p => marked (session.Pool.commit p x u)
  | approve x a, p => marked (session.Pool.approve p x a) | help x, p => marked (session.Pool.help p x)
  | score x u, p => marked (session.Pool.score p x u) | prove x, p => marked (session.Pool.prove p x) | answer x, p => marked (session.Pool.answer p x)
  | ahead b, p => marked (session.Pool.ahead p b) | close b, p => fun r p' => session.Pool.close p b = .ok p' ∧ r = false
/-- The number of a step of a block, from Commit to Answer, and the block. -/
def tag : Move → Option (ℕ × ℕ)
  | commit x _ => some (0, blockOf x) | approve x _ | help x => some (1, blockOf x) | score x _ => some (2, blockOf x)
  | prove x => some (3, blockOf x) | answer x => some (4, blockOf x) | _ => none
/-- Reveal on block b, on a set V that passes (A2). V holds the party and the approval names did, kid, set and party, or V lacks the party
and the call is that of a helper. -/
def Binds {Γ : Family} (did : Bytes) (K : Signer Γ) : Move → ℕ → Prop
  | approve x a, b => blockOf x = b ∧ K.Admits (approversOf x) ∧ (approversOf x).testBit (K.party K.j) = true ∧ bytes a.did.val = did ∧
      K.For (bytes a.kid.val) (nats a.set.val) a.party.val
  | help x, b => blockOf x = b ∧ K.Admits (approversOf x) ∧ (approversOf x).testBit (K.party K.j) = false
  | _, _ => False
end Move

/-- On a pool that name gives, over each sequence of calls of the code, each of the five steps replies at most once on a block, and Score,
Prove and Answer reply only on a block that Reveal bound before. The claim limits replies and asks for none. -/
def Traces : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) O live, IsKey key.val K → Meets key.val O live →
  ∀ request most fresh p out l, session.Pool.name key request most fresh = .ok (.Ok (p, out)) → Plays Move.run p l →
    Single Move.tag l ∧ After Move.tag (Move.Binds (bytes key.val.group.val.did.val) K) l

end Refine.PingoHelped
