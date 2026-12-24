import Refine.PingoHelped.Statement.Traces
import Refine.PingoHelped.Statement.DealtCalls
/-! # Sequences of calls on one pool of the code, on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Glaze (Runs)
open dealt.session (Pool.name Pool.start Pool.coins Pool.roots Pool.toss Pool.link Pool.ready Pool.close)
open dealt.session.block (Pool.commit Pool.approve Pool.help Pool.score Pool.prove Pool.answer)

/-- The public calls on a pool but stored and roots_due, which change nothing, with what the caller gives them. -/
inductive Move
  | start (x : Slice U8) | coins (x : Slice U8) (u : Std.Array U8 32#usize) | roots (x : Slice U8) (u v : Std.Array U8 32#usize) | toss (x : Slice U8)
  | link (x : Slice U8) (u : Std.Array U8 32#usize) | ready (x : Slice U8) | commit (x : Slice U8) (u : Std.Array U8 32#usize)
  | approve (x : Slice U8) (a : glaze_helped.session.Approval) | help (x : Slice U8) | score (x : Slice U8) (u : Std.Array U8 32#usize)
  | prove (x : Slice U8) (u : Std.Array U8 32#usize) | answer (x : Slice U8) | ahead (b : Usize) | close (b : Usize)
namespace Move
def run [Dealing] : Move → dealt.session.Pool → Bool → dealt.session.Pool → Prop
  | start x, p => marked (Pool.start p x) | coins x u, p => marked (Pool.coins p x u) | roots x u v, p => marked (Pool.roots p x u v)
  | toss x, p => marked (Pool.toss p x) | link x u, p => marked (Pool.link p x u) | ready x, p => marked (Pool.ready p x)
  | commit x u, p => marked (Pool.commit p x u) | approve x a, p => marked (Pool.approve p x a) | help x, p => marked (Pool.help p x)
  | score x u, p => marked (Pool.score p x u) | prove x u, p => marked (Pool.prove p x u) | answer x, p => marked (Pool.answer p x)
  | ahead b, p => marked (dealt.session.Pool.ahead p b) | close b, p => fun r p' => Pool.close p b = .ok p' ∧ r = false
/-- The number of a step of a block, from Commit to Answer, and the block. -/
def tag : Move → Option (ℕ × ℕ)
  | commit x _ => some (0, blockOf x) | approve x _ | help x => some (1, blockOf x) | score x _ => some (2, blockOf x)
  | prove x _ => some (3, blockOf x) | answer x => some (4, blockOf x) | _ => none
/-- Reveal on block b, on a set V that passes (A2). V holds the party and the approval names did, kid, all holders and the party, or V lacks
the party and the call is that of a helper. -/
def Binds (did : Bytes) (S : Signer) : Move → ℕ → Prop
  | approve x a, b => blockOf x = b ∧ S.Admits (approversOf x) ∧ (approversOf x).testBit S.j = true ∧ bytes a.did.val = did ∧
      bytes a.kid.val = S.kid ∧ nats a.set.val = List.range 25 ∧ a.party.val = S.j
  | help x, b => blockOf x = b ∧ S.Admits (approversOf x) ∧ (approversOf x).testBit S.j = false
  | _, _ => False
end Move

/-- On a pool that name gives, over each sequence of calls of the code, each of the five steps replies at most once on a block, and Score,
Prove and Answer reply only on a block that Reveal bound before. The claim limits replies and asks for none. -/
def Traces : Prop := ∀ [Dealing], Words64 → ∀ (key : alloc.sync.Arc key.dealt.Key) S O live, IsKey key.val S → Meets key.val O live →
  ∀ request most fresh p out l, Pool.name key request most fresh = .ok (.Ok (p, out)) → Plays Move.run p l →
    Single Move.tag l ∧ After Move.tag (Move.Binds (bytes key.val.group.val.did.val) S) l

end Refine.PingoHelped.Dealt
