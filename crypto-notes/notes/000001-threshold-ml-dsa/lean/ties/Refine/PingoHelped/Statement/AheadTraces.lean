import Refine.PingoHelped.Statement.Traces
import Refine.PingoHelped.Statement.AheadCalls
/-! # Helpers ahead: sequences of calls on one pool of the code -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Glaze (Runs)

/-- The public calls on a pool but stored, signs and roots_due, which change nothing, with what the caller gives them. -/
inductive Move
  | start (x : Slice U8) | engines (x : Slice U8) | roots (x : Slice U8) (u : Std.Array U8 32#usize) | toss (x : Slice U8) | echo (x : Slice U8)
  | ready (x : Slice U8) | commit (x : Slice U8) (u : Std.Array U8 32#usize) | approve (x : Slice U8) (a : ahead.blocks.Approval)
  | score (x : Slice U8) (u : Std.Array U8 32#usize) | prove (x : Slice U8) | coin (x : Slice U8) | second (x : Slice U8) | opening (x : Slice U8)
  | answer (x : Slice U8) | early (s : Usize) | close (b : Usize)
namespace Move
def run [Ext] : Move → ahead.pool.Pool → Bool → ahead.pool.Pool → Prop
  | start x, p => marked (ahead.pool.Pool.start p x) | engines x, p => marked (ahead.pool.Pool.engines p x)
  | roots x u, p => marked (ahead.pool.Pool.roots p x u) | toss x, p => marked (ahead.pool.Pool.toss p x) | echo x, p => marked (ahead.pool.Pool.echo p x)
  | ready x, p => marked (ahead.pool.Pool.ready p x) | commit x u, p => marked (ahead.blocks.Pool.commit p x u)
  | approve x a, p => marked (ahead.blocks.Pool.approve p x a) | score x u, p => marked (ahead.blocks.Pool.score p x u)
  | prove x, p => marked (ahead.blocks.Pool.prove p x) | coin x, p => marked (ahead.blocks.Pool.coin p x)
  | second x, p => marked (ahead.blocks.Pool.second p x) | opening x, p => marked (ahead.blocks.Pool.open p x)
  | answer x, p => marked (ahead.blocks.Pool.answer p x) | early s, p => marked (ahead.blocks.Pool.ahead p s)
  | close b, p => fun r p' => ahead.blocks.Pool.close p b = .ok p' ∧ r = false
/-- The number of a step of a block, from Commit to Answer, and the block. -/
def tag : Move → Option (ℕ × ℕ)
  | commit x _ => some (0, blockOf x) | approve x _ => some (1, blockOf x) | score x _ => some (2, blockOf x) | prove x => some (3, blockOf x)
  | coin x => some (4, blockOf x) | second x => some (5, blockOf x) | opening x => some (6, blockOf x) | answer x => some (7, blockOf x) | _ => none
/-- Prove, with the series of its block among series of m blocks. -/
def series (m : ℕ) : Move → Option (ℕ × ℕ)
  | prove x => some (0, blockOf x / m) | _ => none
/-- Reveal on block b, on an approval that passes (D7). -/
def Binds {Γ : Family} (did : Bytes) (K : Signer Γ) : Move → ℕ → Prop
  | approve x a, b => blockOf x = b ∧ bytes a.did.val = did ∧ bytes a.kid.val = K.kid ∧ nats a.set.val = K.signers ∧ nats a.signers.val = K.active ∧
      a.party.val = K.party K.j
  | _, _ => False
end Move

/-- On a pool that name gives for the form Z, over each sequence of calls of the code, each of the eight steps replies at most once on a
block, Prove replies at most once in a series, and the steps from Score on reply only on a block that Reveal bound before. The counts of Z
are below 2^16, so the request fixes Z. The claim limits replies and asks for none. -/
def Traces : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) O live,
  IsKey key.val K → Meets key.val O live → Brief O live →
  ∀ x most fresh p out, ahead.pool.Pool.name key x most fresh = .ok (.Ok (p, out)) → ∃ Z : Form, Z.Fine ∧ bytes x.val = request K.signers K.active Z ∧
    ∀ l, Plays Move.run p l → Single Move.tag l ∧ Single (Move.series Z.blocks) l ∧ After Move.tag (Move.Binds (bytes key.val.group.val.did.val) K) l

end Refine.PingoHelped.Ahead
