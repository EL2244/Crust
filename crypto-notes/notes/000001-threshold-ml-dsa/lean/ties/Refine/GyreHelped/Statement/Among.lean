import Refine.GyreHelped.Statement.Signer
import Rust.GyreHelpedAmong.Funs
/-! # Round 1 under an approved set of signers

A host calls `round1_among`, which takes the signers that its caller approved beside the message. The call `round1` of the other claims
and of the games is private to the crate's module `sign`, which rests on Rust's privacy. The game of `GyreHelpedBatch/Statement/Play/Public` plays `round1_among`. It either is `round1`
on the same arguments or refuses with no change, on a test that reads the names and sets of held attempts alone. -/
noncomputable section
namespace Refine.GyreHelped.Among
open Aeneas Aeneas.Std Result Rust Classical Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open gyre_helped.sign.among.Signer (round1_among)

variable {P : Setting}
/-- The attempt is one of the signers `S`, in any order and with any repeats in `S`. -/
def Of (a : Attempt P) (S : List ℕ) : Prop := ∀ i, i ∈ a.S.map Fin.val ↔ i ∈ S
/-- The bytes start with the name of a held attempt of other signers than `S`. -/
def ForOthers (s : Signer P) (S : List ℕ) (b : Bytes) : Prop :=
  ∃ n rest a, b = Name.bytes n ++ rest ∧ s.held[s.place n]? = some a ∧ ¬ Of a.1 S

/-- **The test.** Under all outside calls and public values, the call refuses an attempt of other signers with no change, and else it is `round1`. -/
def Tests : Prop := ∀ [Ext] (O : Oracles) (P : Setting) x (s : Signer P) p (S : Slice U32) (msg b : Slice U8), IsSigner O x s → Small b.val →
  round1_among x p S msg b = if ForOthers s (nats S.val) (bytes b.val) then ok (.Err .Message, x) else x.round1 p msg b
/-- **A reply binds message and set.** Take a public value that holds the signer's setting and outside calls that compute oracles. The call returns. A reply is
the specification's, on a request for the approved message and an attempt
of the approved signers that is held and not begun. A refusal leaves the specification's state as it was. -/
def Binds : Prop := ∀ [X : Ext] (O : Oracles) (P : Setting) p x (s : Signer P) (S : Slice U32) (msg b : Slice U8),
  Plays X O → IsPublic p P → IsSigner O x s → Small b.val → round1_among x p S msg b ⦃ r x' => match r with
    | .Ok v => (s.round1 O (bytes msg.val) (bytes b.val)).1 = .ok (bytes v.val) ∧ IsSigner O x' (s.round1 O (bytes msg.val) (bytes b.val)).2 ∧
        ∃ n a, bytes b.val = request1 (n, bytes msg.val) ∧ s.held[s.place n]? = some (a, .held) ∧ Of a (nats S.val)
    | .Err _ => IsSigner O x' s ⦄
def Claim : Prop := Wide → Tests ∧ Binds

/-- **Witness and control.** At 2 of 3 holder 0 holds an attempt of holders 0 and 2. On one request the call refuses under an approval for
holders 0 and 1, where `round1` replies, and it gives that reply under an approval for holders 2 and 0. -/
def Met : Prop := Wide → ∀ O : Oracles, ∃ (X : Ext) (P : Setting) (p : key.Public) (x x' : sign.Signer) (s : Signer P) (S S' : Slice U32)
    (msg b : Slice U8) (v : alloc.vec.Vec U8), (P.N, P.T) = (3, 2) ∧ Plays X O ∧ IsPublic p P ∧ IsSigner O x s ∧ Small b.val ∧ s.key.me.val = 0 ∧
    s.held.map (·.1.S.map Fin.val) = [[0, 2]] ∧ nats S.val = [0, 1] ∧ nats S'.val = [2, 0] ∧
    @round1_among X x p S msg b = ok (.Err .Message, x) ∧ @sign.Signer.round1 X x p msg b = ok (.Ok v, x') ∧
    @round1_among X x p S' msg b = ok (.Ok v, x')
end Refine.GyreHelped.Among
