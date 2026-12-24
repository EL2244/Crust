import Refine.MoulinUnaided.Statement.Reading
import Refine.MoulinUnaided.Statement.Signing
/-! # The signing session of the code

src/sign.rs with the drivers of src/session.rs computes a request as Statement/Signing words it, on any incoming bytes. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Classical

/-- A loaded batch. A party is a signer and holds its share of s₁. -/
structure PreparedIs (p : sign.Prepared) (b : Batch) : Prop where
  (channel : ChannelIs p.channel b.ch) (alone : b.ch.parties.new = 0) (party : b.ch.party = b.fixed.party)
  (loaded : ∀ t, LoadedIs (b.fixed.setting t) p.loaded) (share : b.fixed.party → Below q p.key_share.val b.fixed.ks)
  (attempts : List.Forall₂ (Option.Rel fun x t => AttemptIs (b.fixed.setting t) x) p.attempts.val b.left)
  (few : b.left.length ≤ 32) (keyFile : FileIs p.key_file b.keyFile)
variable (H : Bytes → Out) (f : Fixed)
/-- The attempts in flight, and the one field of sums that they await. -/
def FlightIs (s : sign.Signing) (mu : Bytes) : Flight → List Field → Prop
  | .w ts, fs => s.round.val = 1 ∧ List.Forall₂ (fun x t => SentWIs (f.setting t) x) s.opened.val ts ∧
      s.picked.val = [] ∧ s.checked.val = [] ∧ ts.length ≤ 32 ∧ fs = [.values (768 * ts.length)]
  | .v cs, fs => s.round.val = 2 ∧ List.Forall₂ (fun x c => SentVIs (f.setting c.t) H mu c.W' c.p x) s.picked.val cs ∧
      s.checked.val = [] ∧ cs.length ≤ 32 ∧ fs = [.values cs.length]
  | .check cs, fs => s.round.val = 3 ∧ List.Forall₂ (fun x c => SentCheckIs (f.setting c.t) H mu c.W' c.p x) s.checked.val cs ∧
      cs.length ≤ 32 ∧ fs = [.values (3 * cs.length)]
  | .z cs, fs => s.round.val = 4 ∧ List.Forall₂ (fun x c => SentCheckIs (f.setting c.t) H mu c.W' c.p x) s.checked.val cs ∧
      cs.length ≤ 32 ∧ fs = [.values (1280 * cs.length)]
  | .over _, _ => False
/-- A request that branched from the channel c of its batch. -/
def SigningIs (c : Chan) (s : sign.Signing) (ch : Chan) (r : Request) (fs : List Field) : Prop :=
  ch.sid = c.sid ∧ ch.place = c.place ∧ ch.task = none ∧ ch.parties.new = 0 ∧ ch.party = f.party ∧ Gives H (digest call f.pk r.msg) (bytes s.mu.val) ∧
    s.signatures.val = [] ∧ FlightIs H f s (bytes s.mu.val) r.flight fs

variable [X : Ext]
abbrev signingCode := sign.Signing.Insts.Moulin_mpcSessionSessionPreparedTupleVecVecU8
/-- The attempts that are left, a message under 2^61 bytes formatted as FIPS 204's M', and the test of this form. -/
def Helpers : Prop :=
  (∀ p b, PreparedIs p b → sign.Prepared.left p ⦃ l =>
    nats l.val = (List.range b.left.length).filter fun n => (b.left.getD n none).isSome ⦄) ∧
  (∀ (c m : Slice U8), m.val.length < 2 ^ 61 → sign.formatted c m ⦃ r => r.map (bytes ·.val) =
    if c.val.length ≤ 255 then some (0 :: .ofNat 256 c.val.length :: bytes c.val ++ bytes m.val) else none ⦄) ∧
  ∀ m : Slice U8, sign.framed m ⦃ r => r = true ↔ Framed (bytes m.val) ⦄
/-- A signer starts on any request, for any sharing and message or any mark, and the coordinator opens a session on any list of
attempts, for a message under 2^61 bytes. Each call gives the batch that is left. -/
def Starts : Prop := ∀ H, Reads H → ∀ p b, PreparedIs p b → let O := calls
  let Started (r : core.result.Result _ Abort × sign.Prepared) (s : Except Abort (Party Request × Bytes) × Batch) :=
    Ends (fun (x : _ × alloc.vec.Vec U8) z => PartyIs (·.channel) (SigningIs H b.fixed b.ch) x.1 (some z.1) ∧ bytes x.2.val = z.2)
      r.1 s.1 ∧ PreparedIs r.2 s.2
  (∀ s y m : Slice U8, sign.Prepared.sign p s y m ⦃ r => Started r (b.sign O (bytes s.val) (bytes y.val) (bytes m.val)) ⦄) ∧
  (∀ mark (y : Slice U8), sign.Prepared.sign_key_file p mark y ⦃ r => Started r (b.signKeyFile O (bytes mark.bytes.val) (bytes y.val)) ⦄) ∧
  ∀ ns m : Slice U8, m.val.length < 2 ^ 61 → sign.Prepared.request p ns m ⦃ r =>
    let s := b.request O (nats ns.val) (bytes m.val)
    Ends (fun x z => CoordinatorIs (·.channel) (SigningIs H b.fixed b.ch) x.1 z.1 ∧ bytes x.2.val = z.2) r.1 s.1 ∧
      PreparedIs r.2 s.2 ⦄
/-- The rounds, for a request of the batch with the channel c and the data f. The context is that batch, with any attempts
left, or a batch with another identifier, place or role. -/
def Rounds : Prop := ∀ H, Reads H → ∀ f c p b, PreparedIs p b →
  (b.ch.sid = c.sid → b.ch.place = c.place → b.fixed.party = f.party → b.fixed = f) → let O := calls
  PartyMeets (·.channel) (SigningIs H f c) signingCode O (signing O H b) p (fun _ _ => True) ∧
  CoordinatorMeets (·.channel) (SigningIs H f c) signingCode O (signing O H b) p fun l s => owned l.val = s.map sigBytes
/-- All claims on signing, on a machine with words of 64 bits. -/
def Signs : Prop := Wide → Helpers ∧ Starts ∧ Rounds
end Refine.MoulinUnaided.Wire
