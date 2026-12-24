import Refine.PingoHelped.Statement.Store
import Refine.PingoHelped.Statement.Rounds
/-! # The calls of key generation compute these rounds

ML-KEM-1024 and ML-DSA-87 are any functions that end, with short keys and ciphertexts, and the allocator never refuses. No claim covers
rounds 2 to 5 on the two rows for dealt masks or on the five rows that serve helpers ahead alone. No claim says that a run passes round 2 or 3,
that holders get equal seeds, that the inputs of the hashes lie apart or that masks hide, and none bounds an adversary. A commitment hashes sd
and binds no byte of a contribution, so round 5 signs on any well-formed contributions under the same commitments. The claims also hold on copied runs,
on repeated fresh bytes and for a caller that reads kid or party from the string that it loads or forms the digest anew after the first run on a
seed, which the specification forbids, and any seeds of 32 bytes load under their own tag. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest)
open List (ofFn range)
open glaze_helped
open pingo (Keys)
open Refine.Pingo (Obeys underKid)

/-- describe joins the head and the keys, if these have their count and length. named gives the head of a string, and tests neither tag
nor certificate. -/
def Describes : Prop := Words64 → (∀ p x (keys : Slice (alloc.vec.Vec U8)), IsPlan p x → x.Valid → keygen.describe p keys ⦃ r =>
    Res (fun a b => bytes a.val = b) r (if keys.length = x.row.N ∧ ∀ v ∈ keys.val, v.length = 4160 then .ok (x.head ++ (owned keys.val).flatten)
      else .error .Malformed) ⦄) ∧
  ∀ desc m : Slice U8, Runs (keygen.named desc m) (headed (bytes desc.val) (bytes m.val)).run
    (Res fun r y => (r.1.val, bytes r.2.1.val, bytes r.2.2.val) = y.1)
/-- verify and load, on any bytes, give these values or refusals. A group that verify gives has the kid that it was given, and a store that
load gives meets the premise of Stores and Approves. -/
def Loads : Prop := ∀ [Keys] C, Obeys C → Words64 → ∀ desc m cert : Slice U8,
  (∀ kid, Runs (keygen.verify desc kid m cert) (underKid (bytes kid.val) (bytes m.val) (verified C (bytes desc.val) (bytes m.val) (bytes cert.val)) []).run
    (Res fun g y => IsRecord g y.1.1 y.1.2 ∧ g.kid = kid)) ∧
  ∀ kid (i : Usize), Runs (keygen.load desc (kid, i) m cert) (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes m.val)).run
    (Res fun s y => IsStore s y.1.1 y.1.2)

/-- The value k of the code holds the run s. -/
structure IsRun (k : keygen.KeyGen) (s : Run) : Prop where
  plan : IsPlan k.s.plan s.k.x ∧ s.k.x.Valid ∧ k.s.n.val = s.N ∧ k.i.val = s.k.i ∧ s.k.i < s.N
  names : bytes k.s.did.val = s.did ∧ bytes k.s.keys.val = s.keys ∧ k.s.keys.val.length = 4160 * s.N ∧ bytes k.lasting.val.val = s.lasting ∧
    bytes k.run.val.val = s.run ∧ bytes k.own.val = s.own
  dealt : k.s.seeds.val.map (fun y => (y.1.val, y.2.val)) = s.k.x.seeded.map (fun H => (H, s.k.x.dealer H)) ∧ k.s.counts.val.length = s.N * s.N ∧
    ∀ i < s.N, ∀ j < s.N, (k.s.counts.val[i * s.N + j]!).val = (s.k.x.seeded.filter fun H => s.k.x.dealer H = i ∧ H.testBit j).length
  seeds : nats k.held.val = s.k.held ∧ nats k.dealers.val = s.k.held.map s.k.x.dealer ∧ bytes k.seeds.val.val = s.k.held.flatMap s.k.seed ∧
    ∀ H ∈ s.k.held, (s.k.seed H).length = 32
  sent : k.sent.val.map (fun y => (bytes y.1.val, bytes y.2.val.val)) = s.sent ∧ s.sent.length = s.others.length
  round : k.round.val = s.round ∧ 1 ≤ s.round ∧ s.round ≤ 4
  listed : 2 ≤ s.round → bytes k.listed.val = s.listed ∧ s.listed.length = (if s.round = 4 then 64 + s.k.x.part else 64) * s.N ∧
    bytes k.sid.val = s.k.sid
  tossed : if s.round ≤ 2 then k.part.val.val = [] else
    (bytes k.part.val.val = s.part ∧ bytes k.sd.val.val = s.sd) ∧ bytes k.salt.val = s.k.salt ∧ bytes k.rho.val = s.rho
/-- start, on any bytes, and reply, on a row of Table 1 of specs/glaze-helped.md and any bytes, never panic and give the message or refusal of the text. They fail
to end only where a stream of masks or of a stock piece runs short. -/
def Generates : Prop := ∀ [Keys] C, Obeys C → Words64 →
  (∀ seed served i (desc : Slice U8) fresh, Runs (keygen.KeyGen.start seed served i desc fresh)
    (begin C (bytes seed.val) (bytes served.val) i.val (bytes desc.val) (bytes fresh.val) []).run (Res fun r y => IsRun r.1 y.1.1 ∧ bytes r.2.val = y.1.2)) ∧
  ∀ k s (m : Slice U8), IsRun k s → s.k.x.line ∈ online → Runs (keygen.KeyGen.reply k m) (s.reply C (bytes m.val)).run (Res fun
    | .Send k' out, (.inl y, _) => IsRun k' y.1 ∧ bytes out.val = y.2
    | .Certify record stored sig, (.inr y, _) => (bytes record.val, bytes stored.val.val, bytes sig.val) = y
    | _, _ => False)

/-- The relay takes any description and any messages. A round that it refuses changes nothing. -/
def Relays : Prop := ∀ [Keys] C, Obeys C → Words64 → ∃ Stands : keygen.Relay → Plan → ℕ → Prop,
  (∀ desc : Slice U8, Runs (keygen.Relay.new desc) (setup C (bytes desc.val) []).run (Res fun r y => Stands r y.1.1 0)) ∧
  ∀ r x n (m : Slice (alloc.vec.Vec U8)), Stands r x n → Runs (keygen.Relay.impl.round r m) (forwarded x n (owned m.val) []).run fun a y =>
    Res (fun v z => owned v.val = z.1) a.1 y ∧ Stands a.2 x (if y.isOk then n + 1 else n)

def Keying : Prop := Describes ∧ Loads ∧ Generates ∧ Relays

end Refine.PingoHelped
