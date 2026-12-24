import Rime.BoundSessions.Proof.Encoding.One
import Rime.BoundSessions.Proof.KeyGeneration.ShellSpec
import Rime.Model.HashBytes
/-! # Bound sessions: one hash on bytes

The definitions of Rime.Model.HashBytes, for key generation with locks. -/
open Common.Hop Rime.BoundSessions.Encoding Rime.Encoding
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Stream Wire padded strings wide)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Whole
export Rime.Whole (Hash Hash.Ans Hash.a Hash.law Hash.o packDeal packName short stream)
end Rime.BoundSessions.Whole
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Encoding
variable {G : Setting} {T : Signer G}

/-- How a signing form writes the inputs of the hash and reads its answers, and the length L of a stream. -/
structure Coding (T : Signer G) where
  (w : Wire G) (input : T.P → Bytes) (sized : T.P → Prop) (read : Encoding.Stream → (x : T.P) → T.A x) (pack : (x : T.P) → T.A x → Bytes) (L : ℕ)
variable (C : Coding T)
def Coding.code : Ora T → Bytes | .h x => Encoding.input C.w x | .s x => C.input x | .f y => y | .a _ => []
/-- The inputs under the heads of this row and suite, whose fields fit their encoding and whose strings have under 2^64 bytes. -/
def Coding.Own : Ora T → Prop
  | .h x => Encoding.Sized x ∧ (Encoding.input C.w x).length < 2 ^ 64 | .s x => C.sized x ∧ (C.input x).length < 2 ^ 64 | _ => False
def Coding.reading (o : Encoding.Stream) : (z : Ora T) → z.Ans | .h x => Encoding.read o x | .s x => C.read o x | .f _ => o.cut 0 256 | .a _ => 0
def Coding.Rooted (y : Bytes) : Prop :=
  (y.take 64 = padded "rime/keygen/description" ∨ y.take 64 = padded "rime/keygen/sub") ∧ ¬ ∃ z, C.Own z ∧ C.code z = y
/-- The use of the hash that a string stands for: an input of this row, found by choice over a code that is one to one,
the root of another description (also under the head rime/keygen/sub, which the specification does not use and which counts as the 72nd head in heading), or an input of FIPS 204's hash. -/
def Coding.sort (y : Bytes) : Ora T :=
  if h : ∃ z, C.Own z ∧ C.code z = y then h.choose else if C.Rooted y then .h (.other y) else .f y
def packPt : (x : Point G) → x.Ans → Bytes
  | .draw _ _ x, a => packName x a
  | .dealDraw _ x, a => packDeal x a
  | .pad _, a => flat (List.ofFn a)
  | .rootKey _, a | .rho .., a => a.1.bytes ++ a.2.bytes
  | .image .., a => a.1.bytes ++ (List.ofFn a.2).flatMap wide
  | .identity _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .id _, a | .piece .., a | .coin .., a | .dealDigest .., a | .lock .., a => a.bytes
def Coding.packing : (z : Ora T) → z.Ans → Bytes | .h x, a => packPt x a | .s x, a => C.pack x a | .f _, a => B.bytes a | .a _, _ => []
def Coding.fill (z : Ora T) (a : z.Ans) (r : B C.L) : B C.L := fun i => (C.packing z a).getD i (r i)

/-- How honest code reads its uses of the hash from the function on bytes. -/
def Coding.text : (z : Ora T) → Prog Hash (Hash.Ans C.L) z.Ans
  | .a rho => call (Hash.a rho)
  | z => (fun o => C.reading (stream o) z) <$> call (Hash.o (C.code z))
def Coding.FairRoot : Root G → Prop | .inl p => p.name.length < 256 | .inr x => C.Rooted x
def Coding.FairAway : Away G → Prop
  | .run z _ => C.FairRoot z
  | .round V k j .. => k < 2 ^ 16 ∧ j < 2 ^ 16 ∧ match V with
    | .root z => C.FairRoot z | .near z s => C.FairRoot z ∧ short s | .far _ s s' => short s ∧ short s'
  | .certify z _ _ j secret tail _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ secret.length < 2 ^ 60 ∧ tail.length < 2 ^ 60
  | .reopen z _ _ j b _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ b.1.length < 2 ^ 60
  | .ack .. => True
/-- The messages that decode: names under 256 bytes and, in outside uses of a seed, numbers of 16 bits, under 2^50 digests a step, strings under 2^60 bytes, and
a root that is a description or a Rooted string. -/
def Coding.Fair : Call T → Prop | .ora _ => False | .name p => p.name.length < 256 | .away _ x => C.FairAway x | _ => True
inductive Ask (C : Coding T) | hash (z : Hash) | send (x : Call T) (ok : C.Fair x)
variable {C}
abbrev Ask.Reply : Ask C → Type | hash z => z.Ans C.L | send x _ => x.Reply
def Ask.isOra : Ask C → Bool | hash _ => true | _ => false
abbrev Attacker (C : Coding T) := (Party G → Option G.W.identity.VK) → Prog (Ask C) Ask.Reply (Forgery G)
abbrev Last (T : Signer G) := Forgery G → State T → Prog (Empty ⊕ Ora T) (Two Nothing Ora.Ans) Bool
variable (C) (whole : Bool)
/-- What a call shows: the whole stream, or the bytes of the model's answer at that input, then zeros. At pads, boxes, tr, μ and the commitment hash, and at
root keys in the forms with pair keys, these are more than the specification reads. -/
def shown (y : Bytes) (o : B C.L) : B C.L := if whole then o else C.fill (C.sort y) (C.reading (stream o) (C.sort y)) 0
def answer : (x : Ask C) → State T → Prog Hash (Hash.Ans C.L) (x.Reply × State T)
  | .hash (.o y), s => (fun o => (shown C whole y o, s)) <$> call (Hash.o y)
  | .hash (.a rho), s => (·, s) <$> call (Hash.a rho)
  | .send x _, s => (BoundSessions.answer x s).via C.text
/-- The inner game with the last step l, with SHAKE256 as one random function on bytes. -/
def game (l : Last T) : Game (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) :=
  .on (Hash.law C.L) ((raise ((BoundSessions.game T .weak).first ())).via C.text) (answer C whole) fun f s => (raise (l f s)).via C.text
/-- The layer to typed oracles. It passes each call and message on, and takes unread bytes from a table of its own. -/
def toTyped : Layer (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Call.Reply (T := T)) (Forgery G) where
  σ := Unit
  Z := Bytes
  V _ := B C.L
  ν _ := unif _
  first vk := pure (vk, ())
  host
    | .hash (.o y), s => .ask (.inl (.ora (C.sort y))) fun a =>
        if whole then .ask (.inr y) fun r => .ret (C.fill _ a r, s) else .ret (C.fill _ a 0, s)
    | .hash (.a rho), s => .ask (.inl (.ora (.a rho))) fun a => .ret (a, s)
    | .send x _, s => .ask (.inl x) fun a => .ret (a, s)
  last f _ := pure f

def tags : List String := Encoding.heads ++ ["rime/keygen/sub"]
def Headed (y : Bytes) : Prop := ∃ s ∈ tags, y.take 64 = padded s
def Half (rho : Key) : Prop := ∃ s ∈ tags, rho.bytes = (padded s).take 32
/-- The layer that hands in the first recovery data that Recover accepts and whose ρ begins like a head of the hash, if
there are any. -/
def toRec (T : Signer G) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Call.Reply (T := T)) (Forgery G) where
  σ := Option (RecoveryData G)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, none)
  host
    | .recover i r, s => .ask (.inl (.recover i r)) fun b => .ret (b, if b.1 ∧ Half r.publicValues.rho then s.or (some r) else s)
    | x, s => .ask (.inl x) fun a => .ret (a, s)
  last f s := pure { f with recoveryData := s.getD f.recoveryData }
/-- The price of inputs of FIPS 204's hash that begin like a head: tr or μ is a head, or a key begins like one, so that a
digest collides, a signature of an identity key is forged, the hash gave such a ρ, two seeds are equal, or an honest seed is guessed. The identity keys enter by the game with
named rnd. -/
def heading (B : BoundSessions.Attacker T) (v : Gains) (n : ℕ) : ℝ :=
  let μ : ℝ := G.n / 2 ^ 256
  max 0 (v.search 1 n (72 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256))
    + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Keygen.Shell.toEuf T).run ((toRec T).run B)))
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
end Rime.BoundSessions.Whole
