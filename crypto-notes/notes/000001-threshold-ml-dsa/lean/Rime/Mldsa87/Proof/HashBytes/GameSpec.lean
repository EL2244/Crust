import Rime.Mldsa87.Proof.HashBytes.CodeSpec
import Rime.Mldsa87.Proof.KeyGeneration.ShellSpec
/-! # Rime at ML-DSA-87: SHAKE256 as one random function on byte strings

One random function from byte strings to L bytes stands for SHAKE256. HK and H read it at the heads, lengths and parts
of the specification, the group's calls of FIPS 204's hash read it at their own inputs, and each answer is read from
the start of the stream. All steps are those of the inner game (Rime.Mldsa87.Model.Protocol). The adversary may call
the function at any string. If whole holds, it gets all L bytes. Otherwise it gets the bytes that honest code reads at
that string, then zeros. ExpandA is one random function of ρ here, and Rime.Mldsa87.Proof.HashBytes.WideSpec puts
SHAKE128 under it.

*Limits.* F, ML-DSA-87 for the identity keys and ML-KEM-1024 are fixed functions, and their own hashes stay off this
function. This is a premise of the model. It asks more than at ML-DSA-65, since the group's calls of FIPS 204's hash
now have the lengths of an identity key's calls (2,592, 1,088 and 64 bytes), so lengths do not part the two uses. FIPS
204's calls read 256 bytes, and SampleInBall is cut there. A message must decode (Coding.Fair), and the caps 2^50 and
2^60 on lengths are this module's own. The decoding of a string (Coding.sort) is written by choice. No program for it is written or counted here. The head
rime/keygen/sub is not in the specification. It gives the adversary more outside uses of an honest seed, and it counts
in the price of heads. -/
open Common.Hop Rime.Mldsa87.Encoding
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Common Rime.Mldsa87.Encoding
variable {G : Setting} {T : Signer G}

/-- How a signing form meets bytes: the wire w, the bytes of each input of the hash in sessions, the inputs whose fields
fit their encoding, how an answer is read from a stream, the bytes that give an answer, and the length L of a stream. -/
structure Coding (T : Signer G) where
  (w : Wire G) (input : T.P → Bytes) (sized : T.P → Prop) (read : Encoding.Stream → (x : T.P) → T.A x) (pack : (x : T.P) → T.A x → Bytes) (L : ℕ)
variable (C : Coding T)
/-- The string at which a typed point reads SHAKE256. An input of FIPS 204's hash is its own string. A call of ExpandA
does not read SHAKE256, and its value here is not used. -/
def Coding.code : Ora T → Bytes | .h x => Encoding.input C.w x | .s x => C.input x | .f y => y | .a _ => []
/-- The points of key generation and of sessions whose fields fit their encoding and whose strings have under 2^64 bytes. -/
def Coding.Own : Ora T → Prop
  | .h x => Sized x ∧ (Encoding.input C.w x).length < 2 ^ 64 | .s x => C.sized x ∧ (C.input x).length < 2 ^ 64 | _ => False
/-- The answer at a typed point, read from a stream. A call of FIPS 204's hash reads 256 bytes. -/
def Coding.reading (o : Encoding.Stream) : (z : Ora T) → z.Ans | .h x => Encoding.read o x | .s x => C.read o x | .f _ => o.cut 0 256 | .a _ => 0
/-- A string of n bytes as a stream, with zeros after it. -/
def stream {n : ℕ} (o : B n) : Encoding.Stream := fun i => if h : i < n then o ⟨i, h⟩ else 0
/-- The string begins with the head of a description or with rime/keygen/sub, goes on past the head, and is the string of
no point that Own allows. It stands for the first value of a run under another suite or row. A string of 64 bytes is
an input of FIPS 204's hash, also if it is a head. -/
def Coding.Rooted (y : Bytes) : Prop := (64 < y.length ∧
  (y.take 64 = padded "rime/keygen/description" ∨ y.take 64 = padded "rime/keygen/sub")) ∧ ¬ ∃ z, C.Own z ∧ C.code z = y
/-- The typed point that a string stands for: a point that Own allows if there is one, else the point other if the string
is Rooted, else an input of FIPS 204's hash. Framed of Rime.Mldsa87.Proof.HashBytes.WideSpec says that the first is
unique. -/
def Coding.sort (y : Bytes) : Ora T :=
  if h : ∃ z, C.Own z ∧ C.code z = y then h.choose else if C.Rooted y then .h (.other y) else .f y
def packName : (x : DrawName G) → x.Ans → Bytes | .role, a | .kem, a | .nonce, a | .sig, a | .m .., a => a.bytes
def packDeal : (x : Deal G) → x.Ans → Bytes | .opening _, a | .coin, a | .root, a | .seed _, a => a.bytes
/-- The bytes that give an answer at a point of key generation. -/
def packPt : (x : Point G) → x.Ans → Bytes
  | .draw _ _ x, a => packName x a
  | .dealDraw _ x, a => packDeal x a
  | .pad _, a => flat (List.ofFn a)
  | .rootKey _, a | .rho .., a => a.1.bytes ++ a.2.bytes
  | .image .., a => a.1.bytes ++ (List.ofFn a.2).flatMap wide
  | .identity _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .id _, a | .piece .., a | .coin .., a | .dealDigest .., a => a.bytes
/-- The bytes that give the answer a at the point z. -/
def Coding.packing : (z : Ora T) → z.Ans → Bytes | .h x, a => packPt x a | .s x, a => C.pack x a | .f _, a => B.bytes a | .a _, _ => []
/-- The stream that begins with the bytes of the answer a and goes on as r. -/
def Coding.fill (z : Ora T) (a : z.Ans) (r : B C.L) : B C.L := fun i => (C.packing z a).getD i (r i)
/-- Identity keys, encapsulation keys and ciphertexts have one encoding each, with the lengths of ML-DSA-87 and
ML-KEM-1024, and the wire has the given prefix and suite byte. At the suite w.suite the last clause tests nothing. The
number of attempts in the description is free. -/
def Wired (w : Wire G) (suite : Fin 256) (pre : String) : Prop :=
  w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ w.pre = pre ∧ w.suite = suite
/-- The same under the prefix rime/masked-87/ or rime/flags-87/, for each suite byte. -/
def WiredMasked (w : Wire G) : Prop := w.Fits ∧ (∀ x, (w.ct x).length = 1568) ∧ MaskedForm w.pre
theorem Wired.masked {w : Wire G} {s} (i : Wired w s "rime/masked-87/") : WiredMasked w := ⟨i.1, i.2.1, .inl i.2.2.1⟩
theorem Wired.flags {w : Wire G} {s} (i : Wired w s "rime/flags-87/") : WiredMasked w := ⟨i.1, i.2.1, .inr i.2.2.1⟩

/-- The two oracles of this game: SHAKE256 at a string, and ExpandA at ρ. -/
inductive Hash | o (y : Bytes) | a (rho : Key)
abbrev Hash.Ans (L : ℕ) : Hash → Type | o _ => B L | a _ => Mat
def Hash.law (L : ℕ) : (z : Hash) → PMF (z.Ans L) | o _ => unif _ | a _ => unif _
/-- How honest code reads a typed point: it calls SHAKE256 at the point's string and reads the answer from the stream, or
calls ExpandA. -/
def Coding.text : (z : Ora T) → Prog Hash (Hash.Ans C.L) z.Ans
  | .a rho => call (Hash.a rho)
  | z => (fun o => C.reading (stream o) z) <$> call (Hash.o (C.code z))
/-- A step from one view to the next that fits its encoding: the round fits two bytes, there are under 2^50 digests, and
the common string has under 2^60 bytes. -/
def short (s : Step) : Prop := s.1 < 2 ^ 16 ∧ s.2.1.length < 2 ^ 50 ∧ s.2.2.length < 2 ^ 60
/-- A description of this row with a name of under 256 bytes, or a string that is Rooted. -/
def Coding.FairRoot : Root G → Prop | .inl p => p.name.length < 256 | .inr x => C.Rooted x
/-- A use of an honest party's seed outside the named group whose fields fit their encoding. -/
def Coding.FairAway : Away G → Prop
  | .run z _ => C.FairRoot z
  | .round V k j .. => k < 2 ^ 16 ∧ j < 2 ^ 16 ∧ match V with
    | .root z => C.FairRoot z | .near z s => C.FairRoot z ∧ short s | .far _ s s' => short s ∧ short s'
  | .certify z _ _ j secret tail _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ secret.length < 2 ^ 60 ∧ tail.length < 2 ^ 60
  | .reopen z _ _ j b _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ b.1.length < 2 ^ 60
  | .ack .. => True
/-- The messages of the inner game that the adversary may send: all but calls of typed oracles, names of 256 bytes or
more, and outside uses of a seed that do not fit their encoding. -/
def Coding.Fair : Call T → Prop | .ora _ => False | .name p => p.name.length < 256 | .away _ x => C.FairAway x | _ => True
/-- The adversary calls an oracle, or sends a message of the inner game that decodes. -/
inductive Ask (C : Coding T) | hash (z : Hash) | send (x : Call T) (ok : C.Fair x)
variable {C}
abbrev Ask.Reply : Ask C → Type | hash z => z.Ans C.L | send x _ => x.Reply
def Ask.isOra : Ask C → Bool | hash _ => true | _ => false
/-- An adversary on bytes: given the honest identity keys, a program that calls the oracles, sends messages and hands in a
forgery. -/
abbrev Attacker (C : Coding T) := (Party G → Option G.W.identity.VK) → Prog (Ask C) Ask.Reply (Forgery G)
/-- The last step of an inner game, which judges the forgery on the final state. It fixes the notion of win. -/
abbrev Last (T : Signer G) := Forgery G → State T → Prog (Empty ⊕ Ora T) (Two Nothing Ora.Ans) Bool
variable (C) (whole : Bool)
/-- What the adversary gets of the stream o at the string y: all of it if whole holds, and else the bytes that honest code
reads there, then zeros. -/
def shown (y : Bytes) (o : B C.L) : B C.L := if whole then o else C.fill (C.sort y) (C.reading (stream o) (C.sort y)) 0
/-- How the game answers: a call by one call of the oracle, and a message by the inner game's answer, with each typed
point read through text. -/
def answer : (x : Ask C) → State T → Prog Hash (Hash.Ans C.L) (x.Reply × State T)
  | .hash (.o y), s => (fun o => (shown C whole y o, s)) <$> call (Hash.o y)
  | .hash (.a rho), s => (·, s) <$> call (Hash.a rho)
  | .send x _, s => (Mldsa87.answer x s).via C.text
/-- The inner game on bytes, with the last step l. -/
def game (l : Last T) : Game (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) :=
  .on (Hash.law C.L) ((raise ((Mldsa87.game T .weak).first ())).via C.text) (answer C whole) fun f s => (raise (l f s)).via C.text

/-- The 71 heads and rime/keygen/sub. -/
def tags : List String := heads ++ ["rime/keygen/sub"]
/-- The seed ρ equals the first 32 bytes of a padded head, so a public key with this ρ begins as a framed input does. -/
def Half (rho : Key) : Prop := ∃ s ∈ tags, rho.bytes = (padded s).take 32
/-- The layer that forwards each call and keeps the first recovery data that Recover accepts and whose ρ meets Half. It
hands these data in with the forgery, if there are any. -/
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
/-- The price of reading FIPS 204's inputs and Rime's framed inputs from one function, for an adversary B of the inner
game with gains v, where n counts the calls of honest code. The first term pays for a 64-byte output that is one of
the 72 heads. The rest pays for an accepted key whose ρ begins as a head does: a collision of digests, an output of H
under dkg/rho that begins so, a forged signature of an identity key (one term euf for each honest party), or two equal
seeds, inside one use of hiding on the honest seeds. -/
def heading (B : Mldsa87.Attacker T) (v : Gains) (n : ℕ) : ℝ :=
  let μ : ℝ := G.n / 2 ^ 256
  max 0 (v.search 1 n (72 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256))
    + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Keygen.Shell.toEuf T).run ((toRec T).run B)))
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
end Rime.Mldsa87.Whole
