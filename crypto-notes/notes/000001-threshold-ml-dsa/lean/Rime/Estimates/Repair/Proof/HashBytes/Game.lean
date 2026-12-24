import Rime.Estimates.Proof.HashBytes.Game
import Rime.Estimates.Repair.Model.Signing
import Rime.Estimates.Repair.Proof.HashBytes.OneSpec
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellSpec
import Rime.Estimates.Repair.Proof.MovePlan
/-! # Suites 7 and 11: the inner game with SHAKE256 as one function on bytes -/
open Common.Hop Rime.Encoding Rime.Estimates.Repair.Encoding
noncomputable section
namespace Rime.Estimates.Repair.Whole
open Rime.Estimates.Whole
variable [M : Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Encoding
variable {G : Setting} {T : Signer G}

/-- How a signing form meets bytes: the wire w, the bytes of each input of the hash in sessions, the inputs whose fields
fit their encoding, how an answer is read from a stream, the bytes that give an answer, and the length L of a stream. -/
structure Coding (T : Signer G) where
  (w : Wire G) (input : T.P → Bytes) (sized : T.P → Prop) (read : Encoding.Stream → (x : T.P) → T.A x) (pack : (x : T.P) → T.A x → Bytes) (L : ℕ)
variable (C : Coding T)
/-- The string at which a typed input reads SHAKE256. An input of FIPS 204's hash is its own string. A call of ExpandA
does not read SHAKE256, and its value here is not used. -/
def Coding.code : Ora T → Bytes | .h x => Encoding.input C.w x | .s x => C.input x | .f y => y | .a _ => []
/-- The inputs of key generation and of sessions whose fields fit their encoding and whose strings have under 2^64 bytes. -/
def Coding.Own : Ora T → Prop
  | .h x => Encoding.Sized x ∧ (Encoding.input C.w x).length < 2 ^ 64 | .s x => C.sized x ∧ (C.input x).length < 2 ^ 64 | _ => False
/-- The answer at a typed input, read from a stream. A call of FIPS 204's hash reads 256 bytes. -/
def Coding.reading (o : Encoding.Stream) : (z : Ora T) → z.Ans | .h x => Encoding.read o x | .s x => C.read o x | .f _ => o.cut 0 256 | .a _ => 0
export Rime.Estimates.Whole (stream)
/-- The string begins with the prefix of a description or with rime/keygen/sub and is no input of this group. It stands
for the description of another group. -/
def Coding.Rooted (y : Bytes) : Prop :=
  (y.take 64 = padded "rime/keygen/description" ∨ y.take 64 = padded "rime/keygen/sub") ∧ ¬ ∃ z, C.Own z ∧ C.code z = y
/-- The use of the hash that a byte string stands for. It is written by choice. It is a program only where the encodings
of keys and ciphertexts have decoders, as those of FIPS 203 and 204 have, and no parser is written here. -/
def Coding.sort (y : Bytes) : Ora T :=
  if h : ∃ z, C.Own z ∧ C.code z = y then h.choose else if C.Rooted y then .h (.other y) else .f y
export Rime.Estimates.Whole (packName packDeal)
/-- The bytes that give an answer at an input of key generation. -/
def packPt : (x : Point G) → x.Ans → Bytes
  | .draw _ _ x, a => packName x a
  | .dealDraw _ x, a => packDeal x a
  | .pad _, a => flat (List.ofFn a)
  | .pieceKey .., a | .rho .., a => a.1.bytes ++ a.2.bytes
  | .image .., a => a.1.bytes ++ (List.ofFn a.2).flatMap wide
  | .mend _ _ (.kem _), a => a.bytes
  | .mend _ _ (.coin ..), a => a.bytes
  | .identity _, a | .partyKey .., a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .wrap .., a | .piece .., a | .coin .., a | .dealDigest .., a => a.bytes
/-- The bytes that give the answer a at the input z. -/
def Coding.packing : (z : Ora T) → z.Ans → Bytes | .h x, a => packPt x a | .s x, a => C.pack x a | .f _, a => B.bytes a | .a _, _ => []
/-- The stream that begins with the bytes of the answer a and goes on as r. -/
def Coding.fill (z : Ora T) (a : z.Ans) (r : B C.L) : B C.L := fun i => (C.packing z a).getD i (r i)
export Rime.Estimates.Whole (packFlags)
/-- The coding of this form under the wire w. -/
def codeFlags {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) : Coding (Masked.signer ρ W) :=
  ⟨w, inputFlags, SizedFlags, readFlags, packFlags, Encoding.reach (Masked.setting ρ W) ρ.K⟩

export Rime.Estimates.Whole (Hash Hash.Ans Hash.law)
/-- How honest code reads a typed input: it calls SHAKE256 at the input's string and reads the answer from the stream, or
calls ExpandA. -/
def Coding.text : (z : Ora T) → Prog Hash (Hash.Ans C.L) z.Ans
  | .a rho => call (Hash.a rho)
  | z => (fun o => C.reading (stream o) z) <$> call (Hash.o (C.code z))
export Rime.Estimates.Whole (short)
/-- A description with a name of under 256 bytes, or a string that stands for the description of another group. -/
def Coding.FairRoot : Root G → Prop | .inl p => p.name.length < 256 | .inr x => C.Rooted x
/-- A use of an honest party's seed outside the named group whose fields fit their encoding. -/
def Coding.FairAway : Away G → Prop
  | .run z _ => C.FairRoot z
  | .round V k j .. => k < 2 ^ 16 ∧ j < 2 ^ 16 ∧ match V with
    | .root z => C.FairRoot z | .near z s => C.FairRoot z ∧ short s | .far _ s s' => short s ∧ short s'
  | .certify z _ _ j secret tail _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ secret.length < 2 ^ 60 ∧ tail.length < 2 ^ 60
  | .reopen z _ _ j b _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ b.1.length < 2 ^ 60
  | .ack .. => True
/-- A group of another description is allowed if FairRoot holds: the description has a name of under 256 bytes, or a
string stands for it. The place of a corrupt party is always allowed. -/
def Coding.FairAbroad : Abroad G → Prop | .foreign z .. => C.FairRoot z | .corrupt _ => True
/-- The work of a seed at such a place fits the encoding: numbers fit two bytes, and secrets, boxes and tails have under
2^60 bytes. -/
def FairWork : Work G → Prop
  | .mend (.kem p) => p < 2 ^ 16
  | .mend (.coin i p _) => i < 2 ^ 16 ∧ p < 2 ^ 16
  | .shut j secret => j < 2 ^ 16 ∧ secret.length < 2 ^ 60
  | .unshut j b tail => j < 2 ^ 16 ∧ b.1.length < 2 ^ 60 ∧ tail.length < 2 ^ 60
/-- The moves of the inner game that the adversary may make: all but calls of typed oracles, names of 256 bytes or more,
and outside uses of a seed that do not fit their encoding. -/
def Coding.Fair : Call T → Prop
  | .ora _ => False | .name p => p.name.length < 256 | .away _ x => C.FairAway x
  | .other _ w x => C.FairAbroad w ∧ FairWork x | _ => True
/-- The adversary calls an oracle, or makes a move of the inner game whose fields fit their encoding. -/
inductive Ask (C : Coding T) | hash (z : Hash) | send (x : Call T) (ok : C.Fair x)
variable {C}
/-- An oracle call returns the answer of the oracle, and a move returns the reply of the inner game. -/
abbrev Ask.Reply : Ask C → Type | hash z => z.Ans C.L | send x _ => x.Reply
/-- The calls of the two oracles, as against moves. -/
def Ask.isOra : Ask C → Bool | hash _ => true | _ => false
/-- An adversary on bytes: given the honest identity keys, a program that calls the oracles, makes moves and hands in a
forgery. -/
abbrev Attacker (C : Coding T) := (Party G → Option G.W.identity.VK) → Prog (Ask C) Ask.Reply (Forgery G)
/-- The last step of an inner game, which judges the forgery on the final state. It fixes the notion of win. -/
abbrev Last (T : Signer G) := Forgery G → State T → Prog (Empty ⊕ Ora T) (Two Nothing Ora.Ans) Bool
variable (C) (whole : Bool)
/-- What the adversary gets of the stream o at the string y: all of it if whole holds, and else the bytes that honest code
reads there, then zeros. -/
def shown (y : Bytes) (o : B C.L) : B C.L := if whole then o else C.fill (C.sort y) (C.reading (stream o) (C.sort y)) 0
/-- How the game answers: a call by one call of the oracle, and a move by the inner game's answer, with each typed input
read through text. -/
def answer : (x : Ask C) → State T → Prog Hash (Hash.Ans C.L) (x.Reply × State T)
  | .hash (.o y), s => (fun o => (shown C whole y o, s)) <$> call (Hash.o y)
  | .hash (.a rho), s => (·, s) <$> call (Hash.a rho)
  | .send x _, s => (Repair.answer x s).via C.text
/-- The inner game on bytes, with the last step l. -/
def game (l : Last T) : Game (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) :=
  .on (Hash.law C.L) ((raise ((Repair.game T .weak).first ())).via C.text) (answer C whole) fun f s => (raise (l f s)).via C.text
/-- The layer from strings to typed inputs. It asks the typed input that a string stands for and writes the answer as
bytes. For whole streams it reads the other bytes from a private table. -/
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

/-- The 35 prefixes and rime/keygen/sub. -/
def tags : List String := heads ++ ["rime/keygen/sub"]
/-- The string begins with a padded prefix. -/
def Headed (y : Bytes) : Prop := ∃ s ∈ tags, y.take 64 = padded s
/-- The seed ρ equals the first 32 bytes of a padded prefix, so a public key with this ρ begins as a framed input does. -/
def Half (rho : Key) : Prop := ∃ s ∈ tags, rho.bytes = (padded s).take 32
/-- The recovery data that a call accepted. -/
def accepted : (x : Call T) → x.Reply → Option (RecoveryData G)
  | .recover _ r, b | .reload _ r _ _, b => if b.1 then some r else none
  | .publish _ r _, e => e.map fun _ => r
  | .take _ r _ _, b => b.1.map fun _ => r
  | _, _ => none
/-- The layer that forwards each call and keeps the first accepted recovery data with such a ρ. It hands these data in
with the forgery, if there are any. -/
def toRec (T : Signer G) : Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Call.Reply (T := T)) (Forgery G) where
  σ := Option (RecoveryData G)
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, none)
  host x s := .ask (.inl x) fun a => .ret (a, ((accepted x a).filter (Half ·.publicValues.rho)).elim s fun r => s.or (some r))
  last f s := pure { f with recoveryData := s.getD f.recoveryData }
/-- The forger of identity keys for the price of prefixes. It answers spare for each party. -/
def toEufOpen (T : Signer G) : Still.Keygen.ToEuf T :=
  { Still.Keygen.Shell.toEuf T with
    host := fun x s => match x with
      | .spare n o q => pure (s.1.spared True n o q, s)
      | x => Still.Keygen.Shell.serve x s }
/-- The price of reading FIPS 204's inputs and Rime's framed inputs from one function, for an adversary B of the inner
game with gains v, where n counts the calls of honest code. The first term pays for a 64-byte output that is one of
the 36 prefixes. The rest pays for an accepted key whose ρ begins as a prefix does: a collision of digests, an output
of H under dkg/rho that begins so, a forged signature of an identity key (one term euf for each honest party), or two
equal seeds. -/
def heading (B : Repair.Attacker T) (v : Gains) (n : ℕ) : ℝ :=
  let μ : ℝ := (G.n + M.devices) / 2 ^ 256
  max 0 (v.search 1 n (36 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (36 / 2 ^ 256))
    + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((toEufOpen T).run ((Moves.moves 0 T).run ((toRec T).run B))))
    + v.hideE 1 n μ + (G.n + M.devices) ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
end Rime.Estimates.Repair.Whole
