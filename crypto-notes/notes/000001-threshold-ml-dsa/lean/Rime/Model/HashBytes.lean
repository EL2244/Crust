import Rime.Proof.Encoding.One
import Rime.Proof.KeyGeneration.ShellSpec
/-! # Rime: SHAKE256 as one random function on byte strings

One random function from byte strings to L bytes stands for SHAKE256. H reads it at the heads, lengths and parts of
the specification, FIPS 204's calls read it at their own inputs, and each answer is read from the stream as the
specification reads it. The adversary may call the function at any string: if whole holds it gets all L bytes, and
otherwise the bytes of the model's answer at that string, then zeros. At pads, boxes, tr, μ and the commitment hash, and at root keys in the forms with pair
keys, these are more than the specification reads. ExpandA stays one random function of ρ,
and F, ML-DSA-87 and ML-KEM-1024 stay fixed functions, whose own hashes stay off this function. A request must decode:
a name has under 256 bytes, and in an outside use of a seed numbers fit 16 bits, a step has under 2^50 digests, strings have under 2^60 bytes, and a root is a
description or a Rooted string. -/
open Common.Hop Rime.Encoding
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Common Rime.Encoding
variable {G : Setting} {T : Signer G}

structure Coding (T : Signer G) where
  (w : Wire G) (input : T.P → Bytes) (sized : T.P → Prop) (read : Encoding.Stream → (x : T.P) → T.A x) (pack : (x : T.P) → T.A x → Bytes) (L : ℕ)
variable (C : Coding T)
def Coding.code : Ora T → Bytes | .h x => Encoding.input C.w x | .s x => C.input x | .f y => y | .a _ => []
def Coding.Own : Ora T → Prop
  | .h x => Sized x ∧ (Encoding.input C.w x).length < 2 ^ 64 | .s x => C.sized x ∧ (C.input x).length < 2 ^ 64 | _ => False
def Coding.reading (o : Encoding.Stream) : (z : Ora T) → z.Ans | .h x => Encoding.read o x | .s x => C.read o x | .f _ => o.cut 0 256 | .a _ => 0
def stream {n : ℕ} (o : B n) : Encoding.Stream := fun i => if h : i < n then o ⟨i, h⟩ else 0
def Coding.Rooted (y : Bytes) : Prop :=
  (y.take 64 = padded "rime/keygen/description" ∨ y.take 64 = padded "rime/keygen/sub") ∧ ¬ ∃ z, C.Own z ∧ C.code z = y
def Coding.sort (y : Bytes) : Ora T :=
  if h : ∃ z, C.Own z ∧ C.code z = y then h.choose else if C.Rooted y then .h (.other y) else .f y
def packName : (x : DrawName G) → x.Ans → Bytes | .role, a | .kem, a | .nonce, a | .sig, a | .m .., a => a.bytes
def packDeal : (x : Deal G) → x.Ans → Bytes | .opening _, a | .coin, a | .root, a | .seed _, a => a.bytes
def packPt : (x : Point G) → x.Ans → Bytes
  | .draw _ _ x, a => packName x a
  | .dealDraw _ x, a => packDeal x a
  | .pad _, a => flat (List.ofFn a)
  | .rootKey _, a | .rho .., a => a.1.bytes ++ a.2.bytes
  | .image .., a => a.1.bytes ++ (List.ofFn a.2).flatMap wide
  | .identity _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .description _, a | .other _, a | .run .., a | .entry _, a
  | .round .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .publicValues _, a | .mac .., a
  | .certify .., a | .id _, a | .piece .., a | .coin .., a | .dealDigest .., a => a.bytes
def Coding.packing : (z : Ora T) → z.Ans → Bytes | .h x, a => packPt x a | .s x, a => C.pack x a | .f _, a => B.bytes a | .a _, _ => []
def Coding.fill (z : Ora T) (a : z.Ans) (r : B C.L) : B C.L := fun i => (C.packing z a).getD i (r i)
def packOpen {ℓ : Line} {W : World ℓ.n} : (x : Open.Point ℓ W) → x.Ans → Bytes
  | .ns .., a => a.1.bytes ++ a.2.1.bytes ++ a.2.2.bytes | .cs .., a | .nonce .., a => a.1.bytes ++ a.2.bytes
  | .cm .., a => a.1.bytes ++ wraps a.2 | .floor .., a | .offer .., a | .handle _, a | .tau .., a | .ct .., a => a.bytes
def packMasked {ρ : Row} {W : World ρ.n} : (x : Masked.Point ρ W) → x.Ans → Bytes
  | .commit .., a => a.1.bytes ++ wraps a.2
  | .handle _, a | .token .., a | .nonce .., a | .coin .., a | .mask .., a | .session .., a | .challenges .., a => a.bytes
def codeOpen {ℓ : Line} {W : World ℓ.n} (w : Wire (Open.setting ℓ W)) : Coding (Open.signer ℓ W) :=
  ⟨w, inputOpen, fun _ => True, readOpen, packOpen, reach (Open.setting ℓ W) ℓ.K⟩
def codeMasked {ρ : Row} {W : World ρ.n} (w : Wire (Masked.setting ρ W)) : Coding (Masked.signer ρ W) :=
  ⟨w, inputMasked w.pre, SizedMasked, readMasked, packMasked, reach (Masked.setting ρ W) ρ.K⟩

inductive Hash | o (y : Bytes) | a (rho : Key)
abbrev Hash.Ans (L : ℕ) : Hash → Type | o _ => B L | a _ => Mat
def Hash.law (L : ℕ) : (z : Hash) → PMF (z.Ans L) | o _ => unif _ | a _ => unif _
def Coding.text : (z : Ora T) → Prog Hash (Hash.Ans C.L) z.Ans
  | .a rho => call (Hash.a rho)
  | z => (fun o => C.reading (stream o) z) <$> call (Hash.o (C.code z))
def short (s : Step) : Prop := s.1 < 2 ^ 16 ∧ s.2.1.length < 2 ^ 50 ∧ s.2.2.length < 2 ^ 60
def Coding.FairRoot : Root G → Prop | .inl p => p.name.length < 256 | .inr x => C.Rooted x
def Coding.FairAway : Away G → Prop
  | .run z _ => C.FairRoot z
  | .round V k j .. => k < 2 ^ 16 ∧ j < 2 ^ 16 ∧ match V with
    | .root z => C.FairRoot z | .near z s => C.FairRoot z ∧ short s | .far _ s s' => short s ∧ short s'
  | .certify z _ _ j secret tail _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ secret.length < 2 ^ 60 ∧ tail.length < 2 ^ 60
  | .reopen z _ _ j b _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ b.1.length < 2 ^ 60
  | .ack .. => True
def Coding.Fair : Call T → Prop | .ora _ => False | .name p => p.name.length < 256 | .away _ x => C.FairAway x | _ => True
inductive Ask (C : Coding T) | hash (z : Hash) | send (x : Call T) (ok : C.Fair x)
variable {C}
abbrev Ask.Reply : Ask C → Type | hash z => z.Ans C.L | send x _ => x.Reply
def Ask.isOra : Ask C → Bool | hash _ => true | _ => false
abbrev Attacker (C : Coding T) := (Party G → Option G.W.identity.VK) → Prog (Ask C) Ask.Reply (Forgery G)
abbrev Last (T : Signer G) := Forgery G → State T → Prog (Empty ⊕ Ora T) (Two Nothing Ora.Ans) Bool
variable (C) (whole : Bool)
def shown (y : Bytes) (o : B C.L) : B C.L := if whole then o else C.fill (C.sort y) (C.reading (stream o) (C.sort y)) 0
def answer : (x : Ask C) → State T → Prog Hash (Hash.Ans C.L) (x.Reply × State T)
  | .hash (.o y), s => (fun o => (shown C whole y o, s)) <$> call (Hash.o y)
  | .hash (.a rho), s => (·, s) <$> call (Hash.a rho)
  | .send x _, s => (Rime.answer x s).via C.text
def game (l : Last T) : Game (Party G → Option G.W.identity.VK) (Ask.Reply (C := C)) (Forgery G) :=
  .on (Hash.law C.L) ((raise ((Rime.game T .weak).first ())).via C.text) (answer C whole) fun f s => (raise (l f s)).via C.text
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

def tags : List String := heads ++ ["rime/keygen/sub"]
def Headed (y : Bytes) : Prop := ∃ s ∈ tags, y.take 64 = padded s
def Half (rho : Key) : Prop := ∃ s ∈ tags, rho.bytes = (padded s).take 32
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
def heading (B : Rime.Attacker T) (v : Gains) (n : ℕ) : ℝ :=
  let μ : ℝ := G.n / 2 ^ 256
  max 0 (v.search 1 n (72 / 2 ^ 512)) + (√(v.collide 1 n (1 / 2 ^ 512) + max 0 (v.search 1 n (72 / 2 ^ 256))
    + ∑ i, euf G.W.identity ((toSigner G.W.identity i).run ((Keygen.Shell.toEuf T).run ((toRec T).run B)))
    + v.hideE 1 n μ + G.n ^ 2 / (2 * 2 ^ 256)) + v.hideX 1 n μ) ^ 2
end Rime.Whole
