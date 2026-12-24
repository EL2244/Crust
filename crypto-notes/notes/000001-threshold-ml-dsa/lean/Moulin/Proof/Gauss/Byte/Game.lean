import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Moulin.Proof.Gauss.Copy.OneBase
import Moulin.Proof.Gauss.Copy.OneSpec
noncomputable section
namespace Shared.Gauss.Whole
open Classical Finset Function Common Shared.Gauss.Copy
variable {G : Setting} {T : Signer G}

structure Coding (T : Signer G) where
  (w : Wire G) (input : T.P → Bytes) (sized : T.P → Prop) (read : Copy.Stream → (x : T.P) → T.A x) (pack : (x : T.P) → T.A x → Bytes) (L : ℕ)
variable (C : Coding T)
def Coding.code : Ora T → Bytes | .h x => Copy.input C.w x | .s x => C.input x | .f y => y | .a _ => []
def Coding.Own : Ora T → Prop
  | .h x => Sized x ∧ (Copy.input C.w x).length < 2 ^ 64 | .s x => C.sized x ∧ (C.input x).length < 2 ^ 64 | _ => False
def Coding.Rooted (y : Bytes) : Prop :=
  (y.take 64 = padded "keysetup/1/params" ∨ y.take 64 = padded "keysetup/1/sub") ∧ ¬ ∃ z, C.Own z ∧ C.code z = y
def Coding.sort (y : Bytes) : Ora T :=
  if h : ∃ z, C.Own z ∧ C.code z = y then h.choose else if C.Rooted y then .h (.other y) else .f y
def packName : (x : Name G) → x.Ans → Bytes | .role, a | .kem, a | .nonce, a | .sig, a | .m .., a => a.bytes
def packDeal : (x : Deal G) → x.Ans → Bytes | .si _, a | .coin, a | .root, a | .seed _, a => a.bytes
def packPt : (x : Pt G) → x.Ans → Bytes
  | .draw _ _ x, a => packName x a
  | .deal _ x, a => packDeal x a
  | .pad _, a => flat (List.ofFn a)
  | .rootKey _, a | .rho .., a => a.1.bytes ++ a.2.bytes
  | .image .., a => a.1.bytes ++ (List.ofFn a.2).flatMap wide
  | .host _, a | .pieceKey .., a | .pairKey _, a | .box .., a | .params _, a | .other _, a | .run .., a | .entry _, a
  | .flight .., a | .view .., a | .pair .., a | .tag .., a | .give _, a | .group .., a | .pub _, a | .mac .., a
  | .sealed .., a | .id _, a | .piece .., a | .coin .., a | .dealt .., a => a.bytes
def Coding.packing : (z : Ora T) → z.Ans → Bytes | .h x, a => packPt x a | .s x, a => C.pack x a | .f _, a => B.bytes a | .a _, _ => []
def Coding.fill (z : Ora T) (a : z.Ans) (r : B C.L) : B C.L := fun i => (C.packing z a).getD i (r i)

inductive Hash | o (y : Bytes) | a (rho : Key)
abbrev Hash.Ans (L : ℕ) : Hash → Type | o _ => B L | a _ => Mat
def short (s : Step) : Prop := s.1 < 2 ^ 16 ∧ s.2.1.length < 2 ^ 50 ∧ s.2.2.length < 2 ^ 60
def Coding.FairRoot : Root G → Prop | .inl p => p.label.length < 256 | .inr x => C.Rooted x
def Coding.FairAway : Away G → Prop
  | .run z _ => C.FairRoot z
  | .flight V k j .. => k < 2 ^ 16 ∧ j < 2 ^ 16 ∧ match V with
    | .root z => C.FairRoot z | .near z s => C.FairRoot z ∧ short s | .far _ s s' => short s ∧ short s'
  | .close z _ _ j secret tail _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ secret.length < 2 ^ 60 ∧ tail.length < 2 ^ 60
  | .reopen z _ _ j b _ => C.FairRoot z ∧ j < 2 ^ 16 ∧ b.1.length < 2 ^ 60
  | .ack .. => True
def Coding.Fair : Call T → Prop | .ora _ => False | .name p => p.label.length < 256 | .away _ x => C.FairAway x | _ => True
inductive Ask (C : Coding T) | hash (z : Hash) | send (x : Call T) (ok : C.Fair x)
variable {C}
abbrev Ask.Reply : Ask C → Type | hash z => z.Ans C.L | send x _ => x.Reply
def Ask.isOra : Ask C → Bool | hash _ => true | _ => false

end Shared.Gauss.Whole
