import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlan
/-! # The step for ML-KEM, and callers whose inputs hold their ciphertexts -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Sec.fair (l : List (Bytes × ℕ)) : SecretCall G → Prop
  | .pair _ ct n x y => ct ∈ tails (encode y) ∧ ∃ c, (c, n) ∈ l ∧ c ∈ tails (encode x)
  | .outside _ ct y => ct ∈ tails (encode y)
  | _ => True
def Sec.got (l : List (Bytes × ℕ)) : (x : SecretCall G) → x.Reply → List (Bytes × ℕ) | .enc _, r => r.toList ++ l | _, _ => l
def Sec.sized : (x : SecretCall G) → x.Reply → Prop | .enc _, r => ∀ y ∈ r, y.1.length = 1568 | _, _ => True
def Fair : List (Bytes × ℕ) → Prog (SecretCall G) SecretCall.Reply β → Prop
  | _, .ret _ => True
  | l, .draw p k => ∀ b ∈ p.support, Fair l (k b)
  | l, .ask x k => Sec.fair l x ∧ ∀ r, Sec.sized x r → Fair (Sec.got l x r) (k r)
def WireFair : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → Stand G → X Bool) (A : ByteAdversary G α), k.Ok →
  ∀ pk, Fair [] ((above k last).run A pk)

def Rg.fair (l : List (Bytes × ℕ)) : RingCall G → Prop
  | .enc _ _ c => c = none | .mine n y => ∃ c, (c, n) ∈ l ∧ c ∈ tails y | .theirs _ ct y => ct ∈ tails y | _ => True
def Rg.got (l : List (Bytes × ℕ)) : (x : RingCall G) → x.Reply → List (Bytes × ℕ) | .enc .., r => r.toList ++ l | _, _ => l
def Rg.sized : (x : RingCall G) → x.Reply → Prop | .enc .., r => ∀ y ∈ r, y.1.length = 1568 | _, _ => True
def RingFair : List (Bytes × ℕ) → Prog (RingCall G) RingCall.Reply β → Prop
  | _, .ret _ => True
  | l, .draw p k => ∀ b ∈ p.support, RingFair l (k b)
  | l, .ask x k => Rg.fair l x ∧ ∀ r, Rg.sized x r → RingFair (Rg.got l x r) (k r)
/-- The calls that read a point. -/
def Rg.reads : RingCall G → Bool | .ask .. | .mine .. | .theirs .. => true | _ => false
/-- The safe keeps a caller fair, and makes one read for a public call and two for any other call. -/
def SafeFair : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G),
  ((∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, Fair [] (C pk)) → ∀ pk, RingFair [] ((safe k false).run C pk)) ∧
  ∀ q N, (∀ pk, Law.Calls Sec.isOra (C pk) q) → Sends Sec.isOra C N → ∀ pk, Law.Calls Rg.reads ((safe k false).run C pk) (q + 2 * N)
/-- The step for ML-KEM, for a classical caller with c reads. -/
def Ringed : Prop := ∀ (G : Setup) (k : Kit G) (B : RingCaller G) (c : ℕ), (∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, RingFair [] (B pk)) →
  (∀ pk, Law.Calls Rg.reads (B pk) c) → (ring k false).chance B ≤ (ring k true).chance B + placeTerms k +
    ∑ p ∈ k.pairs, (ManyKeys.cca k.K Unit k.r ((toKem k p).run B) + 4 * c / 2 ^ 256)
end MoulinHelped.Adaptive.OnBytes.Linking
