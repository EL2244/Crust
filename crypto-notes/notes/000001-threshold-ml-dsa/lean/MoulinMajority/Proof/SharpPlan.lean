import MoulinMajority.Proof.LinkPlan
noncomputable section
namespace MoulinMajority.Linking
open Classical Finset Function Shared.Games Moulin.Proof Common
open Common (Layer Game Nothing Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def tails (z : Bytes) : List Bytes := [z.rtake 1568, (z.rdrop 1571).rtake 1568]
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
def HideKemSharp : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G) (v : Gains) (N n : ℕ),
  (∀ y m, (k.K.enc y m).1.length = 1568) → (∀ pk, Fair [] (C pk)) →
  v.Bounds Sec.isOra C → Sends Sec.isOra C N → 2 ^ 7 * (N + 2) ≤ n →
  Near ((lvl k 1).chance C) ((lvl k 2).chance C) (max 0 (v.hideX 1 n (2 / 2 ^ 256)))
    (max 0 (v.hideE 1 n (2 / 2 ^ 256)) + 2 * n / 2 ^ 256 + (k.m * #{h | k.host h = h}) ^ 2 * k.K.clash)

def WireFair : Prop := ∀ (G : Setup) (k : Kit G) (α : Type) (last : α → State G → X Bool) (A : ByteAdversary G α), k.Ok →
  ∀ pk, Fair [] ((above k last).run A pk)

def Shut.Spread (s : HiddenStore G) : Prop := (s.cts.map (·.2)).Nodup
def lvlBy (k : Kit G) (L : ℕ) (fin : Bool → HiddenStore G × Log → Prop) : SecGame G :=
  .on (laws Cell.law Names.law) (begin k) (noted k (level k L)) fun b s => pure (decide (fin b s))
def Distinct : Prop := ∀ (G : Setup) (k : Kit G) (C : Caller G),
  (lvlBy k 1 fun _ s => ¬ Shut.Spread s.1).chance C ≤ (k.m * #{h | k.host h = h}) ^ 2 * k.K.clash
end MoulinMajority.Linking
