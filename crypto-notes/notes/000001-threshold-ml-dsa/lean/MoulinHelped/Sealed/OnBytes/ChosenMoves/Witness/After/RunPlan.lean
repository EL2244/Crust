import MoulinHelped.Sealed.OnBytes.Witness.RunBase
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixPlan
import Common.Hops.Proof.Eval
/-! # The run on bytes: what the tables and the formats give -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf sumOf)
open Shared.Games Moulin.Proof

/-- The inner reply to party j for the messages b of a round with the fields F. Nonces, salts and tags are 0. -/
def framed (t : Task Tri) (F : List (Field Tri)) (b : Sit → Message Tri) (j : Sit) : Bytes := let c := commonOf t F b fun _ => zeros 64
  le 4 c.length ++ c ++ privateOf t F b (fun _ _ => []) j
/-- Party j in round n + 1 of four, on one attempt that has a challenge. -/
def phaseAt (t : Task Tri) (n : ℕ) (j : Sit) : Link Tri := { linkAt t 0 j with n := n, attempts := 1, live := 1, fast := true }
/-- The pads from the first new party to the two others are 1 at the first place modulo P. All other pads are 0. -/
def lane (p : Sit × Sit) : Lane := fun n => if p.1.val = 3 ∧ 3 < p.2.val ∧ n.val = 0 then (1, 0) else 0
/-- What a tag covers is bytes. -/
def Spelt (x : Tagged) : Prop := ∃ a b : Bytes, x = .inl (a, b) ∧ a.length < 2 ^ 64 ∧ b.length < 2 ^ 64
/-- The fields of round n + 1 of the batch, and of the phase. -/
abbrev rd (key : KeyInfo) (n : ℕ) : List (Field Tri) := ByteMove.Six.at' (tb key) n
abbrev bf (key : KeyInfo) (n : ℕ) : List (Field Tri) := (fastRounds (tb key) 1 1).getD n []
def ν : Sit → Bytes := fun _ => zeros 64
def ct : Sit → Sit → Bytes := fun _ _ => []
/-- The numbers of values in round n + 1 of the phase. -/
def wide (n : ℕ) : ℕ × ℕ := [(0, 1536), (1, 8), (4, 24), (1280, 0)].getD n 0
/-- The run f stands at round n + 1 of four on attempt 0. -/
def Phased (key : KeyInfo) (f : Face Tri) (n : ℕ) : Prop := ∀ j, (linkOf f j).task = tb key ∧ (linkOf f j).fields = bf key n
/-- The formats read the replies of the run. -/
structure Reads (N : Setting Tri Unit) (key : KeyInfo) : Prop where
  frame : ∀ n b, ∀ j ∈ S1, n < 19 → unframe (framed (tb key) (rd key n) b j) = (commonOf (tb key) (rd key n) b ν, privateOf (tb key) (rd key n) b ct j)
  frame' : ∀ n b, ∀ j ∈ S1, n < 3 → unframe (framed (tb key) (bf key n) b j) = (commonOf (tb key) (bf key n) b ν, privateOf (tb key) (bf key n) b ct j)
  first : ∀ b, ∀ j ∈ S1, N.wire.nonces (tb key) (commonOf (tb key) (rd key 0) b ν) = some 0 ∧ privateOf (tb key) (rd key 0) b ct j = []
  common : ∀ n b rid, 1 ≤ n → n < 19 → ∃ r, N.wire.common (tb key) n rid 0 (commonOf (tb key) (rd key n) b ν) = some r ∧
    ByteMove.Six.Fits (tb key) (rd key n) b r ∧ r.request.1 = []
  own : ∀ n (b : Sit → Message Tri), ∀ j ∈ S1, 1 ≤ n → n < 19 →
    N.wire.own (tb key) n j ((b j).entry j) (privateOf (tb key) (rd key n) b ct j) = some (handOf (tb key) (rd key n) b j, 0)
  said : ∀ (f : Face Tri) n b, ∀ i ∈ S1, ∀ j ∈ S1, f.task = tb key → f.past.length = n → (∀ r ∈ f.past, r.request.1 = []) → 1 ≤ n → n < 19 →
    ((rd key n).find? Linking.Field.Tags).isSome → i ≠ j →
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) (rd key n) b j false i else listOf (tb key) (rd key n) b i))
  sum : ∀ f n (b : Sit → Message Tri), ∀ j ∈ S1, Phased key f n → n < 3 →
    N.wire.sum f j (commonOf (tb key) (bf key n) b ν) (privateOf (tb key) (bf key n) b ct j) = some (cut (wide n) (∑ i ∈ (tb key).signers, (b i).sum))
  clear : ∀ f n (b : Message Tri) j, Phased key f n → n < 4 → N.wire.clear f j b 0 = body (phaseAt (tb key) n j) b [] 0
  first' : ∀ (b : Message Tri) j, j ∈ (tb key).signers → body (phaseAt (tb key) 0 j) b [] 0 = pack [(true, 1536)] b.sum
  fourth : ∀ (b : Message Tri) j, j ∈ (tb key).signers → body (phaseAt (tb key) 3 j) b [] 0 = pack [(false, 1280)] b.sum
  small : ∀ n b j, (framed (tb key) (rd key n) b j).length < 2 ^ 59
  small' : ∀ n b j, (framed (tb key) (bf key n) b j).length < 2 ^ 59
def Formats : Prop := ∀ (N : Setting Tri Unit) (key : KeyInfo), key.committee = 1 → Reads N key
end MoulinHelped.Sealed.OnBytes.RunSix
