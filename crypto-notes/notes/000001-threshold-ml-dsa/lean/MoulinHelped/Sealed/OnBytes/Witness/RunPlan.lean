import MoulinHelped.Sealed.OnBytes.WitnessRun
import Common.Hops.Proof.Eval
/-! # The run on bytes: what the tables and the formats give -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf sumOf)
open Shared.Games Moulin.Proof

/-- The pad of the two signers is 1 at the first place modulo P, and that of the first signer and the helper at place 2,021. All else is 0. -/
def lane (p : Sit × Sit) : Lane := fun n => if p.1.val = 0 ∧ (p.2.val = 1 ∧ n.val = 0 ∨ p.2.val = 2 ∧ n.val = 2021) then (1, 0) else 0
/-- The values at the points of the process. -/
structure Quiet (g : (z : Oracle Tri) → Oracle.Ans Tri z) (h : Oracles) (T : Table Tri) : Prop where
  ora : ∀ z, g (.inl z) = h z
  hash : ∀ x, g (.inr (.hash x)) = (0 : Dig)
  nonce : ∀ d i p, p < 2 ^ 64 → g (.inr (.nonce d i p)) = (0 : Dig)
  mark : ∀ k l a b v, g (.inr (.keyed k (.mark l a b v))) = (0 : Mark)
  echo : ∀ k a b v (x y : Bytes), x.length < 2 ^ 64 → y.length < 2 ^ 64 → g (.inr (.keyed k (.echo a b v (.inl (x, y))))) = (0 : Sessions.Mac)
  audit : ∀ r w, g (.inr (.audit r w)) = (0 : Stream)
  cover : ∀ l s v i, g (.inr (.cover l s v i)) = (0 : Stream)
  streams : ∀ k a b, g (.inr (.streams k a b)) = T a b
  dither : ∀ x y z i c, ditherAt i (g (.inr (.dither x y z i c))) = 0
  markHash : ∀ v a b y, g (.inr (.markHash v a b y)) = (0 : Dig)
  pad : ∀ k v p, g (.inr (.keyed k (.pad v p))) = lane p
/-- Some table gives these values and answers each hash with 0, and so does each table that is alike. -/
def Tabled : Prop := ∀ (N : Setting Tri Unit) (h : Oracles) (T : Table Tri), N.home = 0 → N.Apart → ∃ o : (z : Octet Tri) → Octet.Ans Tri z,
  ∀ o', Alike o o' → (∀ z, o' (.inl z) = h z) ∧ (∀ y, o' (.inr (.inl (.hash y))) = (0 : Dig)) ∧ Quiet (fun z => eval o' (N.oracle z)) h T
/-- What a tag covers is bytes. -/
def Spelt (x : Tagged) : Prop := ∃ a b : Bytes, x = .inl (a, b) ∧ a.length < 2 ^ 64 ∧ b.length < 2 ^ 64
/-- The fields of round n + 1 of the batch, and of the phase. -/
abbrev rd (key : KeyInfo) (n : ℕ) : List (Field Tri) := ByteMove.Two.at' (tb key) n
abbrev bf (key : KeyInfo) (n : ℕ) : List (Field Tri) := (fastRounds (tb key) 1 1).getD n []
def ν : Sit → Bytes := fun _ => zeros 64
def ct : Sit → Sit → Bytes := fun _ _ => []
/-- The numbers of values in round n + 1 of the phase. -/
def wide (n : ℕ) : ℕ × ℕ := [(0, 1536), (1, 8), (4, 16), (1280, 0)].getD n 0
/-- The run f stands at round n + 1 of four on attempt 0. -/
def Phased (key : KeyInfo) (f : Face Tri) (n : ℕ) : Prop := ∀ j, (linkOf f j).task = tb key ∧ (linkOf f j).fields = bf key n
/-- The formats read the replies of the run. -/
structure Reads (N : Setting Tri Unit) (key : KeyInfo) : Prop where
  frame : ∀ n b j, n < 19 → unframe (framed (tb key) (rd key n) b j) = (commonOf (tb key) (rd key n) b ν, privateOf (tb key) (rd key n) b ct j)
  frame' : ∀ n b j, n < 3 → unframe (framed (tb key) (bf key n) b j) = (commonOf (tb key) (bf key n) b ν, privateOf (tb key) (bf key n) b ct j)
  first : ∀ b j, N.wire.nonces (tb key) (commonOf (tb key) (rd key 0) b ν) = some 0 ∧ privateOf (tb key) (rd key 0) b ct j = []
  common : ∀ n b rid, 1 ≤ n → n < 19 → ∃ r, N.wire.common (tb key) n rid 0 (commonOf (tb key) (rd key n) b ν) = some r ∧
    ByteMove.Two.Fits (tb key) (rd key n) b r ∧ r.request.1 = []
  own : ∀ n (b : Sit → Message Tri) j, 1 ≤ n → n < 19 →
    N.wire.own (tb key) n j ((b j).entry j) (privateOf (tb key) (rd key n) b ct j) = some (handOf (tb key) (rd key n) b j, 0)
  said : ∀ (f : Face Tri) n b i j, f.task = tb key → f.past.length = n → (∀ r ∈ f.past, r.request.1 = []) → 1 ≤ n → n < 19 →
    ((rd key n).find? Linking.Field.Tags).isSome → i ≠ j →
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) (rd key n) b j false i else listOf (tb key) (rd key n) b i))
  sum : ∀ f n (b : Sit → Message Tri) j, Phased key f n → n < 3 →
    N.wire.sum f j (commonOf (tb key) (bf key n) b ν) (privateOf (tb key) (bf key n) b ct j) = some (cut (wide n) (∑ i ∈ (tb key).signers, (b i).sum))
  clear : ∀ f n (b : Message Tri) j, Phased key f n → n < 4 → N.wire.clear f j b 0 = body (phaseAt (tb key) n j) b [] 0
  first' : ∀ (b : Message Tri) j, j ∈ (tb key).signers → body (phaseAt (tb key) 0 j) b [] 0 = pack [(true, 1536)] b.sum
  fourth : ∀ (b : Message Tri) j, j ∈ (tb key).signers → body (phaseAt (tb key) 3 j) b [] 0 = pack [(false, 1280)] b.sum
  deposit : ∀ (past : List (Broadcast Tri)) j (b : Message Tri), past.length = 18 →
    List.ofFn (N.wire.code (tb key) j past (b, fun _ => none, 0)) = if j ∈ (tb key).signers then [] else pack termForm b.sum
def Formats : Prop := ∀ (N : Setting Tri Unit) (key : KeyInfo), key.committee = 0 → Reads N key
end MoulinHelped.Sealed.OnBytes.Run
