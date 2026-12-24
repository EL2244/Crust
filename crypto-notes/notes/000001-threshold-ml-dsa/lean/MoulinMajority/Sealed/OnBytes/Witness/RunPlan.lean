import MoulinMajority.Sealed.OnBytes.WitnessRun
import MoulinMajority.Witness.SigningOnBytes.Wave
import Common.Hops.Proof.Eval
/-! # The run on bytes: what the tables and the formats give -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros handOf listOf)
open MoulinMajority.ByteMove.Run.Sign (wf)
open MoulinMajority.Witness (tb)
open Shared.Games Moulin.Proof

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
/-- Some table gives these values and answers each hash with 0, and so does each table that is alike. -/
def Tabled : Prop := ∀ (N : Setting Tri Unit) (h : Oracles) (T : Table Tri), N.home = 0 → N.Apart → ∃ o : (z : Octet Tri) → Octet.Ans Tri z,
  ∀ o', Alike o o' → (∀ z, o' (.inl z) = h z) ∧ (∀ y, o' (.inr (.inl (.hash y))) = (0 : Dig)) ∧ Quiet (fun z => eval o' (N.oracle z)) h T
/-- What a tag covers is bytes. -/
def Spelt (x : Tagged) : Prop := ∃ a b : Bytes, x = .inl (a, b) ∧ a.length < 2 ^ 64 ∧ b.length < 2 ^ 64
/-- The fields of round n + 1 of the batch. -/
abbrev rd (key : KeyInfo) (n : ℕ) : List (Field Tri) := ByteMove.Run.at' (tb key) n
def ν : Sit → Bytes := fun _ => zeros 64
def ct : Sit → Sit → Bytes := fun _ _ => []
/-- The run f stands at round n + 1 of the phase on attempt 0. -/
def Phased (key : KeyInfo) (f : Face Tri) (n : ℕ) : Prop := f.task = tb key ∧ f.depth = n ∧ n < f.past.length ∧ (f.past.getD n {}).request.1 = [0] ∧
  (∀ j, (linkOf f j).fields = wf (tb key) n) ∧ f.spread = decide (n = 1)
/-- The formats read the replies of the run. -/
structure Reads (N : Setting Tri Unit) (key : KeyInfo) : Prop where
  frame : ∀ n b j, n < 19 → unframe (framed (tb key) (rd key n) b j) = (commonOf (tb key) (rd key n) b ν, privateOf (tb key) (rd key n) b ct j)
  frame' : ∀ n b j, n < 5 → unframe (framed (tb key) (wf (tb key) n) b j) = (commonOf (tb key) (wf (tb key) n) b ν, privateOf (tb key) (wf (tb key) n) b ct j)
  first : ∀ b j, N.wire.nonces (tb key) (commonOf (tb key) (rd key 0) b ν) = some 0 ∧ privateOf (tb key) (rd key 0) b ct j = []
  common : ∀ n b rid, 1 ≤ n → n < 19 → ∃ r, N.wire.common (tb key) n rid 0 (commonOf (tb key) (rd key n) b ν) = some r ∧
    ByteMove.Run.Fits (tb key) (rd key n) b r ∧ r.request.1 = []
  own : ∀ n (b : Sit → Message Tri) j, 1 ≤ n → n < 19 →
    N.wire.own (tb key) n j ((b j).entry j) (privateOf (tb key) (rd key n) b ct j) = some (handOf (tb key) (rd key n) b j, 0)
  said : ∀ (f : Face Tri) n b i j, f.task = tb key → f.past.length = n → (∀ r ∈ f.past, r.request.1 = []) → 1 ≤ n → n < 19 →
    ((rd key n).find? Linking.Field.Tags).isSome → i ≠ j →
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) (rd key n) b j false i else listOf (tb key) (rd key n) b i))
  entries : ∀ f n (b : Sit → Message Tri) j, Phased key f n → n < 5 →
    let x := if n = 1 then handOf (tb key) (wf (tb key) n) b j false else listOf (tb key) (wf (tb key) n) b
    N.wire.entries f j ((b j).entry j) (commonOf (tb key) (wf (tb key) n) b ν) (privateOf (tb key) (wf (tb key) n) b ct j) = some (x, 0) ∧
    (2 ≤ n → N.wire.unlisted f.task f.depth (N.wire.listed f x) = x) ∧ (n ≤ 1 → listOf (tb key) (wf (tb key) n) b = 0) ∧
    ∀ i ≠ j, Spelt (N.wire.said f i (x i))
  second : ∀ f (b : Message Tri) j tags, Phased key f 1 → unpack [(true, 1536)] (N.wire.clear f j b tags) = cut (0, 1536) b.toCoordinator
  sixth : ∀ f (b : Message Tri) j tags, Phased key f 5 → N.wire.clear f j b tags = pack [(true, 1280)] b.toCoordinator
def Formats : Prop := ∀ (N : Setting Tri Unit) (key : KeyInfo), key.committee = 0 → Reads N key
end MoulinMajority.Sealed.OnBytes.Run
