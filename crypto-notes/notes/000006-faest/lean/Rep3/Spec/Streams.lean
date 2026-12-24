import Rep3.Spec.QuantumComposition
import Faest.Spec.PRP
/-!
# The length of the streams, and the factor `1 + η` in `ass:ctr`

Since a stream repeats no block, `advCtr` can be small only if the streams that `D'` reads are short. The sum of the squares of their
lengths determines which `η` suffices. The proofs are in `Rep3/EndToEnd/Streams.lean`.
-/
namespace Faest

/-- On every path, the weights of the queries add up to at most `n`. -/
def Prog.Spends {S : Sig} {α : Type} (w : S.Q → Nat) : Prog S α → Nat → Prop
  | .pure _, _ => True
  | .unif _ k, n => ∀ i, Spends w (k i) n
  | .query q k, n => w q ≤ n ∧ ∀ r, Spends w (k r) (n - w q)

/-- The same for the classical queries of a quantum program. -/
def QProg.Spends {S : Sig} {m d : Nat} {α : Type} (w : S.Q → Nat) : QProg S m d α → Nat → Prop
  | .pure _, _ => True
  | .unif _ k, n => ∀ i, Spends w (k i) n
  | .query q k, n => w q ≤ n ∧ ∀ r, Spends w (k r) (n - w q)
  | .measure _ k, n => ∀ r, Spends w (k r) n
  | .gate _ _ k, n | .qquery _ _ _ k, n => Spends w k n

namespace Rep3.E2E
open Prog hiding pure bind
open List (range)

/-- The number of blocks in `n` bits, and its square. -/
def blocks (n : Nat) : Nat := (n + 127) / 128
def squared (n : Nat) : Nat := blocks n ^ 2

/-- With weights 0 and 1 the budget counts queries, and a program that reads streams of the lengths `l` spends the sum of their weights. -/
def SpendsAddsUp : Prop :=
  (∀ (S : Sig) (α : Type) (p : S.Q → Bool) (A : Prog S α) n, A.Spends (fun q => if p q then 1 else 0) n ↔ A.AtMost p n) ∧
  (∀ (w : Nat → Nat) (l : List Nat) n, let A := mapList (fun k => (ask (S := Streams) k).bind fun _ => .pure ()) l
    (A.Spends w n ↔ (l.map w).sum ≤ n) ∧ ∀ m d, (QProg.ofProg A : QProg Streams m d _).Spends w n ↔ (l.map w).sum ≤ n) ∧
  [0, 1, 128, 129, 257].map blocks = [0, 1, 1, 2, 3] ∧ squared 257 = 9

/-- As `ctrStreams`, with a uniform permutation for each stream in the place of AES under a uniform key. -/
def permStreams (counter : Nat → BitVec 128) (n : Nat) : Prog Sig.empty (BitVec n) := do
  let s ← bits 128
  let r ← (mapList (ask (S := PrpSig)) ((range (blocks n)).map (s ^^^ counter ·))).simulate lazyPerm []
  pure (bvOfFn n fun k => (r.1.getD (k / 128) 0).getLsbD (k % 128))

def InjectiveBelow (n : Nat) (counter : Nat → BitVec 128) : Prop := ∀ i j, i < n → j < n → counter i = counter j → i = j

/-- An event is at most `1 / (1 - W / 2^128)` times as likely with distinct blocks as with independent ones, if the squares of the numbers
of blocks add up to at most `W`. -/
def DistinctBlocks : Prop := ∀ counter (D' : Prog Streams Bool) (W : Nat), InjectiveBelow (2 ^ 64) counter → D'.Spends squared W → W < 2 ^ 128 →
  (D'.lift (S := Streams) (permStreams counter)).prob ≤ 1 / (1 - W / 2 ^ 128) * (D'.lift (S := Streams) bits).prob

/-- The advantage in telling AES in counter mode from random permutations in counter mode. -/
def advPerm (counter : Nat → BitVec 128) (D' : Prog Streams Bool) : Rat :=
  max 0 ((D'.lift (S := Streams) (ctrStreams counter)).prob - (D'.lift (S := Streams) (permStreams counter)).prob)

def quantumAdvPerm {m d : Nat} (H : Query → BitVec m) (counter : Nat → BitVec 128) (D' : QProg Streams m d Bool) : Rat :=
  max 0 (quantumProb H (D'.lift (S := Streams) (ctrStreams counter)) - quantumProb H (D'.lift (S := Streams) (permStreams counter)))

/-- `η = 2^-11` absorbs the whole birthday term if the squares add up to at most `2^116`, or the blocks to at most `2^58`. -/
def SlackAbsorbs : Prop := ∀ counter (D' : Prog Streams Bool), InjectiveBelow (2 ^ 64) counter →
  D'.Spends squared (2 ^ 116) ∨ D'.Spends blocks (2 ^ 58) → advCtr counter (1 / 2 ^ 11) D' ≤ advPerm counter D'

/-- Read `n` blocks of one stream, and test whether they are distinct. -/
def allDistinct (n : Nat) : Prog Streams Bool :=
  .query (128 * n) fun σ => .pure (decide ((range n).map fun j => σ.extractLsb' (128 * j) 128).Nodup)

/-- A bound on the lengths is needed: with `2^65` blocks the factor is at least 2. Binary counters are injective that far. -/
def LongStreamsLose : Prop := InjectiveBelow (2 ^ 65) (BitVec.ofNat 128) ∧ ∀ counter, InjectiveBelow (2 ^ 65) counter →
  ((allDistinct (2 ^ 65)).lift (S := Streams) (permStreams counter)).prob = 1 ∧ ((allDistinct (2 ^ 65)).lift (S := Streams) bits).prob ≤ 1 / 2

/-- AES and the permutation are functions of `s ⊕ counter j`, so a counter that repeats gives equal blocks. -/
def RepeatedCounterShows : Prop := ∀ c : BitVec 128,
  ((allDistinct 2).lift (S := Streams) (ctrStreams fun _ => c)).prob = 0 ∧ ((allDistinct 2).lift (S := Streams) (permStreams fun _ => c)).prob = 0

end Rep3.E2E
end Faest
