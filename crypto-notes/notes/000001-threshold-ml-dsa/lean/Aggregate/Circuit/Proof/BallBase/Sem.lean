import Aggregate.Circuit.Statement.BallBase
import Aggregate.Circuit.Statement.Lanes
import Aggregate.Circuit.Statement.SampleInBall
open Aggregate.Circuit.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

def bval (f : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, if f i then 2 ^ i else 0

variable (L : SibLayout) (z : ℕ → W)

def sbyte (k : ℕ) : ℕ := bval (fun i => (z (L.xofW (1 + k / 8))).getLsbD (8 * (k % 8) + i)) 8

def nacc (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => nacc s k + if nacc s k < 49 ∧ s k ≤ 207 + nacc s k then 1 else 0

def accList (s : ℕ → ℕ) : List ℕ :=
  ((List.range 128).filter fun k => decide (nacc s k < 49 ∧ s k ≤ 207 + nacc s k)).map s

def jbyte (t : ℕ) : ℕ := bval (fun b => (z (L.jbW ((7 + t) / 8))).getLsbD (8 * ((7 + t) % 8) + b)) 8

def signBit (t : ℕ) : Bool := (z (L.xofW 0)).getLsbD t

def sibFold (h : ℕ → Bool) (js : List ℕ) : Fin 256 → ℤ :=
  (js.zipIdx).foldl (fun c p => swapIn (idx (207 + p.2)) (Fin.ofNat 256 p.1) (h p.2) c) 0

def FloydSound : Prop :=
  ∀ (L : SibLayout) (z : ℕ → W), (∀ x ∈ step4 L, x.Ok z) → (linCol L).eval z &&& low 49 = 0 →
    (linSp L).eval z &&& low 49 = 0 → (linSign L).eval z &&& low 49 = 0 →
    (∀ t < 49, jbyte L z t ≤ 207 + t) →
    outPairs L z = pairsOf (sibFold (signBit L z) ((List.range 49).map (jbyte L z)))

end Aggregate.Circuit.Rounds.Circ
