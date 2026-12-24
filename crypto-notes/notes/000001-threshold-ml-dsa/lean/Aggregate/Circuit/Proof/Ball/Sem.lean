import Aggregate.Circuit.Proof.BallBase.Sem
import Aggregate.Circuit.Statement.Ball

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Ball8

open Aggregate.Circuit.Rounds.Circ

variable (L : SibLayout8) (z : ℕ → W)

def sbyte8 (k : ℕ) : ℕ := bval (fun i => (z (L.xofW (1 + k / 8))).getLsbD (8 * (k % 8) + i)) 8

def accList8 (s : ℕ → ℕ) : List ℕ :=
  ((List.range 256).filter fun k => decide (nacc s k < 49 ∧ s k ≤ 207 + nacc s k)).map s

def db8 (v q i : ℕ) : Bool := decide (i < 7) && (if v = 31 ∧ q = 7 then true else (z (L.dW v)).getLsbD (8 * q + i))

def dAfter8 (k : ℕ) : ℕ := bval (fun i => db8 L z (k / 8) (k % 8) i) 7

def CounterOk8 : Prop :=
  ∀ k < 256, dAfter8 L z k = if nacc (sbyte8 L z) (k + 1) < 49 then 48 - nacc (sbyte8 L z) (k + 1) else 127

def RouteOk8 : Prop := ∀ t < 49, jbyte L.proj z t = (accList8 (sbyte8 L z)).getD t 0

def CounterSound8 : Prop :=
  ∀ (L : SibLayout8) (z : ℕ → W), (∀ x ∈ step1 L, x.Ok z) → CounterOk8 L z ∧ nacc (sbyte8 L z) 256 = 49

def RouteSound8 : Prop :=
  ∀ (L : SibLayout8) (z : ℕ → W), (∀ x ∈ step2 L, x.Ok z) → (∀ x ∈ step3 L, x.Ok z) → CounterOk8 L z →
    nacc (sbyte8 L z) 256 = 49 → RouteOk8 L z

theorem proj_jbW (i : ℕ) : L.proj.jbW i = L.jbW i := rfl

end Aggregate.Circuit.Rounds.Circ.Ball8
