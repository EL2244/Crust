import Fips204.ReadsOn.Statement
/-! # The step where ML-DSA-87 reads the same hash

Some games on the library for ML-DSA-65 hold code of ML-DSA-87: a verifier of their own, or identity keys. Its SampleInBall needs 60 places, so more answers are short.
The step is the same, at the rate 2^-331. It covers code of both parameter sets on one hash, since an answer that is short at ML-DSA-65 is short at ML-DSA-87. -/
noncomputable section
namespace ReadsOn
open Common Common.Hop Fips204.LongBall
open Fips204 (Xof Bound ml87 stream)

/-- The answers on whose 256 bytes SampleInBall of ML-DSA-87 does not end. -/
def short87 : Set Out := {o | Fips204.sampleInBall ml87 ⟨fun _ => stream o, fun _ => stream o⟩ ⟨256, 0, 0, 0⟩ [] = none}
/-- The same place of H, with these answers as the short ones. -/
def HashAt.wide {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} (H : HashAt ν) : HashAt ν short87 := ⟨H.isH, H.read, H.uniform⟩
namespace Wide
/-- These answers have chance at most 2^-331, and they hold those that are short at ML-DSA-65. -/
def Seldom : Prop := (unif Out).toOuterMeasure short87 ≤ 1 / 2 ^ 331 ∧ short ⊆ short87
/-- At each bound from 256 bytes on, the standard's SampleInBall gives what it gives at 256, unless the answer is short. -/
def SameChallenge : Prop := ∀ (X : Xof) (b : Bound) ct, 256 ≤ b.ball → X.out ct ∉ short87 →
  ∃ c ∈ Fips204.sampleInBall ml87 X b ct, c ∈ Fips204.sampleInBall ml87 X { b with ball := 256 } ct
/-- `ReadsOn.Lifts` at this rate. -/
def Lifts : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (H : HashAt ν short87) p (n : ℕ), Law.Calls H.isH p n →
  Within H p ((Env.random ν).Pr p + n / 2 ^ 331) ∧
  ∀ p', Until H.short Eq p p' → |(Env.random ν).Pr p - (Env.random ν).Pr p'| ≤ n / 2 ^ 331
/-- `ReadsOn.LiftsGames` at this rate. -/
def LiftsGames : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) (H : HashAt Γ.ν short87) o (A : I → Prog Q R α) (v : Gains) (k n : ℕ),
  Γ.Profile o (fun _ => false) (fun _ => k) → v.Bounds o A → Γ.Own o (onSide H.isH) A n →
  WithinGames Γ H o A (Γ.chance A + max 0 (v.search k n (1 / 2 ^ 331)))
/-- The answers that count as short are those of H that are short at ML-DSA-87. Some answer is short there and not at ML-DSA-65. -/
def Marks : Prop := (∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (H : HashAt ν) z v, v ∈ H.wide.short z ↔ H.isH z ∧ H.read z v ∈ short87) ∧
  ∃ o ∈ short87, o ∉ short
end Wide
end ReadsOn
