import Shared.Games.Gadget.SmGadget
import Shared.Gauss.Live.Fine
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.Runs.KeyAll
import MoulinMajority.Witness.Runs.Load3
import MoulinMajority.Witness.Runs.RestFitsShare
import MoulinMajority.Witness.Spec.NonzeroKey
open Common Shared.Gauss Moulin
noncomputable section
namespace MoulinMajority.Witness.Keyed
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def A₁ : Mat := fun i j k => if i.val = j.val ∧ k = 0 then 4186112 else 0
def s₁ : Pair := (fun i => if i.val = 768 then 1 else 0, fun i => if i.val = 1280 then 1 else 0)
def msg₁ : Bytes := [0, 0]
def x₁ : Pair := (fun _ => 30, fun _ => 30)
def ρ₁ : Pair := (fun _ => 3, fun _ => 1)
def μ₁ : Pair := (fun i => if i.val = 512 then 3 else 0, 0)

def KeyMade : Prop := ∀ (g : Oracles) (s : Pair), InRange s → bits Class.c32.row s = (true, true) →
  ∃ T δ r N κ wd key, KeyEarly T δ r N κ ∧ KeyLate g T δ r N κ wd 5 key ∧ Common.image (g (Box.Ora.a key.rho)) s = key.t ∧
    ∃ c : ℕ → Vals, c 0 = keyAndGram Class.c32.row s ∧ ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd)
      (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd j) = curve 1 c ((trio 1).point j)
structure BatchAt (key : KeyInfo) (T : Table (trio 1)) (δ : Row → ℕ → Pair) (N : ℕ) (κ : PrepResult (trio 1)) (x μ : Pair) : Prop where
  early : BatchEarly key T δ batchReplies N fun _ => κ
  long : 3 ≤ N
  told : ∃ u, κ.revealed 0 = some u ∧ ∀ k < 2816, u k = (flat x k : ℤ)
  lined : ∃ K : ℕ → OutputShares, (∀ j, ∀ n ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask],
      κ.out j (own' (tb key) T δ j) n = curve 1 (K · n) ((trio 1).point j)) ∧
    (∀ k, (K 0 (.cross 0) k).1 = 0) ∧ (∀ k, (K 0 .keyMask k).1 = 0) ∧
    (∀ k < 2816, K 0 (.nonce 0) k = (((flat x k : ℤ) : Fp), ((flat μ k : ℤ) : Fq))) ∧
    (K 0 (.noise 0) 0).1 = ((2 ^ 41 : ℕ) : Fp) ∧ ∀ j, (K 0 (.noise 0) (1 + j)).1 = hotOf 0 j
  fields : ∀ n, ∑ i ∈ (tb key).rounders, ((tb key).plan.roundingMessage (tb key) i (own' (tb key) T δ i) n).2 = 0
  share : ∀ i n, (tb key).plan.additiveShare (tb key) i (own' (tb key) T δ i) n = 0
def BatchMade : Prop := (∀ key : KeyInfo, key.committee = 0 → ∃ T δ N κ, BatchAt key T δ N κ x₁ μ₁) ∧
  ∀ (key : KeyInfo) (u : ℕ → Fp), (∀ k < 2816, u k = (flat x₁ k : ℤ)) →
    modq (rounded (tb key) u 0).1 = modq ρ₁.1 ∧ modq (rounded (tb key) u 0).2 = modq ρ₁.2
def KeyFacts : Prop := InRange s₁ ∧ Passes Class.c32.row s₁ ∧ bits Class.c32.row s₁ = (true, true) ∧ s₁.2 ≠ 0 ∧
  ∀ x : Pair, size x.1 ≤ 1000 → size x.2 ≤ 1000 →
    Admitted Class.c32.row (((logRatio Class.c32.row x s₁ Live.fineBall : ℤ) : Fp) + ((2 ^ 41 : ℕ) : Fp)) 0
def Verifies : Prop := ∃ g : Oracles, (∀ rho, g (Box.Ora.a rho) = A₁) ∧
    523776 < Common.size (centred (scale Live.fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq))) ∧ ∀ rho,
  let pk : PK := ⟨rho, A₁, high (Common.image A₁ s₁)⟩
  let wt : Digits := enc' 14 (Common.image A₁ (μ₁ + ρ₁))
  let p : Pick := ⟨least Class.c32.row A₁ wt 0, take 48 Live.fineOut, Live.fineBall⟩
  let z : Vec 5 Fq := modq (μ₁ + ρ₁).1 + Correct.offset p.k + scale p.c (modq s₁.1)
  Up.Table.pick g Class.c32.row A₁ (Up.Table.mu g pk msg₁) wt = some p ∧
    Correct.Accepted g pk msg₁ (Correct.assemble pk wt p z) ∧ (∀ m ≠ msg₁, Correct.Refused g pk m p.ct z) ∧
    ∀ l ≠ [], l.Sublist [modq μ₁.1, modq ρ₁.1, Correct.offset p.k, scale p.c (modq s₁.1)] → Correct.Refused g pk msg₁ p.ct (z - l.sum)
end MoulinMajority.Witness.Keyed
