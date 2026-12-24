import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.WitLive
import MoulinHelped.Witness.Runs.BatchNfKeep
import MoulinHelped.Witness.Runs.HandsKeys
import MoulinHelped.Witness.Runs.KeyAll
import MoulinHelped.Witness.Runs.SignsBPath
import MoulinHelped.Witness.Runs.SignsTop
import MoulinHelped.Witness.Runs.WaveAlg
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def KeyFits : Prop := ∀ {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
  {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo}, KeyEarly T δ r N κ →
  KeyLate g T δ r N κ wd M key →
  ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), PathN g Play.init xs (w', (sM, false)) ∧
    w'.runs.length = 3 ∧ (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧
    Stored (w', (sM, false)) 0 key ∧ (∀ j, (j, key) ∈ sM.reports) ∧ BatchBase (w', (sM, false)) key

def KeyAtTable : Prop := ∃ (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ)
  (κ : Party (trio 1) → PrepResult (trio 1)) (wd : Party (trio 1) → Vals) (M : ℕ) (key : KeyInfo),
  KeyEarly T δ r N κ ∧ KeyLate Chain.table T δ r N κ wd M key

def ReadyShown : Prop := ∀ {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
  {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo}, KeyEarly T δ r N κ →
  KeyLate g T δ r N κ wd M key → ∀ {T' : Table (trio 1)} {δ' : Row → ℕ → Pair} {N' : ℕ} {κ' : Party (trio 1) → PrepResult (trio 1)},
  BatchEarly key T' δ' batchReplies N' κ' →
  ∃ (z : Play (trio 1)) (d : Party (trio 1) → ℕ) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)), ReadyAt g key z d own p D₀ ∧ ∀ j, (p j).A = g (Ora.a key.rho) ∧ ∀ τ,
      (own j).2 (.nonce τ) = (κ' j).out j (own' (tb key) T' δ' j) (.nonce τ) ∧
      (own j).2 (.noise τ) = (κ' j).out j (own' (tb key) T' δ' j) (.noise τ) ∧
      (((κ' j).revealed τ).isSome → (p j).image τ ≠ none)

def Gated (o : Party (trio 1) → OutputShares) (τ : ℕ) : Prop := ∃ X C : ℕ → Vals,
  (∀ j, o j (.nonce τ) = curve 1 X ((trio 1).point j)) ∧ (∀ j, o j (.noise τ) = curve 1 C ((trio 1).point j)) ∧
  (C 0 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) ∧ ∀ j, (C 0 (1 + j)).1 = hotOf 0 j
def BatchCoins : Prop := ∀ key : KeyInfo, key.committee = 0 → ∃ (T' : Table (trio 1)) (δ' : Row → ℕ → Pair) (N' : ℕ)
  (κ' : Party (trio 1) → PrepResult (trio 1)), BatchEarly key T' δ' batchReplies N' κ' ∧ (∀ j, ((κ' j).revealed 0).isSome) ∧
  Gated (fun j => (κ' j).out j (own' (tb key) T' δ' j)) 0
def WaveGoes : Prop := ∀ (g : Oracles) (key : KeyInfo) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
  (D₀ : Transcript (trio 1)) (A : Mat) (m : Bytes), (∀ y, g (Ora.h y) = Chain.full) → D₀.task = tb key → (∀ j, (p j).A = A) →
  Gated (fun j => (own j).2) 0 → ∀ j, WaveGo g own p D₀ [0] m j

def KeyAtTwo : Prop := ∃ (g : Oracles) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)) (N : ℕ)
  (κ : Party (trio 2) → PrepResult (trio 2)) (wd : Party (trio 2) → Vals) (M : ℕ) (key : KeyInfo),
  KeyEarlyOn 0 T δ r N κ ∧ KeyLateOn g 0 T δ r N κ wd M key
end MoulinHelped.Witness
