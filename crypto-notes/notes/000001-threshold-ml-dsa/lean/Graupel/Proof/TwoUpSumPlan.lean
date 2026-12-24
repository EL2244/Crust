import Graupel.Proof.TwoFloodHopSpec
import Graupel.Proof.TwoSignPlan
import Graupel.Proof.UpSumPlan
import Graupel.Statement.Reductions.PhaseShares
namespace Graupel.Proof.Two.Up
export Graupel (EqModOne Party ZQ)
export Graupel.Proof.Up (modulus)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Up.Sums
export Graupel.Proof.Up.Sums (armed inputs plainLock plainX plainZ)
end Graupel.Proof.Two.Up.Sums
noncomputable section
namespace Graupel.Proof.Two.Up.Sums
open Classical Finset Function Common
open Real (exp exp_pos rpow_le_rpow)
open Graupel (Key)
open Common (Game Layer Nothing)
open Graupel.Proof.Sign (Caps Top Output raised)
open Graupel (Streams)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} (S : Setup E)

def Fit (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : Party → Fin n → ZQ) (r : Fin n → ℝ) : Prop :=
  ∃ e : Fin n → ℝ, ∑ i, (modulus k * e i) ^ 2 ≤ (SmudgeStep.cap S.n k) ∧ ∀ i, EqModOne (∑ j ∈ P, v j i) (r i + e i)
def Centred (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : Party → Fin n → ZQ) (r c : Fin n → ℝ) : Prop :=
  ∑ i, (∑ a, (inputs S P k v i a).1.1 - c i) ^ 2 ≤ (SmudgeStep.cap S.n k) ∧ ∀ i, ∃ z : ℤ,
    c i = modulus k * r i - ∑ j ∈ P ∩ S.bad, modulus k * ((v j i).val / realQ) + modulus k * z
def ask (P : Finset Party) (k : SmudgeStep) {n : ℕ} (v : Party → Fin n → ZQ) (r : Fin n → ℝ) : SumRequest tableSampler :=
  ⟨k, n, _, inputs S P k v, if h : ∃ c, Centred S P k v r c then h.choose else 0⟩

def Fitted : Prop := ∀ (E : Sign.Engine) (S : Setup E) κ a P, S.Fits → S.Exact κ → S.Takes P → let sh := S.share (S.whole κ) a
  (∀ α k, S.passes (S.eval κ.table α) → Fit S P .nonce (S.ofX P sh (S.eval κ.table α) k) (plainX κ α k) ∧ ∀ c, GoodChallenge c → ∀ j,
    let ct := S.ctL j κ.table (S.eval κ.table α) k c; let o := armed κ α k c
    Fit S P .value (S.ofL P sh ct) (fun _ => o.v.val / P4) ∧ ∀ m l',
      Fit S P .lock (S.ofLock P sh m (S.switched j κ.table (S.ctD ct l') (S.ctB j κ.table (S.eval κ.table α) k (rangeOf l'))))
        (plainLock κ o m l')) ∧
  ∀ c, GoodChallenge c → Fit S P .response (S.ofZ P sh (S.ctZ κ.table c)) (plainZ κ c)

end Graupel.Proof.Two.Up.Sums
