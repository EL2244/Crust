import Sylvanite.Spec.Code.Pw.LimitBlindApi
import Sylvanite.Proof.Impl.Pw.LimitBlindPlays
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Proof.Impl.Pw.Clip
/-! The games against a malicious service on limit.rs and the core's API, and the claims as bounds on that code. -/
open ENNReal
namespace Sylvanite.Impl.Pw.LimitBlind
open Sylvanite.Pw Final Final.Model Code Harden
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {L : Type} {J : sylvanite_pw.limit.Ledger L} (S : LedgerSpec J)
  (rate : sylvanite_pw.quota.Rate) (zero : L) (u t₀ t₁ : ℕ)

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞)

variable {zero} (hz : S.view zero = fun _ => 0)
include hz

theorem oblivious_limited_code (b) : X.Behind N (onBlind X J rate zero u t₀ t₁ none b) (oblivious X.shapes b)
    (blindFront (rateV rate) u t₀ t₁) :=
  X.behind N (oblivious_linear _ b)
    (fun O => ⟨_, @oblivious_follows O (X.hs O) _ _ _ _ _ _ (X.spec O) _ S rate _ hz u t₀ t₁ b⟩)
    fun _ _ => by constructor <;> simp only [onBlind, LimitPlay.blind, HardenPlay.oblivious]

theorem unveiled_limited_code {d : Bytes} (hd : d.length = 32) (b) :
    X.Behind N (onBlind X J rate zero u t₀ t₁ (some d) b) (unveiled X.shapes d b) (blindFront (rateV rate) u t₀ t₁) :=
  X.behind N (Obl.unveiled_linear _ d b)
    (fun O => ⟨_, @unveiled_follows O (X.hs O) _ _ _ _ _ _ (X.spec O) _ S rate _ hz u t₀ t₁ b _ hd⟩)
    fun _ _ => by constructor <;> simp only [onBlind, LimitPlay.blind, HardenPlay.oblivious]

variable {rate u t₀ t₁ o work δ}
theorem onCode (c : Blinded (rateV rate) u t₀ t₁ X.played X.shapes o work δ) :
    OnCode X N J rate zero u t₀ t₁ o work δ :=
  have e (d O A) : (onBlind X J rate zero u t₀ t₁ d true O).clip (M := M) (Leak := Option Bool) A =
      (onBlind X J rate zero u t₀ t₁ d false O).clip A :=
    clip_congr (by simp only [onBlind, LimitPlay.blind, HardenPlay.oblivious])
      (by simp only [onBlind, LimitPlay.blind, HardenPlay.oblivious]) A
  { oblivious := fun A b T O h => (gap_of ((oblivious_limited_code X N S rate u t₀ t₁ hz false A).1 O true)
      ((oblivious_limited_code X N S rate u t₀ t₁ hz true A).1 O true) (by beta_reduce; rw [e])).trans_le
      (c.oblivious _ b T (CodeGame.clip_covers _ h))
    unveiled := fun d A b T O hd h h0 => (gap_of ((unveiled_limited_code X N S rate u t₀ t₁ hz hd false A).1 O true)
      ((unveiled_limited_code X N S rate u t₀ t₁ hz hd true A).1 O true) (by beta_reduce; rw [e])).trans_le
      (c.unveiled d _ b T hd (CodeGame.clip_covers _ h) (CodeGame.clip_cost _ h0)) }

end Sylvanite.Impl.Pw.LimitBlind
