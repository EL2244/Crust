import MoulinHelped.Fallback.Statement
/-! # The fallback: a lie in six rounds cannot turn an accepted attempt into a rejected one

True means the value at 0 of the honest parties' shares. That these shares hold what the batch should give is the claim of the
check and is not repeated here. Counted asks for a count above 0, and Fallback/Ledger ties the count to the verifier. -/
open Common
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Correct
variable {G : Setup}

/-- Each honest party of the phase has a run of the phase with the shares o. The lists give the image of the nonce at 0 of these shares
for each attempt. For each attempt with a pick, they give the sum of the cells that the true test value admits. -/
def TrueVerdicts (v : Phase G) (z : GameState G) (A : Mat) (pick : ℕ → Option Pick) (o : Party G → OutputShares) : Prop :=
  let t := v.d.task; let x := secretOf t.parties t.f o; let live := v.attempts.filter (pick · ≠ none)
  let d (k : ℕ) := (cut (2816, 0) (x .key - x .keyMask) k).1
  (∀ j ∈ t.parties \ G.corrupt, ∃ r ∈ z.2.runs, r.party = j ∧ r.own = (v.no, o j) ∧ r.transcript.task = t ∧ v.d.past <:+ r.transcript.past) ∧
  (∀ τ ∈ v.attempts, ∀ k : Fin (6 * 256), (v.cw 0 (1536 * v.attempts.idxOf τ + k)).2 = imageOf A (fun n => (x (.nonce τ) n).2) k) ∧
  ∀ τ ∈ live, ∀ p ∈ pick τ, (v.cb 0 (live.idxOf τ)).1 = ∑ j ∈ range 120 with Admitted t.row (testShare t d p.c τ x) j, (x (.noise τ) (1 + j)).1
/-- The phase v is not one of a ready batch with true verdicts. -/
def misjudged (z : GameState G) (v : Phase G) : Box.X Bool := do
  let A ← call (Box.Ora.a v.key.rho); let mu ← digest hash (v.key.pk A) v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  pure (decide ¬ ∃ no a o, let u := { v with no := no }; u.Ready z A a ∧ TrueVerdicts u z A pick o)
/-- Under a reported key, each six-round phase that ended with no finding, also one that took no attempt, has true picks and
true verdicts, but for the error of the check. -/
def VerdictsTrue : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y z => do
  let l ← y.2.ended.mapM fun v => each 32 fun τ => misjudged z (v.1 τ)
  pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n L) ≤ G.maxRuns / 2 ^ 329
/-- The lists accept the attempt of v, and v is not a complete phase with the true response whose count s is above 0 if the
attempt is short. -/
def uncounted (z : GameState G) (s : ℕ) (v : Phase G) : Box.X Bool := do
  let A ← call (Box.Ora.a v.key.rho); let pk := v.key.pk A; let mu ← digest hash pk v.msg
  let l ← each 32 fun τ => (v.digits A τ).elim (pure none) (pickOffset v.d.task.row hash A mu)
  let pick (τ : ℕ) := if h : τ < 32 then l ⟨τ, h⟩ else none
  pure (decide (v.τ ∈ v.taken pick ∧ ∃ p ∈ pick v.τ, ∃ wt ∈ v.digits A v.τ, ¬ ∃ no a o, let u := { v with no := no }
    u.Completed z A pick a o ∧ u.Signs z A a o p (assemble pk wt p (v.z pick p)) (0 < s)))
/-- Under a reported key, a six-round phase that ended with no finding and accepted a short attempt counts a signature. -/
def Counted : Prop := ∀ (G : Setup) (B : Cheaters G) n L, G.Ok → (watched fun y z => do
  let l ← y.2.ended.mapM fun v => each 32 fun τ => uncounted z v.2 (v.1 τ)
  pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n L) ≤ Tight.blameError G
end MoulinHelped.Fallback
