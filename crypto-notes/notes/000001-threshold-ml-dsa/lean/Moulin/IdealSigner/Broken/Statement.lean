import Moulin.IdealSigner.Statement
/-! # A signer that answers any challenge gives its key away

The ideal signer shows `v` on any challenge that its caller names, and releases a response only on the challenge of the true pick.
This file drops that one comparison and keeps the hidden test. The game's test takes any integer polynomial, where the
specification's takes outputs of SampleInBall alone, so against the specification two rules are dropped. The test is computed modulo `P` and the response modulo `q`, and
`P = 1` modulo `q`. So the constant polynomial `930,000 P` is 0 to the test and 930,000 to the response. The test then passes
as it does with no shift, and `z = y + 930,000 s₁` shows `s₁` by rounding.

The caller below does this in one attempt, with one division for each coefficient and one product by `A`. It wins against the
changed signer far above the bound of `Secure`, and so the claim is false of that signer. The bound `2^-17` is crude: it
holds the factor `2^-14` for a kept key, where the computed chance is 0.96. The control reads the ending at the lattice problems. -/
noncomputable section
namespace Moulin.IdealSigner.Broken
open Common Classical

/-- The game on `μ` against a signer that answers by `code`. -/
def gameWith (code : Pair → (x : Call) → State → Prog Oracle Oracle.Answer (x.Reply × State)) : Game Unit Call.Reply Output :=
  Game.on Oracle.law ((fun s => ((), s, State.empty)) <$> sample Stock.key)
    (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> code σ.1 x σ.2) fun o σ => wins (call <| Oracle.hash ·) .mu o σ.2
/-- The ideal signer, but that a release does not compare the tested challenge with the pick. -/
def anyChallenge (C : Caps) (s : Pair) : (x : Call) → State → Prog Oracle Oracle.Answer (x.Reply × State)
  | .release no j, σ => pure <| match σ.attempt no j with
    | some τ@{ stage := .tested _ c v, .. } =>
      (some (if Accepts no.2.row v τ.r then some (τ.y.1 + scale c (modq s.1)) else none), σ.setAttempt no j { τ with stage := .spent })
    | _ => (none, σ)
  | x, σ => answer C s x σ
/-- The constant polynomial `930,000 P`. -/
def steep : Poly := fun i => if i = 0 then 930000 * P else 0
/-- The integer nearest to each centred coefficient over 930,000. -/
def nearest (z : Vec 5 Fq) : Vec 5 ℤ := fun i => (centred z i + 465000) / 930000
/-- A caller that makes a key, runs one attempt on `steep`, and reads a key from the response, if one comes. -/
def namer : Adversary := fun _ => do
  let _ ← call (Call.mask 0 0); let sd ← call (Call.seed 0); let t ← call Call.publish
  let A ← call (Call.oracle (.expandA (sd.getD 0).rho))
  let _ ← call (Call.block (0, .small) 0); let _ ← call (Call.commit (0, .small) 0 [] 0 0)
  let _ ← call (Call.test (0, .small) 0 steep); let z ← call (Call.release (0, .small) 0)
  pure ⟨none, z.join.toList.map fun z => (nearest z, centred (reduceQ (t.elim 0 Prod.snd) - A.app (modq (nearest z))))⟩
/-- One block and one attempt. -/
abbrev caps : Caps := ⟨0, 1, 1⟩

/-- With the true answers this is the game of the theorems. -/
def Same : Prop := ∀ C, gameWith (answer C) = game C .mu
/-- The caller meets the premises of `Classical`, with one oracle call and seven messages. -/
def Meets : Prop := (∀ α, 1 < α → α ≤ 2 ^ 16 → Range caps α) ∧ (∀ i, Law.Calls Call.isOracle (namer i) 1) ∧ Sends Call.isOracle namer 7
/-- **Control.** The caller finds the key of the changed signer with chance at least `2^-17`, while the bound at the lattice
problems, and so its chance against the true signer, is at most `2^-96` at each order from 2 to `2^16`. -/
def Falls : Prop := 1 / 2 ^ 17 ≤ (gameWith (anyChallenge caps)).chance namer ∧
  (∀ α, 2 ≤ α → α ≤ 2 ^ 16 → bound caps.resharings caps.attempts α (toLattices caps namer) ≤ 1 / 2 ^ 96) ∧
  (game caps .mu).chance namer ≤ 1 / 2 ^ 96
end Moulin.IdealSigner.Broken
