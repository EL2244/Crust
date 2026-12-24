import MoulinUnaided.Witness.AdaptiveMoves
/-! # Witnesses for the game under adaptive corruption

A printed relay takes two committees of two parties, each with threshold 2, through key generation, a resharing, a batch
and one attempt. It corrupts party 1 after its first message of key generation, and party 3 while round 1 waits for it.
The relay returns sums that are 0 and guesses the corrupt part of each check, so each claim is a positive chance and no
claim of correctness. The forger bets on a constant hash, as that of the static witnesses does. -/
noncomputable section
namespace MoulinUnaided.Adaptive.Witness
open Common Common.Threshold Moulin Finset Classical Function
open IdealSigner (Oracle)

def c0 : Committee τ' := ⟨2, {0, 1}, 0⟩
def c1 : Committee τ' := ⟨2, {2, 3}, 1⟩
def key0 : Key := keyOf 0 0
def h0 : Holding τ' := ⟨key0, c0⟩
def h1 : Holding τ' := ⟨key0, c1⟩
def t0 : Told := ⟨0, none, c0.parties, plain c0⟩
def t1 : Told := ⟨1, some (0, ⟨key0, plain c0⟩), {0, 1}, plain c1⟩
def req (msg : Bytes) : Req := ⟨0, 0, 0, 0, msg⟩
def rq (msg : Bytes) : Request τ' := ⟨h1, {2, 3}, msg, .attempt 0 0 0 0⟩
/-- Party 0 computes the key session `sid` as the one honest party of its set. -/
def solo (sid : ℕ) : Relay Unit := do
  let r : Seeded := ⟨sid, 0, 0, 0⟩
  go 0 0 (.inr (.first sid)); go 0 0 (.inr (.seed sid 0 0)); go 0 0 (.inr (.seedCheck r))
  guess 0 (.seedCheck r); go 0 0 (.inr (.go (.seedCheck r))); go 0 0 (.inr (.opened r))
  let g ← oracle (.weights (label sid) 0); let A ← oracle (.expandA (LateSeed.rho 0))
  go 0 0 (.inr (.lastCheck r g A 0 (bitsOf (true, true)) 0))
  guess 0 (.lastCheck r g A 0 (bitsOf (true, true)) 0); go 0 0 (.inr (.go (.lastCheck r g A 0 (bitsOf (true, true)) 0)))
def keygen : Relay Unit := do
  go 0 0 (.inl (.keygen c0 (.keygen 0))); go 1 1 (.inl (.keygen c0 (.keygen 0)))
  let _ ← look (.keying t0 (fun _ => 0, 0) 0); go 1 0 (.inr (.first 0)); fall 1; solo 0; go 0 0 (.inr .store)
/-- The resharing to the other committee. It says whether the list of party 2 shows. -/
def reshare : Relay Bool := do
  go 0 2 (.inl (.reshare h0 c1 (.reshare 1 0 {0, 1} false))); go 2 3 (.inl (.reshare h0 c1 (.reshare 1 0 {0, 1} true)))
  go 3 4 (.inl (.reshare h0 c1 (.reshare 1 0 {0, 1} true)))
  let _ ← look (.keying t1 (fun _ => 0, 0) 0); solo 1; let l ← look (.list 1 2); go 2 3 (.inr .store); go 3 4 (.inr .store)
  pure l.join.isSome
def load : Relay Unit := do
  let _ ← look (.batch 0 1 {2, 3} .small (fun _ => 0, 0) 0 0)
  go 2 5 (.inl (.other (.batch 0 1 {2, 3} .small))); go 3 6 (.inl (.other (.batch 0 1 {2, 3} .small)))
  go 2 0 (.inr (.check 0 0 0)); go 3 0 (.inr (.check 0 0 0)); guess 2 (.check 0 0 0); guess 3 (.check 0 0 0)
  go 2 0 (.inr (.go (.check 0 0 0)))
/-- One attempt. It says whether round 1 was closed by the corruption of party 3, and whether the later sums show. -/
def sign (msg : Bytes) : Relay Bool := do
  go 2 7 (.inl (.sign (rq msg)))
  let early ← look (.read (.one (req msg))); fall 3; let y₁ ← look (.read (.one (req msg)))
  go 2 0 (.inr (.W (req msg) 0))
  let A ← oracle (.expandA key0.1)
  let some p ← (Core.pickOn call key0 msg (unpack 0 + pubDigits .small A 0)).via oracle | pure false
  let y₂ ← look (.read (.two (req msg) 0 p)); go 2 0 (.inr (.v (req msg) 0 p 0))
  let y₃ ← look (.read (.three (req msg) 0 p 0)); go 2 0 (.inr (.sum (req msg) 0 p 0 0))
  let y₄ ← look (.read (.four (req msg) 0 p 0 0))
  pure (!early.join.isSome && y₁.join.isSome && y₂.join.isSome && y₃.join.isSome && y₄.join.isSome)
def walk (msg : Bytes) : Relay Bool := do keygen; let a ← reshare; load; let b ← sign msg; pure (a && b)
/-- After the run on `msg`, the forger hands in a short `z` with no hints for `msg'`. -/
def forger (msg msg' : Bytes) : Adversary (scheme caps) (Forgery τ') := fun _ => do
  let _ ← walk msg; let y ← oracle (.hash msg')
  pure ⟨h0, msg', take 48 y, offsetVec 0, fun _ => false⟩
abbrev chance {α : Type} := (model caps).adv (α := α) (.random Oracle.law) ∅

/-- **The run can occur.** The key is protected and moved to the other committee, one party of each committee fell, party 2
sent round 1, and all sums showed. -/
def Runs : Prop := ∀ msg, 0 < chance (fun (a : Bool) g => pure (a ∧ (model caps).Protects g.log true h0 ∧
  (model caps).Line g.log true h0 h1 ∧ (∀ j, g.log.Corrupt j ↔ j = 1 ∨ j = 3) ∧ Sent g.log 2 (rq msg))) fun _ => walk msg
/-- **The goal of the claims is no empty event.** -/
def Forges : Prop := ∀ msg msg', msg' ≠ msg → 0 < forgery caps ∅ (forger msg msg')
/-- **Control.** On the message of the run the same signature is valid under the protected key, and only the rule on
approvals keeps it from winning: round 1 of the one party that stayed honest signs the message. -/
def Counts : Prop := ∀ msg, 0 < chance ((model caps).forged 4 fun w f => ¬ (model caps).New w (Sent w) false 4 f) (forger msg msg)
end MoulinUnaided.Adaptive.Witness
