import Gyre.Unfiltered.Proof.Base1
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Witness
open Classical

def Meets (𝒜 : Attacker) (qH N : ℕ) : Prop :=
  ∀ rho A t v, (𝒜 rho A t v).Calls (· matches .hash _) qH ∧ (𝒜 rho A t v).Calls (· matches .message ..) N
def realWith (𝒜 : Attacker) (last : Mat → (Fin 32 → Fin 256) → Vec 6 Fq → Forgery → St → Coin.P Bool) : Coin.P Bool := do
  let A ← Coin.unif Mat; game 𝒜 A (fun s1 t => (t, fun s r mu => pure (finish A t s1 r mu, s))) false (last A)
theorem realWith_wins (𝒜 : Attacker) : realWith 𝒜 wins = real 𝒜 := rfl
def steps : ℕ → Coin.Prog Call Call.Reply Unit
  | 0 => pure ()
  | n + 1 => do let _ ← Coin.call (Call.step 0); steps n
def zeros (m : Bytes) : Forgery := ⟨m, List.replicate 48 0, 0, fun _ => false⟩
def large : Forgery := ⟨[], [], fun _ => 724482, fun _ => false⟩

def guesser : Attacker := fun _ _ _ _ => pure (zeros [])
def CanBeWon : Prop := Meets guesser 0 0 ∧ 0 < Coin.Pr (real guesser)

def AnswersWhenReady : Prop := ∀ A t s1 tr i m s v s',
  Leaf (respond tr (fun s r mu => pure (finish A t s1 r mu, s)) (.message i m) s) (v, s') →
  (v ≠ [] ↔ ∃ r, s.attempts i = .ret (some r))
def Replays : Coin.Prog Call Call.Reply Forgery → List Bytes → Prop
  | .ret f, given => f.msg ∈ given ∨ 524288 - 196 ≤ infNorm f.z
  | .coin _ k, given => ∀ i, Replays (k i) given
  | .ask (.hash _) k, given => ∀ o, Replays (k o) given
  | .ask (.step _) k, given => ∀ v, Replays (k v) given
  | .ask (.message _ m) k, given => ∀ v, Replays (k v) (if v = [] then given else m :: given)
def replayer (f : Forgery) : Attacker := fun _ _ _ _ => do
  steps 16
  let v ← Coin.call (Call.message 0 f.msg)
  pure (if v = [] then large else f)
def ReplayLoses : Prop := AnswersWhenReady ∧
  (∀ 𝒜 : Attacker, (∀ rho A t v, Replays (𝒜 rho A t v) []) → Coin.Pr (real 𝒜) = 0) ∧
  (∀ f rho A t v, Replays (replayer f rho A t v) []) ∧
  ∀ m, 0 < Coin.Pr (realWith (replayer (zeros m)) fun A rho t f s => verify s.hash rho A t f)

end Gyre.Unfiltered.Witness
