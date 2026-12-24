import Common.Channels.Quantum.Proof.Front
import Common.Hops.Main
/-! # The plan of the proof: the worlds between the real game and the board, and the steps between them

1. `front`: the real game, less the PRF and digest terms, is at most world A, the parties' code on random streams.
2. World A is world true of the host of one-way to hiding over `meetsH` (`JoinA`, with no loss): `G` is a uniform function in both,
   and an honest opening a uniform point of it.
3. One-way to hiding: world false of that host, where the pair is shown at the opening only from the release on, in root form.
4. That is the game over `meetsF` on uniform pairs (`JoinHF`, with no loss).
5. Small range with the first part shown: the pairs become factored, so the pad is a function of the fingerprint.
6. That is the last real world (`JoinFD`, with no loss), which `CoreQ` and `GlueIdealQ` join to the board. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (ν : (x : O) → PMF (RO x))

/-! ## The worlds -/
def chanA (A : Adversary (Real P Γ) α) : ℝ := (chance (Env.random ν) (realCore (· ∈ C)) .init (around M C win A)).toReal
def layH (n : ℕ) := chanLayer (P := P) (Γ := Γ) meetsH M C win ν () n
def chanH (b : Bool) (n : ℕ) (A : Adversary (Real P Γ) α) : ℝ := Hide.chance hideHost b ((layH M C win ν n).run A ()) fun v _ => pure v
def layF (n : ℕ) := chanLayer (P := P) (Γ := Γ) meetsF M C win ν .init n
def chanF (b : Bool) (n : ℕ) (A : Adversary (Real P Γ) α) : ℝ := (factorBox Γ b).chance ((layF M C win ν n).run A)
def chanD (A : Adversary (Real P Γ) α) : ℝ := (chance (Env.random ν) (realCoreD (· ∈ C)) .init (around M C win A)).toReal
def chanI (A : Adversary (Real P Γ) α) : ℝ :=
  (chance (Env.random ν) (idealCoreQ (· ∈ C)) (.init (· ∈ C)) (around M C win A)).toReal

/-! ## The steps -/
/-- At most `n` steps, and at most `b` acts a step of the protocol. -/
def Within (A : Adversary (Real P Γ) α) (n b : ℕ) : Prop :=
  (∀ w, (A w).Calls (· matches .step ..) n) ∧ ∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b
variable (τ O α RO ρ) in
def JoinA : Prop := ∀ (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) C win ν (A : Adversary (Real P Γ) α) n b,
  Within A n b → chanA M C win ν A ≤ chanH M C win ν true n A
variable (τ O α RO ρ) in
def JoinHF : Prop := ∀ (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) C win ν (A : Adversary (Real P Γ) α),
  ∀ n, chanH M C win ν false n A ≤ chanF M C win ν false n A
variable (τ O α RO ρ) in
def JoinFD : Prop := ∀ (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) C win ν (A : Adversary (Real P Γ) α) n b,
  Within A n b → chanF M C win ν true n A ≤ chanD M C win ν A
variable (τ O α RO ρ) in
/-- The gains of an adversary pass through each world's layer: a quantum call is one call of the box or of a
private oracle, and the game makes at most `n (b + N)` calls of the box of its own. -/
def Passing : Prop := ∀ (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) C win ν (A : Adversary (Real P Γ) α) (u : Gains) n b,
  u.Bounds quantumMove A → (∀ i k x c s, (P.step i k x c s).Calls Sum.isRight b) → let v := u.under (max · 1) (gameCalls ρ n b)
  v.Bounds (· matches .ask _) ((layH M C win ν n).run A) ∧
  v.Bounds (fun _ => true) ((layF M C win ν n).run A) ∧
  Law.Calls (· matches .look _) ((layH M C win ν n).run A ()) 0
variable (ρ) in
/-- The host of one-way to hiding is sound, and a guess names an unreleased opening with chance `1/|Rnd|` at most. -/
def HostOk : Prop := ∀ (Γ : Suite ρ), (hideHost (Γ := Γ)).Ok ∧ Hide.Hidden (hideHost (Γ := Γ)) (1 / Fintype.card Γ.Rnd)
end Common.Channels.Quantum
