import MoulinMajority.Model.KeyOnly
/-! SampleInBall on 256 bytes. The model's SampleInBall reads 256 bytes, and one with no limit reads as many as it needs.
The two agree unless the 256 bytes run out. The games below count as won if a call of H by an honest party or by the
verifier gets an answer on which they run out. Up to such a call, the game with the unlimited sampler takes the same
steps. -/
open MoulinMajority.Clean
noncomputable section
namespace MoulinMajority.ShortChallenge
open Classical Finset Shared.Games Moulin.Proof Common
open Common (Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

/-- SampleInBall runs out of the bytes of an answer of H. -/
def Short : (z : Ora) → Set z.Ans | .h _ => {o | #{i | sampleInBall o i ≠ 0} ≠ 49} | _ => ∅
/-- The game with a log of all calls but the adversary's own. It is won as before, or by a short answer in the log. -/
def watched (last : Win → State G → X Bool) :=
  (game last).logged Move.isOra (fun _ => true) fun b _ l => b ∨ ∃ a ∈ l, a.2 ∈ Short a.1
/-- Both plain bounds, where s pays for a short answer, e for an input of H that begins with its own value, and e' for two
messages with one mu. -/
def Wins (G : Setup) (A : Adversary G Win) (s e e' : ℝ) : Prop :=
  ((watched (adversaryWins true)).chance A ≤ bound G A + s ∧ (watched (adversaryWins false)).chance A ≤ bound G A + e' + s) ∧
  ∀ all, (watched (KeyOnly.stock all true)).chance A ≤ KeyOnly.bound G all A e + s ∧
    (watched (KeyOnly.stock all false)).chance A ≤ KeyOnly.bound G all A e + e' + s
/-- A uniform answer is short with chance at most the given value. -/
def Seldom (ε : ℝ) : Prop := 0 ≤ ε ∧ ∀ y, (unif Out).toOuterMeasure (Short (.h y)) ≤ .ofReal ε
/-- The bounds for classical adversaries with n calls, where ε bounds the chance of a short answer. -/
def AgainstClassical (ε : ℝ) : Prop := ∀ (G : Setup) (M n : ℕ) (A : Adversary G Win), G.Ok → Sizes G M → n ≤ 2 ^ 258 →
  (∀ i, Law.Calls Move.isOra (A i) n) → Sends Move.isOra A M →
  Wins G A ((n + 1024 * (M + 2)) * ε) ((n + 4096 * (M + 2)) / 2 ^ 512) ((n + 1024 * (M + 2)) ^ 2 / 2 ^ 513)
/-- The bounds for quantum adversaries with n calls in d layers and h classical calls. -/
def AgainstQuantum (ε : ℝ) : Prop := ∀ (G : Setup) (M n d h : ℕ) (A : Quantum.Attacker Unit (Move G) Move.Reply Win), G.Ok →
  Sizes G M → n + d + h ≤ 2 ^ 258 → A.Caps Move.isOra 1 n d h → Sends Move.isOra A.shadow M → let v := Gains.quantum n d h
  Wins G A.shadow (v.search 1 (1024 * (M + 2)) ε) (v.search 1 (4096 * (M + 2)) (1 / 2 ^ 512))
    (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512))
/-- The bounds hold for each valid value, and 2^-310 is one. -/
def Claims : Prop := (∀ ε, Seldom ε → AgainstClassical ε ∧ AgainstQuantum ε) ∧ Seldom (1 / 2 ^ 310)
end MoulinMajority.ShortChallenge
