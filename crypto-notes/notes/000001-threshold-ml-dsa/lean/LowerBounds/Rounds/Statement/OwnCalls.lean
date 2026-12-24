import LowerBounds.Rounds.Statement.OneOracle
/-! # One round on FIPS 204: the coalition's own calls, and a signer that always hashes

`OneOracle65` charges each list with `q`, the calls of all hosts in useful steps, and divides the chance by the share of
corrupt hosts. Both make the bound weaker than the attack. A list runs the coalition's hosts alone, so it costs the calls
`L` of their steps, however many honest signers there are. A signer that computes the challenge for its own response hashes the
point of each signature. A coalition with such a signer loses no share, and needs no forger with a guess.
The model, the oracle and the birthday forger are those of `OneOracle`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204
variable {ℓ nb : ℕ}

namespace Signer
variable {n : ℕ} {Ω St Msg Cl : Type} [Inhabited St] (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal)
  (T : Move (Pk × (Fin n → St)) Cl)

/-- The calls of the run that `list` makes: the useful steps that come before any word of an honest host, from the
coalition's view. -/
def ownCalls (D : ℕ) (F : Finset (Fin n)) (s : Pk × (Fin n → St)) (M : Str 64) (O : Input ℓ → Answer nb) :
    List (Input ℓ × Fin n) :=
  (S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) (S.view F s).2 D).tr O

/-- The set-up makes at most `Q` calls and holds at most `Q` sessions, and from any states a session makes at most `Q`
calls. The coalition of the coordinator and any `f` hosts makes at most `L` calls for a list, and its `f` hosts make at most
`K` of them at points of the message with a class. -/
def Listed (D f Q L K : ℕ) : Prop :=
  (∀ ω O, ((S.setup ω).tr O).length ≤ Q ∧ ((S.setup ω).run O).2.length ≤ Q) ∧
  ∀ (s : Pk × (Fin n → St)) M O, ((S.session M (fun _ _ => True) s.2 D).tr O).length ≤ Q ∧
    ∀ F ∈ S.sets f, (S.ownCalls D F s M O).length ≤ L ∧ (S.ownCalls D F s M O).countP (fun e => e.2 ∈ F ∧
      ∃ w, asPoint e.1 = some (digest (shake X₀ O) s.1 M, w) ∧ T.cls (S.view F s) w ≠ none) ≤ K

/-- The chance that a session on a uniform message gives, by tick `D`, a signature that Algorithm 3 accepts, whose point a
host of `F` queries in a useful step, and which the coalition of the coordinator and `F` can move. -/
def asks [Fintype Ω] (D : ℕ) (F : Finset (Fin n)) : ℝ :=
  pr fun x : Str 64 × Ω × (Input ℓ → Answer nb) =>
    let (M, ω, O) := x
    let X := shake X₀ O
    let s := ((S.setup ω).run O).1
    ∃ σ, (S.session M (fun _ _ => True) s.2 D).run O = some σ ∧ Accepts X b s.1 M σ ∧
      ∃ w : W1, commitmentOf ml65 X b s.1.1 (σ.1.1 ++ σ.2) = some w.1 ∧
        (∃ e ∈ (S.session M (S.net.Useful D) s.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (digest X s.1 M, w)) ∧
        Moves X₀ b c₀ T (S.view F s) w (chalOf X b c₀ σ.1) σ.2

/-- The birthday forger of the coordinator and `F`, sized for lists of `K` points and `L` calls. `units` counts set-up,
session and the calls `L` of each list, and one for each target. `calls` adds the forger's digests, its streams for
SampleInBall and the key's hash, so it counts every call. The cost in units is at most $4.02 \sqrt{K L P B}/p$ for each
success. It is under $2^{192}$ unless $K L P / p^2$ exceeds $2^{154.6}$, and the cost in calls is unless it exceeds $2^{151.4}$. -/
def Falls [Fintype Ω] [Fintype Cl] (D : ℕ) (F : Finset (Fin n)) (Q L K : ℕ) (p : ℝ) : Prop :=
  let P := Fintype.card Cl
  let B := ballSize 49
  let m := requests K L P B
  let m' := targets K L P B
  let units : ℝ := 2 * Q + m * L + m'
  let calls : ℝ := 2 * Q + (1 + m * (L + K + 1) + 3 * m' : ℕ) + 1
  (∀ Ms π s O, ((S.search X₀ b c₀ T D F (m := m) (m' := m') Ms π (S.view F s)).tr O).length ≤
    1 + m * (L + K + 1) + 3 * m') ∧
  units ≤ 4.02 * (√(K * L * P * B) / p) * S.success X₀ b c₀ T D F m m' ∧
  (K * L * P / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ) → units < 2 ^ 192 * S.success X₀ b c₀ T D F m m') ∧
  (K * L * P / p ^ 2 ≤ (2 : ℝ) ^ (151.4 : ℝ) → calls < 2 ^ 192 * S.success X₀ b c₀ T D F m m')
end Signer

/-- **A signer that hashes the point.** Let the deadline lie below each triangle through a host of `F` and an honest host,
as one round does. Let the bounds of `Listed` hold with $0 < K \le L$ and $Q \le 2^{90}$. With chance at least `σ`, let a session
give a valid signature at a point that a host of `F` queries, which the coalition can move. Put $p = \sigma - 2^{-400}$, and let
$\sqrt{K L P B}/p \le 2^{200}$. Then the coordinator and `F` forge at the cost of `Falls`. The number of hosts does not enter. -/
def NamedSigner65 : Prop :=
  ∀ (n ℓ nb : ℕ) (Ω St Msg Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype Cl] [Nonempty Cl]
    (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl)
    (D f Q L K : ℕ) (F : Finset (Fin n)) (σ : ℝ),
    let p := σ - 1 / 2 ^ 400
    1952 ≤ ℓ → 221 ≤ b.ball → b.ball ≤ nb → F ∈ S.sets f →
    (∀ j g, S.outside F j → g ∈ F → D < S.net.triangle j g) →
    S.Listed X₀ T D f Q L K → 0 < K → K ≤ L → Q ≤ 2 ^ 90 → 0 < p → σ ≤ S.asks X₀ b c₀ T D F →
    √(K * L * Fintype.card Cl * ballSize 49) / p ≤ 2 ^ 200 → S.Falls X₀ b c₀ T D F Q L K p

/-- **Some signer hashes the point.** Take the premises of `OneOracle65`, where `Bounded` now serves the forger with a guess
alone, by its bound `q` on all useful steps. Add `Listed`, and read `K`, `L` and the cap $2^{200}$ there. Then the birthday
forger pays the coalition's own calls `L` in place of `q`. -/
def SomeSigner65 : Prop :=
  ∀ (n ℓ nb : ℕ) (Ω St Msg Cl : Type) [Inhabited St] [Fintype Ω] [Nonempty Ω] [Fintype Cl] [Nonempty Cl]
    (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl)
    (D f Q q K' L K : ℕ) (σ : ℝ),
    let p := f * (σ - 1 / 2 ^ 11) / (n - 1)
    1952 ≤ ℓ → 221 ≤ b.ball → b.ball ≤ nb → 0 < f → f + 1 < n →
    (∀ j g, j ≠ S.coord → g ≠ S.coord → j ≠ g → D < S.net.triangle j g) →
    S.Bounded X₀ T D f Q q K' → S.Listed X₀ T D f Q L K → 0 < K → K ≤ L → Q + q ≤ 2 ^ 90 → 1 / 2 ^ 11 < σ →
    σ ≤ S.signs X₀ b c₀ T D f → √(K * L * Fintype.card Cl * ballSize 49) / p ≤ 2 ^ 200 →
    (∃ t ≤ q, (Q + q + 4 : ℝ) < 2 ^ 192 * S.guess X₀ b D t) ∨ ∃ F ∈ S.sets f, S.Falls X₀ b c₀ T D F Q L K p

/-- **The figures at 17 signers.** With one corrupt signer of 17, `SomeSigner65` has $p = (\sigma - 2^{-11})/17$. For
$\sigma \ge 0.995$, $K L P \le 2^{146.4}$ meets its bound $2^{154.6}$, and $K L P \le 2^{143.2}$ its bound $2^{151.4}$. For
`NamedSigner65`, $K L P \le 2^{154.5}$ and $2^{151.3}$ do so at $p \ge 0.97$. -/
def Seventeen65 : Prop :=
  (∀ x σ : ℝ, 0.995 ≤ σ → let p := (1 : ℕ) * (σ - 1 / 2 ^ 11) / ((18 : ℕ) - 1)
    (x ≤ 2 ^ (146.4 : ℝ) → x / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ)) ∧ (x ≤ 2 ^ (143.2 : ℝ) → x / p ^ 2 ≤ (2 : ℝ) ^ (151.4 : ℝ))) ∧
  ∀ x p : ℝ, 0.97 ≤ p → (x ≤ 2 ^ (154.5 : ℝ) → x / p ^ 2 ≤ (2 : ℝ) ^ (154.6 : ℝ)) ∧
    (x ≤ 2 ^ (151.3 : ℝ) → x / p ^ 2 ≤ (2 : ℝ) ^ (151.4 : ℝ))

end LowerBounds.Rounds
