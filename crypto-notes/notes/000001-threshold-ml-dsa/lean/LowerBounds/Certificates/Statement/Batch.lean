import Common.Tools.Mean
import LowerBounds.Certificates.Statement.Shares
/-! # Among the signers alone, a signed string must be long

Only the `T` signers answer, and half of them, rounded up, may be corrupt. A *batch* prepares shares before the message, on fresh
coins, which may come from seeds. No lasting secret enters it, so anyone can simulate one. Later the signers open their shares, and if they fall out, dispute code runs and a judge names a party or nobody.
What ties the later steps to the batch is the string `β` of all that was signed in the batch and is read later. The
signers see it. Signatures are ideal, so the later steps get `β` itself, and nobody can change it.

The attack is one move. A corrupt set simulates whole batches until one shows the same `β`, and then runs honest code on
its states from that batch. If one half does so, or the other half with the coordinator, the later steps start from the
same distribution of states. So each name frames an honest party in one of the two worlds.

The bound is on the number of values of `β` alone, so a random identifier of `λ` bits meets `ShortString`. `Resampled` says
more: any program that redraws a batch with a given `β` serves the attack, and an identifier is redrawn at the cost of one
batch. The attack uses only the states of the corrupt set in the redrawn batch, which that set may compute from its true
states. So `β` must leave one half, or the other half with the coordinator, no cheap way to draw such states with another sum. That this forces `β` to
bind is not shown. No public value is drawn once for all batches, so a random oracle is not modelled. Ways out: a `β` that
binds the shares or the checks, a string that the signers do not see, more than `2f` signers, or a secret bound at set-up, which
costs its bits once and not for each batch. The attack is classical, and `λ` counts simulated batches: at `2^c` steps a
batch and `λ` bits of security in steps, the bound is `l ≥ λ - c - 3`. -/
noncomputable section
namespace LowerBounds.Certificates
open Classical Common Finset Function
open scoped ENNReal NNReal

/-- A protocol in two phases for the signers `ι` and a coordinator. A party is `some i` for a signer and `none` for the
coordinator. -/
structure Scheme (ι Ω Str St V : Type) where
  /-- The whole run of one batch on fresh coins. -/
  batch : PMF Ω
  /-- The signed string `β`. -/
  signed : Ω → Str
  /-- What each party keeps from the batch. -/
  state : Ω → Option ι → St
  /-- The share that honest code opens from a signer's state. -/
  share : St → V
  /-- All later steps on honest code, to the end of any dispute, and the judge: it names a party, or nobody. -/
  rest : Str → (Option ι → St) → PMF (Option (Option ι))

namespace Scheme
variable {ι Ω Str St V F : Type} (P : Scheme ι Ω Str St V)

/-- Simulates at most `n` batches and returns the first that shows the string `b`. -/
def search (b : Str) : ℕ → PMF (Option Ω)
  | 0 => pure none
  | n + 1 => do
    let ω ← P.batch
    if P.signed ω = b then pure (some ω) else search b n

/-- A program that redraws a batch with the string `b`, or gives up. It is *faithful*, with weight `t b` and failure `m b`,
if the batches that it returns have the distribution of a batch that shows `b`. `search` is faithful. -/
def Faithful (R : Str → PMF (Option Ω)) (t m : Str → ℝ≥0∞) : Prop :=
  ∀ b (g : Option Ω → ℝ≥0∞), mean (R b) g = t b * mean P.batch (fun ω => ind (P.signed ω = b) * g (some ω)) + m b * g none

/-- The chance that the program `R` gives up on the string of a real batch. -/
def fails (R : Str → PMF (Option Ω)) : ℝ≥0∞ := mean P.batch fun r => R (P.signed r) none

/-- What a run leaves: the real batch, the states from which the later steps start, and the verdict. -/
structure Run (ι Ω St : Type) where
  real : Ω
  states : Option ι → St
  verdict : Option (Option ι)

/-- The attack by the corrupt set `C`, which redraws a batch with `R`. If `R` gives up, `C` keeps its true states. -/
def swapWith (C : Finset (Option ι)) (R : Str → PMF (Option Ω)) : PMF (Run ι Ω St) := do
  let r ← P.batch
  let found ← R (P.signed r)
  let states := fun i => if i ∈ C then P.state (found.getD r) i else P.state r i
  let v ← P.rest (P.signed r) states
  pure ⟨r, states, v⟩

/-- The attack with `n` simulated batches. -/
def swap (C : Finset (Option ι)) (n : ℕ) : PMF (Run ι Ω St) := P.swapWith C fun b => P.search b n

variable [Fintype ι] [Field F] [AddCommGroup V] [Module F V]

/-- The opened value, a sum of the shares with the weights `w`, is not that of the real batch. -/
def Wrong (w : ι → F) (ρ : Run ι Ω St) : Prop :=
  ∑ i, w i • P.share (ρ.states (some i)) ≠ ∑ i, w i • P.share (P.state ρ.real (some i))

/-- Each weighted sum of the shares of a nonempty proper subset of the signers takes each value with chance at most `δ`. -/
def Spread (w : ι → F) (δ : ℝ≥0) : Prop :=
  ∀ A : Finset ι, A.Nonempty → A ≠ univ → ∀ v,
    mean P.batch (fun ω => ind (∑ i ∈ A, w i • P.share (P.state ω (some i)) = v)) ≤ δ

/-- The shares have degree `T - 1`: those of any proper subset of the signers are uniform. With nonzero weights this gives
`Spread` at `δ = 1/|V|`. -/
def UniformShares [Fintype V] : Prop :=
  ∀ A : Finset ι, A ≠ univ → (fun ω (i : A) => P.share (P.state ω (some i))) <$> P.batch = unif (A → V)

/-- Beside at most `f` corrupt signers, with or without the coordinator, the attack makes the judge name an honest party
with chance at most `ε`. -/
def SoundWith (f : ℕ) (R : Str → PMF (Option Ω)) (ε : ℝ) : Prop :=
  ∀ C : Finset (Option ι), C.eraseNone.card ≤ f → chance (P.swapWith C R) (fun ρ => ∃ j ∉ C, ρ.verdict = some j) ≤ ε

/-- The same against the attack with `n` simulated batches. -/
def Sound (f n : ℕ) (ε : ℝ) : Prop := P.SoundWith f (fun b => P.search b n) ε

/-- With an honest coordinator, a share `γ` of the runs that open a wrong value ends with a name. -/
def CompleteWith (w : ι → F) (f : ℕ) (R : Str → PMF (Option Ω)) (γ : ℝ) : Prop :=
  ∀ C : Finset (Option ι), none ∉ C → C.card ≤ f →
    γ * chance (P.swapWith C R) (P.Wrong w) ≤ chance (P.swapWith C R) fun ρ => P.Wrong w ρ ∧ ρ.verdict ≠ none

/-- The same against the attack with `n` simulated batches. -/
def Complete (w : ι → F) (f n : ℕ) (γ : ℝ) : Prop := P.CompleteWith w f (fun b => P.search b n) γ

end Scheme

/-- The premises on a scheme: `2 ≤ T ≤ 2f`, sums of shares spread to `δ`, and soundness `ε` and completeness `γ` against
the attack with `n` simulated batches. -/
structure Premises {ι Ω Str St V F : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V]
    (P : Scheme ι Ω Str St V) (w : ι → F) (f n : ℕ) (δ : ℝ≥0) (ε γ : ℝ) : Prop where
  two : 2 ≤ Fintype.card ι
  half : Fintype.card ι ≤ 2 * f
  spread : P.Spread w δ
  sound : P.Sound f n ε
  complete : P.Complete w f n γ
  rate : 0 ≤ γ

/-- **A short string names no one.** If `β` takes `K` values and the attack simulates `n ≥ 1` batches, then
`γ (1 - K/(e n) - K δ) ≤ 2ε`. -/
def ShortString : Prop :=
  ∀ (ι Ω Str St V F : Type) [Fintype ι] [Fintype Str] [Field F] [AddCommGroup V] [Module F V]
    (P : Scheme ι Ω Str St V) (w : ι → F) (f n : ℕ) (δ : ℝ≥0) (ε γ : ℝ), Premises P w f n δ ε γ → 1 ≤ n →
      γ * (1 - Fintype.card Str / (Real.exp 1 * n) - Fintype.card Str * δ) ≤ 2 * ε

/-- **Any faithful redraw serves.** Split the signers into `A` and the rest, each of at most `f`. If `A` attacks with a faithful
`R`, then `γ` times the chance that the opened value is wrong is at most `2ε`, for soundness `ε` and completeness `γ` against each set of at most `f` signers
that attacks with `R`. The cost of `R` is not modelled, so this speaks
of a design through the redraws that are cheap. -/
def Resampled : Prop :=
  ∀ (ι Ω Str St V F : Type) [Fintype ι] [Field F] [AddCommGroup V] [Module F V]
    (P : Scheme ι Ω Str St V) (w : ι → F) (f : ℕ) (R : Str → PMF (Option Ω)) (t m : Str → ℝ≥0∞) (ε γ : ℝ) (A : Finset ι),
    P.Faithful R t m → #A ≤ f → #Aᶜ ≤ f → P.SoundWith f R ε → P.CompleteWith w f R γ →
      γ * chance (P.swapWith (A.map Embedding.some) R) (P.Wrong w) ≤ 2 * ε

/-- **In bits.** For a string of `l` bits and `2^(l + 1)` simulated batches, `0.8 γ ≤ 2ε + 2^l δ`. For uniform shares in
`ℤ_q^L`, `δ = q^(-L)`. -/
def ShortStringBits : Prop :=
  ∀ (ι Ω St V F : Type) [Fintype ι] [Field F] [AddCommGroup V] [Module F V] (l : ℕ)
    (P : Scheme ι Ω (Fin l → Bool) St V) (w : ι → F) (f : ℕ) (δ : ℝ≥0) (ε γ : ℝ),
      Premises P w f (2 ^ (l + 1)) δ ε γ → γ ≤ 1 → 0.8 * γ ≤ 2 * ε + 2 ^ l * δ

/-- **So the string has about `λ` bits.** Let `n` simulated batches frame with chance at most `n 2^(-λ)`, let `γ ≥ 1/2`, and
let `δ ≤ 2^(-λ)`. Then `l ≥ λ - 3`. The premises ask `ε ≥ 1/4` at `l = λ - 3`, so the content is the contrapositive: a scheme
with a shorter string fails in soundness at that rate, in completeness or in the spread. -/
def StringLength : Prop :=
  ∀ (ι Ω St V F : Type) [Fintype ι] [Field F] [AddCommGroup V] [Module F V] (l lam : ℕ)
    (P : Scheme ι Ω (Fin l → Bool) St V) (w : ι → F) (f : ℕ) (δ : ℝ≥0) (γ : ℝ),
      Premises P w f (2 ^ (l + 1)) δ (2 ^ (l + 1) / 2 ^ lam) γ → 1 / 2 ≤ γ → (δ : ℝ) ≤ 1 / 2 ^ lam → lam ≤ l + 3

/-- **With no string at all**, one simulated batch serves, and `γ (1 - δ) ≤ 2ε`. -/
def EmptyString : Prop :=
  ∀ (ι Ω St V F : Type) [Fintype ι] [Field F] [AddCommGroup V] [Module F V]
    (P : Scheme ι Ω Unit St V) (w : ι → F) (f : ℕ) (δ : ℝ≥0) (ε γ : ℝ), Premises P w f 1 δ ε γ →
      γ * (1 - δ) ≤ 2 * ε

end LowerBounds.Certificates
