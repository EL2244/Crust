import MoulinCores.Statement.Claims
import Moulin.Statement.Sampler

/-! # Serac: the noise from a finite table

In the other files an honest signer draws its noise exactly. Here it runs a sampler. If the masses of the sampler are at most `F` times those
of a public move followed by the exact draw, the game costs the factor `F` for each honest entry, with no power (`Dominated`). The sampler
of section 2 of proofs/serac-keys.md draws an integer Gaussian on a grid that is `2^17` times finer, by Moulin's chains of table
draws, and rounds. It meets this premise at `F = exp 2^-89` (`Noise`, Lemma 2 there).

The bytes that a sampler reads are uniform and unseen. Their expansion from a private seed is no part of these claims. The forger at the end
still draws exactly. The file `Joined` joins the chains with the values that key generation opens and with the messages, and `Beside` gives the
rate of an honest run under the chains. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset Function Classical Moulin.Sampler
variable {p : Profile}

/-! ## The game with any sampler -/
/-- The answers of the vault if a signer with the share `a` draws its noise from `ν a`. The move that an entry names is not read. -/
def Vault.sampled (ν : Vec 5 Short → PMF Pair) (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .enter a j R _, V => do
    let t := V.tries a
    let y := t.noise + (← ν (t.plan.split.share (V.nonces t.plan.nonce).x j))
    let d ← if insert j t.entered = t.plan.honest then
        pure (image key.1.2 y + (fun i => (t.dither.modq i - (V.cores (t.plan.block i)).residue i) * 16⁻¹) + R - t.terms)
      else unif (Vec 6 Fq)
    pure (d, { V with tries := update V.tries a { t with entered := insert j t.entered, noise := y, terms := t.terms + d } })
  | x, V => Vault.answer key x V
/-- `game` with the sampler `ν`. -/
def gameWith (ν : Vec 5 Short → PMF Pair) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, s), B), _) ← (around C N A).serve
    (fun | .inl x, V => (·, V) <$> call x | .inr x, V => sample (Vault.sampled ν key x V)) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- The adversary against exact noise. It runs `A` once, and names a move drawn from `μ` at each entry. So it costs one draw from `μ` for each
entry, and the claim has content where `μ` is cheap to draw. For the chains a move reads 1,280 times 17 fair bits. -/
def moving {α : Type} (μ : PMF (Vec 5 ℝ)) (A : Adversary p α) : Adversary p α :=
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p)))
  A.via fun
    | .inr (.act n (.enter i j R _)) => do ask (.inr (.act n (.enter i j R (← sample μ))))
    | x => ask x
/-- **A dominated sampler costs its factor at each honest entry.** An attempt has at most `T` of them. -/
def Dominated : Prop := ∀ (p : Profile) (C : Finset p.Party) (N : Counts) (ν : Vec 5 Short → PMF Pair) (μ : PMF (Vec 5 ℝ)) (F : ℝ)
  (A : Adversary p (Bytes × Sig)), p.Ok → #C ≤ p.f → (∀ a, RatioLe (.ofReal F) (ν a) (μ.bind (p.noise a))) →
  Pr (gameWith ν C N A) ≤ F ^ (N.tries * p.T) * Pr (game C N (moving μ A)) ∧ ∀ h m, A.Calls h m → (moving μ A).Calls h m

/-! ## Chains -/
/-- The chains `(m; a)` of the two parts. -/
structure Chains where (first second : ℕ × ℕ)
/-- The nominal width of a chain. -/
def width (d : ℕ × ℕ) : ℝ := spread 13.2 (weights d.1 d.2)
namespace Chains
variable (d : Chains)
/-- The deviations `σ₁` and `σ₂`. -/
def dev : ℝ × ℝ := (width d.first / 2 ^ 17, width d.second)
/-- What the proof reads: `1 ≤ m ≤ 11` and `1 ≤ m ≤ 3`, and each last weight is at most the next weight of the chain. -/
def Fit : Prop := (1 ≤ d.first.1 ∧ d.first.1 ≤ 11 ∧ d.first.2 ≤ w (d.first.1 + 1)) ∧
  1 ≤ d.second.1 ∧ d.second.1 ≤ 3 ∧ d.second.2 ≤ w (d.second.1 + 1)
/-- The sampler: `y = ⌊(q a + e + 2^16)/2^17⌋`, which the game reads modulo `q`, and `y'`. -/
def draw (a : Vec 5 Short) : PMF Pair := do
  let e ← each _ fun _ => wide d.first; let y' ← each _ fun _ => wide d.second
  pure (fun i => (q * (a i).val + e i + 2 ^ 16) / 2 ^ 17, y')
end Chains
/-- The move `-u°/2^17`, for `u°` uniform on the integers in `[-2^16, 2^16)`. -/
def roundings : PMF (Vec 5 ℝ) := (fun u i => -(u i : ℝ) / 2 ^ 17) <$> boxInt 5 (-2 ^ 16) (2 ^ 17 - 1)
/-- **Lemma 2 (noise).** -/
def Noise : Prop := ∀ (p : Profile) (d : Chains), p.Ok → d.Fit → p.dev = d.dev →
  ∀ a, RatioLe (.ofReal (Real.exp (bits 89))) (d.draw a) (roundings.bind (p.noise a))

/-- The rule of section 2 of proofs/serac-keys.md for a width `W`: `m` is the largest index at which the chain is narrower, and the last weight is the least that reaches `W`. -/
def Picked (W : ℝ) (d : ℕ × ℕ) : Prop := width (d.1, 0) < W ∧ W ≤ width (d.1 + 1, 0) ∧ IsLeast {a | W ≤ width (d.1, a)} d.2
/-- Both chains follow the rule at the least widths, and their lengths are in range. -/
def Chains.ByRule (d : Chains) (k h₀ : ℕ) : Prop := Picked (2 ^ 17 * (deviation k h₀).1) d.first ∧ Picked (deviation k h₀).2 d.second ∧
  (1 ≤ d.first.1 ∧ d.first.1 ≤ 11) ∧ 1 ≤ d.second.1 ∧ d.second.1 ≤ 3
/-- **The rule gives chains that fit and are wide enough, and the five rows of Table 2 follow it.** -/
def Rows : Prop :=
  (∀ (d : Chains) k h₀, d.ByRule k h₀ → d.Fit ∧ (deviation k h₀).1 ≤ d.dev.1 ∧ (deviation k h₀).2 ≤ d.dev.2) ∧
  ∀ r ∈ [(320, 1, Chains.mk (11, 183952503) (3, 81)), (384, 1, ⟨(11, 254385452), (3, 81)⟩), (480, 1, ⟨(11, 348636122), (3, 81)⟩),
    (480, 9, ⟨(10, 131015505), (2, 30)⟩), (480, 13, ⟨(10, 107780552), (2, 25)⟩)], r.2.2.ByRule r.1 r.2.1

/-- **Chains by the rule exist,** with lengths in range, for each scale and up to 256 surely honest signers. -/
def ChainsExist : Prop := ∀ k h₀, Scale k → 1 ≤ h₀ → h₀ ≤ 256 → ∃ d : Chains, d.ByRule k h₀

/-- **The bound with sampled noise.** The chains raise the bound of `InNumbers` by the factor `exp(T 2^-22)`, under `2^-17` nat for `T ≤ 25`. -/
def SampledNumbers : Prop := ∀ (p : Profile) (d : Chains) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) (a : ℝ),
  p.Ok → d.Fit → p.dev = d.dev → #C ≤ p.f → N.tries ≤ 2 ^ 67 → N.tests ≤ 2 ^ 65 → A.Calls h m →
  Pr (gameWith d.draw C N A) ≤ Real.exp (p.T * bits 22) *
    (bits 217 + N.tests * bits 166 + 2 ^ (0.185 + a / 1024) * max (endTerm C N (moving roundings A) h m) (bits a))

end MoulinCores
