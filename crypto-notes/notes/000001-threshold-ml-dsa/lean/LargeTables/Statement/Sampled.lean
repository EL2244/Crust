import LargeTables.Statement.Claims
import MoulinTables.Statement.Sampled

/-! # Frazil for large groups: noise from a finite table

In the other files a member of a panel draws its noise exactly. Here both parts come from Moulin's chains of table draws on the grid 2^17, and are
rounded (step 6 in the proof of Theorem 7 of proofs/frazil-large.md). The key may also come from another distribution, with values that show
beside it, if their joint masses are at most a factor above those of a stock key beside values that read no key.

These values are drawn at the start, before the adversary acts, and read neither ρ nor t. The messages of key generation are in Programs.

The factor exp 2^-88.4 for a party and an attempt holds for all chains that fit. The bytes that a sampler reads are uniform and unseen, and the forger
still draws exactly. -/
noncomputable section
namespace LargeTables
open Common Common.KeyOnly Finset Function Classical Moulin.Sampler
open MoulinTables (Name Row Shares Shift rounded ChainsFit)
open MoulinCores (width Picked bits)

/-- The chains (m; a) of the two parts. -/
abbrev Chains := MoulinCores.Chains
/-- The exact noise around q a/2^17, with the deviations σ and the move δ. -/
def exactNoise (σ : ℝ × ℝ) (a : Shares) (δ : Shift) : PMF Pair := indep₂
  (fun i => (a.1 i).elim (pure 0) fun a => gauss σ.1 (q * a / 2 ^ 17 + δ.1 i)) fun i => (a.2 i).elim (pure 0) fun a => gauss σ.2 (q * a / 2 ^ 17 + δ.2 i)
/-- The sampler. -/
def drawn (d : Chains) (a : Shares) : PMF Pair :=
  indep₂ (fun i => (a.1 i).elim (pure 0) (rounded 17 d.first)) fun i => (a.2 i).elim (pure 0) (rounded 17 d.second)
/-- The deviations that the chains give. -/
def devs (d : Chains) : ℝ × ℝ := (width d.first / 2 ^ 17, width d.second / 2 ^ 17)
/-- The moves -u/2^17, for uniform integers u of 17 bits around 0. -/
def roundings : PMF Shift := do
  let u ← boxInt 5 (-2 ^ 16) (2 ^ 17 - 1); let v ← boxInt 6 (-2 ^ 16) (2 ^ 17 - 1)
  pure (fun i => -(u i : ℝ) / 2 ^ 17, fun i => -(v i : ℝ) / 2 ^ 17)
/-- The sampler ν has masses of at most F times those of a move from μ followed by the exact draw. -/
def Under (σ : ℝ × ℝ) (ν : Shares → PMF Pair) (μ : PMF Shift) (F : ℝ) : Prop := ∀ a, RatioLe (.ofReal F) (ν a) (μ.bind (exactNoise σ a))
/-- **The noise,** for deviations of 3 or more, which a profile in bounds has. -/
def Noise : Prop := ∀ d : Chains, ChainsFit d → 3 ≤ (devs d).1 → 3 ≤ (devs d).2 → Under (devs d) (drawn d) roundings (Real.exp (bits 88.4))
/-- **Chains by the rule of proofs/serac-keys.md exist and fit,** for 1 to 256 honest members of a panel. The proof of Theorem 7 in proofs/frazil-large.md asks for 140. -/
def ChainsExist : Prop := ∀ h₁ h₂ : ℕ, 1 ≤ h₁ → h₁ ≤ 256 → 1 ≤ h₂ → h₂ ≤ 256 → ∃ d : Chains, ChainsFit d ∧
  Picked (2 ^ 17 * √((Row.three.smooth₁ + 32 * 1183 ^ 2) / h₁)) d.first ∧ Picked (2 ^ 17 * √((Row.three.smooth₂ + 1200 ^ 2) / h₂)) d.second

variable {p : Profile} {W : Type} (ν : Shares → PMF Pair) (C : Finset p.Party) (Q : ℕ)
/-- The shares of party j at the attempt a. -/
def Split.shares (s : Split p) (a : Name) (X : Name → Pair) (j : p.Party) : Shares :=
  (fun i => if j ∈ p.wide a i then some (s.share₁ X j i).val else none, fun i => if j ∈ p.narrow a i then some (s.share₂ X j i).val else none)
/-- The answers of the vault if the members draw by ν. Only the draws on panels count, and the moves that a commit names are not read. -/
def Vault.sampled (key : Key) : (x : Ask p) → Vault p → PMF (x.Reply × Vault p)
  | .commit a C split, V => do
    let y ← each p.N fun j => if j ∈ C then pure 0 else ν (split.shares a V.nonces j)
    pure ((modq (fun i => ∑ j ∈ p.wide a i, (y j).1 i) - V.masks a, modq (fun i => ∑ j ∈ p.narrow a i, (y j).2 i) + key.1.2.app (V.masks a)), V)
  | x, V => Vault.answer key x V
/-- The game with the sampler, on a key and shown values from start. -/
def gameShown (start : PMF (Key × W)) (A : W → Adversary p (Bytes × Sig)) : P Prop := do
  let (key, w) ← sample start
  let (((msg, s), B), _) ← (around C Q (A w)).serve
    (fun | .inl x, V => (·, V) <$> call x | .inr x, V => sample (Vault.sampled ν key x V)) {}
  pure ((← accepts call 55 key.pub.pk msg s) ∧ B.key ≠ none ∧ msg ∉ B.signed)
/-- The adversary against exact noise. It names moves drawn from μ at each commit. -/
def moving {α : Type} (μ : PMF Shift) (A : Adversary p α) : Adversary p α :=
  let ask := call (R := Two (fun _ => Out) (Call.Reply (p := p)))
  A.via fun
    | .inr (.commit a s) => do
      let δ ← sample (each p.N fun _ => μ); ask (.inr (.commit a { s with move₁ := fun j => (δ j).1, move₂ := fun j => (δ j).2 }))
    | x => ask x
/-- A stock key beside values that read no key. -/
def beside (fake : PMF W) : PMF (Key × W) := do pure (← ideal Stock.key, ← fake)

/-- **A sampler costs its factor for each holder and attempt, and the start costs its factor once.** The counts of calls stay. With exact noise and a stock
key the game is that of Signers, for an adversary whose moves are set to zero. -/
def Shown : Prop := ∀ (p : Profile) (W : Type) (C : Finset p.Party) (Q : ℕ),
  (∀ (ν : Shares → PMF Pair) (μ : PMF Shift) (F F₀ : ℝ) (start : PMF (Key × W)) (fake : PMF W) (A : W → Adversary p (Bytes × Sig)),
    Under p.dev ν μ F → RatioLe (.ofReal F₀) start (beside fake) →
    Pr (gameShown ν C Q start A) ≤ F₀ * F ^ (Q * p.N) * Pr (game C Q (moving μ (sample fake >>= A))) ∧
    ∀ h m g, (∀ w, (A w).Calls h m g) → (moving μ (sample fake >>= A)).Calls h m g) ∧
  ∀ (fake : PMF W) (A : Adversary p (Bytes × Sig)),
    Pr (gameShown (exactNoise p.dev · 0) C Q (beside fake) fun _ => A) = Pr (game C Q (moving (pure 0) A))

end LargeTables
