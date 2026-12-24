import RangeKeys.Statement.HashedPlain
/-! # Range keys against quantum adversaries: the bounds read as numbers

The bounds sum advantages. To read one as a number, each advantage takes the bound that is assumed for all solvers of its size. For
SelfTargetMSIS, and for EUF-CMA of ML-DSA-65 identity keys, no such bound lies under the chance of a search among the challenges. For `k` quantum
calls in `d` layers this chance is estimated to lie between `d k / (4 #Ball)` and `4 d k / #Ball`. -/
noncomputable section
namespace RangeKeys.Hashed.Plain
open Common ShortLived RangeKeys.Lists Classical Finset Function

/-- **The two bounds with two prices.** Take the premises of `AtRowsQuantum` with at most `2^98` calls in all. Let `σ` bound the advantages
against EUF-CMA and SelfTargetMSIS, which hold the search, and `ε` those against MSIS and MLWE. The first bound pays `σ` for each identity
and each session, and the second for each identity and once more. -/
def Priced : Prop := ∀ (G : Setting) w (s : Sized G w) row, G.OnRow row → ∀ (size most repeats : ℕ) (pre : Bytes),
  most ≤ 2 ^ 40 → let B := book G size most pre; let X := Sampler.dealing (setting G) row repeats
  ∀ (𝒜 : Quantum.Attacker ((Rho × Mat) × (Fin B.n → G.Γ.PK)) (Move B X) Move.Reply (Forgery B)) (k d h n m t : ℕ) (σ ε : ℝ),
  𝒜.Caps Move.isHash 1 k d h → Asks 𝒜.shadow n m → d ≤ k → k + h + B.more w n m + 30000 * (most + 1) ≤ t → t ≤ 2 ^ 98 →
  let ℬ : Adversary B X := 𝒜.shadow; let W := row.widths
  let one := toRank (G := bare (bare (setting G))) (first G) (s.start ℬ)
  let all := Tight.toMany (G := bare (bare (setting G))) (first G) (s.start ℬ)
  0 ≤ ε → (∀ j, (setting G).Γ.euf World.rom.env (toEuf ℬ j) ≤ σ) → s.msis ℬ m ≤ ε →
  ((∀ j < most, World.rom.mlwe65 (toKey W (one j)) ≤ ε ∧ World.rom.stmsis65 (toSis W (one j)) ≤ σ) →
    chance ℬ ≤ (size + 1.007 * most) * σ + (1.001 + 1.007 * most) * ε + 1 / 2 ^ 83) ∧
  ((∀ j < most, Many.mlweG Many.sigma0 (Many.toKeyG W Many.sigma0 most j all) ≤ ε) →
    World.rom.stmsis65 (Many.toSisMany W most all) ≤ σ →
    chance ℬ ≤ (size + 1.003) * σ + (1.001 + 1.003 * most) * ε + 1 / 2 ^ 83)

/-- **Where the search leaves room.** The rule on searches prices a search among the challenges at about `4 d k / #Ball`, with one call for a
trial. It is read at the adversary's counts, on the premise, outside Lean, that a solver calls `H` once for each query. With this price at `2^96` calls in `2^64` layers as `σ`, `2^20` identities and `2^40` sessions, the part of `σ` in `Priced` is under `2^-23` in
the first bound and under `2^-43` in the second. These calls fit the cap of `Priced` beside `2^95` classical calls and the calls that `Met` counts.
**Where it leaves none.** Grover's search with four calls in four layers for a round succeeds with chance about `d k / (4 #Ball)`, which is an
estimate outside Lean. It passes 1 at `2^114` calls at full depth, `2^20` times it (for identities) at `2^104` calls at full depth, and `2^40` times it (for
sessions) at `2^124` calls in `2^64` layers. At these points the terms that `AtRowsQuantum` prints are still small, even at 128 places. -/
def Searched : Prop :=
  let price (k d : ℝ) : ℝ := 4 * d * k / #Ball
  let grover (k d : ℝ) : ℝ := d * k / (4 * #Ball)
  let printed (t d : ℝ) : ℝ := t ^ 3 / 2 ^ 502 + (d + 1) * t / 2 ^ 377 + 1 / 2 ^ 149 + t ^ 3 * 2 ^ 128 / 2 ^ 506 + t ^ 3 / 2 ^ 508
  ((2 ^ 20 + 1.007 * 2 ^ 40) * price (2 ^ 96) (2 ^ 64) < 1 / 2 ^ 23 ∧ (2 ^ 20 + 1.003) * price (2 ^ 96) (2 ^ 64) < 1 / 2 ^ 43 ∧
    ∀ (G : Setting) size most pre n m, G.N ≤ 128 → G.Λ ≤ 2 ^ 13 → size ≤ 2 ^ 20 → most ≤ 2 ^ 40 → n ≤ 2 ^ 64 → m ≤ 2 ^ 10 →
      2 ^ 96 + 2 ^ 95 + (book G size most pre).more 2002 n m + 30000 * (most + 1) ≤ 2 ^ 98) ∧
  (1 < grover (2 ^ 114) (2 ^ 114) ∧ printed (2 ^ 114) (2 ^ 114) < 1 / 2 ^ 35) ∧
  (1 < 2 ^ 20 * grover (2 ^ 104) (2 ^ 104) ∧ printed (2 ^ 104) (2 ^ 104) < 1 / 2 ^ 65) ∧
  (1 < 2 ^ 40 * grover (2 ^ 124) (2 ^ 64) ∧ printed (2 ^ 124) (2 ^ 64) < 1 / 2 ^ 5)
end RangeKeys.Hashed.Plain
