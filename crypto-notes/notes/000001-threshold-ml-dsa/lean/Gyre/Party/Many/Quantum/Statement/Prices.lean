import Gyre.Party.Many.Quantum.Statement.Claim
/-! # The bound on bytes with many records, in numbers -/
noncomputable section
namespace Gyre.Party.Many.Lifted
open Common Classical Finset Quantum
open Gyre.Engine (Setup)
open Gyre.Records (distinguisher)
open Gyre.Records.Typed.Givers (client)
open Gyre.Records.Typed.Lifted (busy spent online cross)
open Gyre.Band.Records.Lifted (banded)
open Gyre.Party.Bridge (mat suiteOf)
open scoped BigOperators

/-- Up to `2^10` places for parties, bounds up to 63, `2^24` rows, `2^64` processes and `2^30` link seeds, where one link key and equal ciphertexts have chance
`2^-250`. The adversary makes up to `2^128` queries at any depth, `2^96` classical calls, `2^55` moves and frames, and deliveries of `2^77` times nine bytes.
These give about `2^46` signatures at 17 of 25 (at about `2^9` frames each, estimated). -/
def Corner (p : Setup) (κ : Fixed) (K q d h a F G : ℕ) : Prop :=
  p.N ≤ 2 ^ 10 ∧ p.T ≤ 128 ∧ p.f ≤ 63 ∧ p.rows ≤ 2 ^ 24 ∧ p.procs ≤ 2 ^ 64 ∧ K ≤ 2 ^ 30 ∧ kemSpread κ ≤ 1 / 2 ^ 250 ∧
    cross (primitives p κ K) ≤ 1 / 2 ^ 250 ∧ q ≤ 2 ^ 128 ∧ d ≤ 2 ^ 128 ∧ h ≤ 2 ^ 96 ∧ a ≤ 2 ^ 55 ∧ G ≤ 2 ^ 55 ∧ F ≤ 2 ^ 77
/-- What the hash adds there, with equal and early link keys. At `2^96` queries in `2^96` layers it is `2^-53` for records of up to 25 members and `2^-22` for up
to 128. At `2^80` in `2^80` it is `2^-85` and `2^-54`. Caps from 26 to 127 members get the figure for 128. The hiding of session seeds gives most of the first
figure, and hash chains give most of the second (computed outside Lean). -/
def hashed (p : Setup) (q d : ℕ) : ℝ := d * q / 2 ^ (if p.T ≤ 25 then 245 else 214) + 1 / 2 ^ 100
/-- With both roots opened, the terms of links and of equal identity keys double, and those of the key grow fourfold. -/
def Sized : Prop := ∀ (p : Setup) κ K H E (win : ℝ) wide Ends (𝒜 : Adversary p) (NG N L a F G q d h : ℕ), Corner p κ K q d h a F G →
  let 𝒯 g := translatorOn κ K wide H E Ends g 𝒜
  let P := 𝔼 g, linkTerms κ K H E wide (𝒯 g) NG N; let b := 𝔼 g, keyTerms κ K H E wide (𝒯 g) NG N L
  0 ≤ b → Quantumly κ K H E win wide Ends 𝒜 NG N L a F G q d h → win ≤ 2 * max P 0 + 2 * alike p κ + 4 * b + hashed p q d
/-- The whole bound on a forgery. In the mean over the private table, let each solver have advantage at most `s` on an identity key, `c` on the KEM, `e` on the
stock signer and `m` on MLWE, and let `μ` bound the mean over `ρ`. `Corner` caps neither `NG` nor `N`, and the factor `4 NG N` costs 70 bits at `2^20` key
generations and `2^48` attempts. The factor `4 p.T K` on the KEM is `2^36.6` at 25 members and `2^39` at 128. It follows the cap on link seeds and not the
moves. A search over 256-bit keys or coins puts `s` and `c` near `2^-64` at the adversary's `2^96` queries, and near `2^-56` at the solver's own `2^100` calls
(estimates, outside Lean). Then the KEM gives `2^-27` or `2^-19` at 25 members, far above the terms of the hash, and `2^-25` or `2^-17` at 128. This is the
mildest reading. With the reads of the private table the count passes `2^101`, and the figures are `2^-17` and `2^-15`. A value of up to `2^25` field elements
is priced as one step, and lists are read at no cost, which needs a memory that can be read in superposition. In this reading a search among challenges in the `2^103` calls of a solver for the key puts `4 e` near `2^-17`. At `2^46` signatures a quantum sieve puts `4 N m` near `2^-20`, and near `2^-95` at the masks' own width (`Gyre.Own.ManyOnBytes`). Nothing is left from about `2^17` key generations on, once `4 NG d q` nears `2^225`, or once `4 p.T K d q` nears `2^256`. -/
def Total : Prop := ∀ wide (p : Setup) κ K H E Ends dec (A : Circuit p) (NG N L a F G q d h : ℕ) (s c e m μ : ℝ),
  Premises wide p κ dec L a → Corner p κ K q d h a F G → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  let π := primitives p κ K; let W := World.plain H E; let 𝒯 g := translatorOn κ K wide H E Ends g A.shadow
  let C g := client enc (mat E) (suiteOf wide) H E NG N (𝒯 g); let win := forged κ K H E wide Ends dec A.shadow NG N
  let rest := 2 * p.N * s + 4 * p.T * K * (c + π.failure) + 2 * alike p κ + hashed p q d
  0 ≤ s → 0 ≤ c → (∀ i, (𝔼 g, π.sig.euf Env.closed (Records.forger p.C (C g) i)) ≤ s) →
  (∀ t l, (𝔼 g, π.kem.cca Env.closed (distinguisher p.C (C g) t l)) ≤ c) →
  bif wide then (∀ j, (𝔼 g, W.euf65 true L (Band.toStock W L (banded enc (mat E) H E j N (𝒯 g)))) ≤ e) →
    (𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) ≤ μ → win ≤ rest + 4 * NG * (e + μ + N / 2 ^ 299)
  else (∀ j, (𝔼 g, W.euf65 true L (Online.toStock W L (online enc (mat E) H E j N (𝒯 g)))) ≤ e) →
    (∀ j τ, (𝔼 g, W.mlwe65 (Online.toMlwe W false L (online enc (mat E) H E j N (𝒯 g)) τ)) ≤ m) →
    (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) ≤ μ → win ≤ rest + 4 * NG * (e + N * (m + μ + 1 / 2 ^ 299))
/-- One large cap sets the term for hash chains for all keys. At 128 members with a bound of 63 it is void from `d q = 2^218` on. It is also void at `2^164`
classical calls with no query, where the terms of the hash in `Gyre.Party.Many.Unforgeable` are about `2^-49`. At every size the term for collisions is void at
`2^170` classical calls, where those terms are about `2^-78` for 25 members (both computed outside Lean). -/
def Large : Prop := ∀ (p : Setup) κ (K a F G q d h : ℕ), (p.T = 128 → 63 ≤ p.f →
  d * q / 2 ^ 218 ≤ chains p κ K q d h a F G ∧ 1 ≤ chains p κ K 0 0 (2 ^ 164) a F G) ∧ 1 ≤ collided p 0 0 (2 ^ 170) a F G
/-- The counts of `StaysQuantum` and `ByCircuits`: the translator's moves and calls, the private calls of the solvers for the key and for the links, which pass
`2^96`, and the signatures and decapsulations that the solvers ask for. The last two pass the usual cap of `2^64`, and stay under it for `a + G ≤ 2^48`. A private
value may be `2^25` field elements, and at 128 members the solvers for the key first draw `2^94` field elements for `2^64` processes. -/
def CountSizes : Prop := ∀ (p : Setup) κ (K q d h a F G : ℕ), Corner p κ K q d h a F G → let a' := movesOf a G; let h' := own p a F + h
  a' ≤ 2 ^ 65 ∧ h' ≤ 2 ^ 101 ∧ spent p * (a' + 2) + 5 * h' ≤ 2 ^ 103 ∧ busy p * (a' + 2) + h' ≤ 2 ^ 101 ∧ (p.T + 1) * a' ≤ 2 ^ 72 ∧
    (a + G ≤ 2 ^ 48 → (p.T + 1) * a' < 2 ^ 64)
end Gyre.Party.Many.Lifted
