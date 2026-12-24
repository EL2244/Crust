import Gyre.Records.Quantum.Statement.Claims
/-! # The terms of the bound in numbers, and the laws of the format

`p.T` and `p.f` are caps on the size and the bound of all committees, and `p.N` counts all parties. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Classical Finset Quantum
open Gyre.Engine (Setup gyre)
open Gyre.Keyed (Digest)
open scoped BigOperators

/-- Up to `2^10` parties, committees of up to 25 members with bounds up to 8, `2^24` rows (each batch that the code takes fits), `2^64` processes and `2^30` link keys, where equal keys and
equal ciphertexts have chance `2^-250`. The adversary makes up to `2^96` queries at any depth, `2^96` classical calls and `2^60` moves. -/
def Corner (p : Setup) (π : Primitives) (q d h a : ℕ) : Prop :=
  p.N ≤ 2 ^ 10 ∧ p.T = 25 ∧ p.f = 8 ∧ p.rows ≤ 2 ^ 24 ∧ p.procs ≤ 2 ^ 64 ∧ π.seats = 25 ∧ π.slots ≤ 2 ^ 30 ∧ π.clash ≤ 1 / 2 ^ 250 ∧
    cross π ≤ 1 / 2 ^ 250 ∧ q ≤ 2 ^ 96 ∧ d ≤ 2 ^ 96 ∧ h ≤ 2 ^ 96 ∧ a ≤ 2 ^ 60
/-- On the ideal service the bound `b` on the online games doubles and gains `2^-60`. Hiding of 256-bit keys leads among the terms of the oracle. The
terms of the identity signatures and the KEM come on top (`Total`). -/
def Priced : Prop := ∀ (p : Setup) (π : Primitives) (q d h a : ℕ), Corner p π q d h a →
  let e₁ := collisions p q d h a; let x := 2 * √((d : ℝ) * q / 2 ^ 256); let e₃ := chains p π q d h a
  (e₁ ≤ 1 / 2 ^ 205 ∧ x ≤ 1 / 2 ^ 31 ∧ e₃ ≤ 1 / 2 ^ 120) ∧ ∀ b, 0 ≤ b → rooted p π a e₁ x (h / 2 ^ 256) e₃ b ≤ 2 * b + 1 / 2 ^ 60
/-- The whole bound at the same sizes. Let each solver have advantage at most `s` on an identity key, `c` on the KEM, `e` on the stock signer and `m` on
MLWE, and let `μ` bound the mean over `ρ`. Then `s` comes once for each party, `c` and the chance of a failure once for each of `50 * 2^30` links, `e` comes
`2 NG` times and `m` comes `2 NG N` times. A solver makes the adversary's `2^96` queries, so a search over 256-bit keys or coins puts `s` and `c` near `2^-64`
(an estimate, outside Lean). Then the links give `2^-28` and the identity keys `2^-54`. The number of links follows the cap on link keys
and not the moves. `Corner` caps neither `NG` nor `N`. The factor `2 NG N` on `m` and `μ` costs 85 bits at `2^20` keys and `2^64` attempts. At these queries a search among challenges puts `2 e` near `2^-32`, which passes the links from `2^4` keys on, and near `2^-27` in the `2^98.8` calls that `Joins` counts.
A quantum sieve puts `m` near `2^-75`, so its terms pass the links from `NG N = 2^45` on and 1 from `2^74` on. At the masks' own width (`Gyre.Own.ManyTyped`) the 85 bits leave `2^-65` (all estimates, outside Lean). -/
def Total : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E
  (A : Quantum.Attacker (Public p.N π) (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) (Digest × Bytes × Sig)) (NG N L a q d h : ℕ) (s c e m μ : ℝ),
  Corner p π q d h a → Function.Injective enc → 6 ≤ L → A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let B := Givers.client enc mat gyre H E NG N A.shadow; let F g := online enc mat H E g N A.shadow
  0 ≤ s → 0 ≤ c → 0 ≤ e → 0 ≤ m → 0 ≤ μ → (∀ i, π.sig.euf Env.closed (forger p.C B i) ≤ s) → (∀ t b, π.kem.cca Env.closed (distinguisher p.C B t b) ≤ c) →
  (∀ g, W.euf65 true L (Online.toStock W L (F g)) ≤ e) → (∀ g τ, W.mlwe65 (Online.toMlwe W false L (F g) τ) ≤ m) →
  (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) ≤ μ →
  chance p.C False B ≤ 2 ^ 10 * s + 50 * 2 ^ 30 * (c + π.failure) + 2 * NG * (e + N * (m + μ + 1 / 2 ^ 299)) + 1 / 2 ^ 60
/-- The term for hash chains follows the caps on committees, so one large committee sets it for all keys. Against `2^96` queries in `2^96` layers it is at least
`2^-36` at 128 members with bound 42 and `2^-26` with bound 63. It is void at 155 members with bound 77 and at 168 members with bound 55. -/
def Large : Prop := ∀ (p : Setup) (π : Primitives) (q d h a : ℕ), let e₃ := chains p π q d h a
  4 * (d * q) * Late.share p ≤ e₃ ∧ (2 ^ 96 ≤ q → 2 ^ 96 ≤ d → (p.T = 128 → p.f = 42 → 1 / 2 ^ 36 ≤ e₃) ∧ (p.T = 128 → p.f = 63 → 1 / 2 ^ 26 ≤ e₃) ∧
    (p.T = 155 → p.f = 77 → 1 ≤ e₃) ∧ (p.T = 168 → p.f = 55 → 1 ≤ e₃))
/-- Upper bounds on the same term, with the other sizes of `Corner`: `2^-59` at 100 members with bound 33, and `2^-33` at 128 members with bound 42. -/
def Middle : Prop := ∀ (p : Setup) (π : Primitives) (q d h a : ℕ), p.N ≤ 2 ^ 10 → p.rows ≤ 2 ^ 24 → q ≤ 2 ^ 96 → d ≤ 2 ^ 96 → h ≤ 2 ^ 96 → a ≤ 2 ^ 60 →
  (p.T = 100 → p.f = 33 → chains p π q d h a ≤ 1 / 2 ^ 59) ∧ (p.T = 128 → p.f = 42 → chains p π q d h a ≤ 1 / 2 ^ 33)
/-- The format of the typed party meets the laws of the late game, and it takes each job on records that their keys name. -/
def Lawful : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] mat (pub : Public p.N π), let F := format mat pub
  (∃ names, F.Ok names 7 (2 * (p.f + 1) * (p.T + 1) ^ 2 + 4)) ∧ ∀ (c c' : Sheet π) a w B n, F.good (.keygen (c.seated pub, none, n)) ∧
    F.good (.sign (c.seated pub, none, 0) a w B) ∧ F.good (.reshare (c.seated pub, some (c'.seated pub), n) a)
end Gyre.Records.Typed.Lifted
