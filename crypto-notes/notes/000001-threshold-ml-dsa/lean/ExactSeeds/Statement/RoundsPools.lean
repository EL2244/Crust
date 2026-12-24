import ExactSeeds.Statement.RoundsViewsRuns
/-! # Batches in rounds: output at the pools of the specification

The stocks of `Statement.RoundsViewsRuns` have margins for `2⁻⁷⁰`. Algorithm 5 of specs/yedoma.md takes smaller pools, of `L_q(n)` lines for `n`
places of nonces and `L_p(n)` lines for `n` digits. The claims below have the nonce lines of one such pool for all new parts. The model keeps a
stock of digit lines for each use, so each of the six has `L_p` of its own need, where the specification has one pool for all uses.
`SlotBatch.Statement.Pools` has that pool. -/
noncomputable section
namespace ExactSeeds.Batch
open Classical Finset Common Protocol
open Completes (Session expected cappedPass)
open LowerBounds.Exact (fixedHash)

/-- `L_q(n)`, which is `long_lines` in code/yedoma/src/layout.rs. -/
def longLines (n : ℕ) : ℕ := ((n + n.sqrt) * 8380417 + (7 * 2 ^ 20 - 1)) / (7 * 2 ^ 20)
/-- `L_p(n)`, which is `short_lines` there. -/
def shortLines (n : ℕ) : ℕ := if n = 0 then 0 else ((n + n.sqrt + 2) * 1021 + 959) / 960
/-- The request makes at most 64 parts of each kind, and the stocks have the lines of pools for all of them. -/
def Pooled {N : ℕ} (G : Program N) (r : BatchReq N) : Prop := (∀ P, made r P ≤ 64) ∧
  longLines (768 * r.kept + 512 * r.fresh) ≤ G.lines r ∧ ∀ u, shortLines ((G.lay u.1).slots * made r u.1) ≤ G.digits r u
/-- **Output.** `Output` at the design's slots, with pools in place of the stocks and the chance `1/25`. -/
def OutputAtPools : Prop := ∀ (N : ℕ) (G : Program N) (s : Start G) (m : ℕ), G.Sound → G.slots = design → Names s.b s.r m → Pooled G s.r →
  short G s.b s.r m ≤ 1 / 25 ∧ ∀ rule, Picks G s rule →
    (do let ξ ← draw G s.r; pure (Run.opened ⟨s, ξ, ← rule ξ⟩)).toOuterMeasure {o | ¬ o.UpTo G s.b s.r m} ≤ 1 / 25
/-- **A run on the first `m` attempts of a batch** gives a signature with positive chance, and with a gate for each attempt its outcome lies
within `1/25` of the standard's loop of `m` passes, in which a pass also fails if a part overflows. -/
def SignsAtPools : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (k m g : ℕ) (e : Entering Δ), Honest C s x (x.first k g) e → Γ.σ = design →
    Pooled G (x.first k g) → 0 < m → m ≤ k → 0 < g → k ≤ cap →
  let got := outcome H C cap a s (sign H C · x k m g e)
  0 < got.toOuterMeasure {o | o.1 ≠ none} ∧
  (m ≤ g → statDist got (expected H a s x.msg fun mu => firstSome (cappedPass (fixedHash H) Γ.σ a.2 s mu) m) ≤ 1 / 25)
/-- **A carried part.** The outcome lies within `2/25` of the outcome on a carried part over the ideal preparation. -/
def CarriedAtPools : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Program Γ.N) (Δ : Dealing G) (C : Finset (Fin Γ.N)) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ Δ.rule) (e e' : Entering Δ), Honest C s x (x.first 1 1) e → e'.True (second x) →
    Γ.carry = true → 2 ≤ cap → Γ.σ = design → Pooled G (x.first 1 1) → Pooled G (second x) →
  statDist (outcome H C cap a s (signCarried H C · x e e')) (Completes.outcome H C cap a s (Completes.signCarried H C · x)) ≤ 2 / 25
end ExactSeeds.Batch
