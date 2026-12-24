import Freshet.Statement.Reduction
/-! # Freshet: the forgery bound of the views game

The forgery bound of the finalization from two votes, over the views game, in two steps. It is the part of the design's
Theorem 1 that follows the dealing: that theorem adds the forgery of identity signatures (`n_id` times EUF-CMA), the
hashes of the dealing and its links (`ε_hash`, `ε_link`), `U ε_seed` for lazy lots, `2^-241` a call for the salts of leaves, and the test of degree's term
(`2^-269` a call in the design; the game of the dealing,
`Freshet.Dealing`, pays three times that, `2^-268` at `N = 128`, in `RowsConsistent`), which that game states; its
joined theorem (`Dealing.Joint`) rests on this file's `Reduces` and on one of the core's two bounds.

* `Reduces`: a forger of the views game wins at most as often as the reductions `toCore κ`, one for each key, win the
  one-signer core with consent at the answer, plus `lockLoss`. The loss pays for the locks: a call of `G` that holds an
  element of a lock at its true value before the lock opens (Lemma 3 says each such element is uniform given the view,
  so a call finds it with chance `1/|F|`), multipliers that collide in a view, a second input that meets an honest check (at most `Q/2^256`, charged as `Q/2^255`), and
  colliding digests.
* `Unforgeable` puts `Core.BoundAnswer` under it, which rests on one signer of `ShortLived` and so on ML-DSA-65's own
  MLWE and SelfTargetMSIS.

`ReducesNotarize` and `UnforgeableNotarize` are the same with consent at the notarize vote, where the core's bound has
no guess of a slot. They are weaker claims, not stronger ones: fewer than `D` honest notarize votes is a smaller set of
wins, and a notarization gives no finality; their figures look better only because no slot is guessed. Calls are counted as moves of the adversary: `qH` of `H`, `qG` of `G` and `qV` requests for votes.
An honest notarize vote calls `G` at most `N + 3` times and a finalize vote at most `2N + 4` times, and the reduction
reads at most two more values a vote; `gCalls` counts `2N + 8` a vote, and `N U` for the parties' tables (one digest
for each honest party and key), so `Q` covers collisions of `tab` too.

**Figures at the rows**, for `U = 2^20` keys and `2^128` calls: the term of MLWE carries the factor `(cap + 1) U` and
gives 151.0 bits where the proof in proofs/freshet.md gives 161.0 (SelfTargetMSIS gives 156.3), from the stock key's 181.0 and 186.3
(security/margins.md, column Core), and the terms of the budget in `Core.BoundAnswer` give `2^-130` in all where Table 3 of proofs/freshet.md has `2^-148`
(`Core` says why). The core's second bound, `Core.Late.Bound`, pays MLWE once (161.0 bits) and the
budget once. `Unforgeable` here rests on `Core.BoundAnswer`, and the joined theorem has a form on each bound.

**What the statement leaves out**, beside the dealing: the core's reduction to MLWE (`toKey`) draws continuous Gaussians
exactly, its SelfTargetMSIS is the form with two calls of `H`, and no form counts running time or quantum calls. The
reduction's table of `G` (`tabHost`) is not pointwise in the sense of `Common`'s tools, which its proof handles on its
own. Sessions that overlap share one run of this game (`Dealing.Statement.Reduction`). The sessions of a new committee
would pay `lockLoss` again. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function

variable (St : Setting)
/-- The loss of the locks for `Q` calls of `G` in all. -/
def lockLoss (Q : ℕ) : ℝ :=
  2 * Q / Fintype.card St.F + (Q : ℝ) ^ 2 / (Fintype.card St.F : ℝ) ^ 2 + Q / 2 ^ 255 + (Q : ℝ) ^ 2 / 2 ^ 512
/-- The calls of `G` that the loss counts: the adversary's, those of honest votes and of the reduction, and the digests
of the honest parties' tables. -/
def gCalls (qG qV : ℕ) : ℕ := qG + (2 * St.N + 8) * qV + St.N * St.U

/-- **The views reduce to the core, with consent at the finalize vote.** -/
def Reduces : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (qG qV : ℕ), St.Valid →
  (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  chance St fewFinal 𝒜 ≤
    ∑ κ ∈ range St.U, Core.chance St.S Core.consentAnswer (toCore κ 𝒜) + lockLoss St (gCalls St qG qV)

/-- **The views reduce to the core, with consent at the notarize vote.** -/
def ReducesNotarize : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (qG qV : ℕ), St.Valid →
  (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  chance St fewNotarize 𝒜 ≤
    ∑ κ ∈ range St.U, Core.chance St.S Core.consentBind (toCore κ 𝒜) + lockLoss St (gCalls St qG qV)

/-- **The forgery bound.** A forger that fewer than `D` honest finalize votes allowed wins at most as often as the sum, over the
keys, of the core's bound at the reduction `toCore κ`, plus the loss of the locks. Each term of the core's bound is
an advantage of an explicit reduction against ML-DSA-65's own MLWE or SelfTargetMSIS, or a statistical term. -/
def Unforgeable : Prop := ∀ (St : Setting) (W : Widths) (eS μ e δ : ℝ), St.Valid → St.S.Fit W eS μ → 0 ≤ e →
  Core.ImageNear St.S e δ → 0 ≤ δ → ∀ (o₀ : St.S.Off) (𝒜 : Adversary St) (qH qG qV : ℕ),
  (∀ a, (𝒜 a).Calls Move.isH qH) → (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  chance St fewFinal 𝒜 ≤ ∑ κ ∈ range St.U,
    (Core.shortBound St.S W eS μ (qH + 4 * qV) (Core.embed o₀ (toCore κ 𝒜)) +
      ∑ n ∈ range St.S.cap, ((1 + e) * Core.shortBound St.S W eS μ (qH + 4 * qV) (Core.embedAt o₀ n (toCore κ 𝒜)) + δ) +
      (St.S.cap + 1) * (Core.overBudget St.S + Core.small St.S (qH + 4 * qV))) +
    lockLoss St (gCalls St qG qV)

/-- **The forgery bound with consent at the notarize vote.** The same bound with no guess of a slot, for the weaker
rule of consent. -/
def UnforgeableNotarize : Prop := ∀ (St : Setting) (W : Widths) (eS μ : ℝ), St.Valid → St.S.Fit W eS μ →
  ∀ (o₀ : St.S.Off) (𝒜 : Adversary St) (qH qG qV : ℕ),
  (∀ a, (𝒜 a).Calls Move.isH qH) → (∀ a, (𝒜 a).Calls Move.isG qG) → (∀ a, (𝒜 a).Calls Move.isVote qV) →
  chance St fewNotarize 𝒜 ≤ ∑ κ ∈ range St.U,
    (Core.shortBound St.S W eS μ (qH + 4 * qV) (Core.embed o₀ (toCore κ 𝒜)) +
      Core.overBudget St.S + Core.small St.S (qH + 4 * qV)) +
    lockLoss St (gCalls St qG qV)
end Freshet.Views
