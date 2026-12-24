import Ml87.Glaze.Game.Statement.Streams
-- A copy of `Glaze.Game.Statement.InNumbers` at the constants of ML-DSA-87.
/-! # Glaze: the bound in numbers

`ClosedPrinted` at one set of caps, so that only advantages are left as letters. `ClosedPrinted` gives the terms for other counts. Here `2⁻⁶³` joins a term in work, about
`2^-191.7` for each call, with terms for each run or pool, about `2^-129.6` in sum. The argument at 192 bits and the engine set these terms, so they are no smaller than
at ML-DSA-65 and the bound does not reach category 5. The model and its limits are those of `Statement/Closed`, `All` and `Streams`.

**The code.** The three draws of a signer are hand copies of the code's programs, with no tie to the code at this set. The dealer and the order of the tape of Commit are not the code's, and no run with these
programs is shown to sign. The one premise is `Starts`, on 21 bits of the starting values of Newton's steps. No claim of this folder shows it of the code, and one build serves all
honest parties.

**Work.** The caps bound statistical terms and hash calls, and not the work of the solvers, who draw a whole answer for one call. This is about `2³³` entries for the engine's
oracle `G`, up to `2^33.8` draws and `2^41.9` additions for an oracle of the deal (at 17 of 25), `2^33.1` to `2^39.4` bytes for the tape of tries of Commit (at 3 to 228 attempts a block), and
a size with no cap for the stream of Pool1. So a call can cost 33 to 42 bits of work or more, beside the 0.67 bit on the advantage. For scale, read an advantage against MLWE as this work, at one gate for an entry or an addition, over
the estimate of `2^242.8` gates for the narrower key (security/margins.md). Then `2¹²⁷` calls for a deal give about `2⁻⁷⁴`. Calls of `G` pass `2⁻⁶³` from about `2¹⁴⁷` calls on, and give about `2⁻³⁰`
at the cap of `2¹⁸⁰` (computed). At `2⁴⁸` gates for a whole answer of `G` these read `2¹³²` and `2⁻¹⁵`. So the lattice terms lie under `2⁻⁶³` only at fewer than
about `2¹⁴⁷` calls of `G`, and on streams only for pools of bounded size.
`Statement/Parted` has the same bounds for solvers that draw one part for a call, where a call for a whole value of `G` keeps its cost. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine

open MoulinUnaided.EngineWire (naming guesses) in
/-- The advantages in the terms of the engine and its channels: `8192 + 262 r` against ring-LWE and module-LWE, at the instances of `MoulinUnaided/Statement/Engine`, those for
hiding with the engine's factor, one against the PRF under all keys and one against the hash. Each bracket is a term less its part that is no advantage. -/
def engineAdvantages {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} (r : ℕ)
    (A : OnWire.Attacker M Φ) (m q : ℕ) : ℝ := let K := (draw (M := M)).after layout; let ν := naming OnWire.limits (setup Γ C R)
  (MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (OnWire.compile A) - 128 * ν.cover.card / 2 ^ 294) +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (OnWire.compile A) - r * 2 ^ (-135 : ℝ)) +
    (OnWire.cost (rules r) ((rest C R M).after layout) A m q - guesses Φ m q)
/-- **The bound in numbers.** At `q + 2²³ (qM + 1) + 2¹⁸ Qa ≤ 2¹²⁸` for `q` calls of Glaze's oracles and `qM/2` moves that call no oracle, `2⁷²` attempts and messages, `2⁶⁴` answered blocks, runs and first steps of pools, `2¹⁸⁰` calls of `G`, 256 deals
and tags of 256 bits. The factor on `hardness` is under `2^0.67`, and at `T < N` the step to the grid adds up to 0.04 bit inside it. -/
def InNumbers : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let D : Draws Γ.Δ Γ.R := (Γ.Δ.code reciprocal root).draws
  ∀ oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model D oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let B := solver C n Qr U j (D.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + engineAdvantages r A m q + 1.0003 * (2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (2 ^ 128 + 2 ^ 94)
/-- **The same on streams.** The parties read their private values from streams at fresh seeds, by the reader `tries` of `Statement/Streams`. -/
def OnStreams : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let P : Routine Γ.Δ Γ.R := Γ.Δ.code reciprocal root
  ∀ oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
    (A : OnWire.Attacker (Streams.seededModel (Streams.tries P) oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let B := solver C n Qr U j (P.draws.recast (Streams.unstreamed (Streams.unseeded C (OnWire.reduce r A))))
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + 2⁻¹ ^ 127 + engineAdvantages r A m q +
    1.0003 * (2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (2 ^ 128 + 2 ^ 94)

end Glaze.Game
