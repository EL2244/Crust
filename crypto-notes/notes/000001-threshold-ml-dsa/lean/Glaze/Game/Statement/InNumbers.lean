import Glaze.Game.Statement.Streams

/-! # Glaze: the bound in numbers

`ClosedPrinted` at one set of caps, so that only advantages are left as letters. `ClosedPrinted` gives the terms for other counts. Here `2⁻⁶³` joins a term in work, `2^-191.8`
for each call, with terms for each run or pool, `2^-129.7` in sum. The model and its limits are those of `Statement/Closed`, `All` and `Streams`.

**The code.** The three draws of a signer are the programs of the code. The dealer and the order of the tape of Commit are not the code's, and no run with these
programs is shown to sign. The one premise is `Starts`, on 21 bits of the starting values of Newton's steps. No claim of this folder shows it of the code, and one build serves all
honest parties.

**Work.** The caps bound statistical terms and hash calls, and not the work of the solvers. A solver draws about `2³³` entries for a call of the engine's oracle `G`,
which is `2²¹³` at the cap, and a whole answer for a call of a stream, whose size has no cap. So the lattice terms have content only at fewer calls of `G`.
`Statement/Parted` has the same bounds for solvers that draw one part for a call. -/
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
/-- **The bound in numbers.** At `q + 2²³ (qM + 1) + 2¹⁷ Qa ≤ 2¹²⁸` for `q` calls of Glaze's oracles and `qM/2` moves that call no oracle, `2⁷²` attempts and
messages, `2⁶⁴` answered blocks, runs and first steps of pools, `2¹⁸⁰` calls of `G`, 256 deals
and tags of 256 bits. The factor is under `2^1.2`. -/
def InNumbers : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let D : Draws Γ.ρ Γ.R := (programs ρ (.printed ρ reciprocal root)).draws
  ∀ oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model D oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let B := solver C n Qr U j (D.recast (All.unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + engineAdvantages r A m q + 1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (2 ^ 128 + 2 ^ 94)
/-- **The same on streams.** The parties read their private values from streams at fresh seeds, by the reader `tries` of `Statement/Streams`. -/
def OnStreams : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let P : Routine Γ.ρ Γ.R := programs ρ (.printed ρ reciprocal root)
  ∀ oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
    (A : OnWire.Attacker (Streams.seededModel (Streams.tries P) oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  let B := solver C n Qr U j (P.draws.recast (Streams.unstreamed (Streams.unseeded C (OnWire.reduce r A))))
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + 2⁻¹ ^ 127 + engineAdvantages r A m q +
    1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199)) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (2 ^ 128 + 2 ^ 94)

end Glaze.Game
