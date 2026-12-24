import Refine.GlazeSamples.Statement.SetupRounds
/-! # What an honest pair holds after step 6, and what a party holds when toss A opens (section 5 of specs/glaze-lasting-samples.md) -/
noncomputable section
namespace Refine.GlazeSamples
open Classical Rust
open GlazeLasting (Member)
open GlazeLasting.Draws (chain)
open GlazeLasting.Setup (Agree Grows partner proves)
open GlazeLasting.Trees (grown)

namespace Keys
/-- The digits that a verifier reads from its choices. -/
def chosenDigits (choices : Common.Bytes) : ℕ → ℤ :=
  byColumn 1 fun τ => (grown.digits (depth (τ / 20)) ((choices.drop (120 * (τ / 20))).take (20 * depth (τ / 20))))[τ % 20]! + least (τ / 20)
/-- **The verifier passes** if the vectors of the prover have a value and each digit times the own secret less the long tag lies in 24 bits. -/
def Passes : Prop := ∀ [moulin_core.Ext] (o : Own) sid key j h strings p x m c listed, Agree 220 strings p → commit grown o sid key j h strings = .ok (x, m, c) →
  (Packed.readSamples 148 8207 listed).isSome → (vectors sid j).isSome →
  (Fit 24 199680 fun i => chosenDigits p.choices (i / 9984) * o.secret (i % 9984) - x.long i) →
  ∃ y, (hold grown sid j h p.choices p.strings (m ++ Packed.counters c) listed).run = some (.ok y) ∧ y.digits = chosenDigits p.choices
/-- **Key = tag + digit × value on the places**, on the samples that own lists, where digit × er - dt lies within wd. The chance that it does not is no claim. -/
def Placed : Prop := ∀ [moulin_core.Ext] sid key j h values o listed strings p x m c y, own sid j key values = some (o, listed) → Agree 220 strings p →
  commit grown o sid key j h strings = .ok (x, m, c) → (hold grown sid j h p.choices p.strings (m ++ Packed.counters c) listed).run = some (.ok y) →
  ∀ col < 20, ∀ v < 8207, |y.digits col * (chain key "er" 0 6 70400 8207)[v]! - (chain key "dt" (20 * h + col) 11 (305 * 10 ^ 6) 8207)[v]!| ≤ 47 * 10 ^ 9 →
    y.keys.table (col * 8207 + v) = x.table (col * 8207 + v) + y.digits col * values[v]!
end Keys

namespace Setup
/-- From round 11 to round 19, the place for keys is filled for each partner that has proved, and that for tags for each partner to which the party has proved. -/
def InHand {ε ω : Type} (r : Run ε ω) : Prop := 11 ≤ r.round ∧ r.round ≤ 19 → ∀ k < r.ask.N - 1, let own := r.π.place; let j := partner own k
  (∃ x ∈ r.holding[k]?, proves (Grows j own) < r.round → x.isSome) ∧ ∃ x ∈ r.proving[k]?, proves (Grows own j) ≤ r.round → x.isSome
/-- **In round 19 the places for all keys and tags are filled**, in the text. No call tests this. A start gives it and each reply keeps it. That the piece of
toss A leaves only on the step into round 19, and that only hold and commit fill these places, is read from the text. -/
def Opens : Prop := ∀ [moulin_core.Ext] (ε ω : Type) O (E : MoulinUnaided.Wire.Engine ε ω) plan G K (μ : Member) ready,
  (∀ a y count fresh z, Run.start O E ready μ a y count fresh = .ok z → InHand z.2) ∧
  (∀ (r : Run ε ω) y z, μ.Sized → Named μ r → InHand r → (r.take O E plan G K ready y).run = some (.ok z) → ∀ s ∈ z.2, s.round = r.round + 1 ∧ InHand s) ∧
  ∀ r : Run ε ω, InHand r → r.round = 19 → ∀ k < r.ask.N - 1, (∃ v, r.holding[k]? = some (some v)) ∧ ∃ p, r.proving[k]? = some (some p)
/-- **A run reaches round 1**, in the text: after a start, some reply passes. -/
def Second : Prop := ∀ [moulin_core.Ext] (ε ω : Type) O (E : MoulinUnaided.Wire.Engine ε ω) plan G K ready (μ : Member) a task count fresh m r, μ.party < a.N →
  Run.start O E ready μ a task count fresh = .ok (m, r) → ∃ y m' s, (r.take O E plan G K ready y).run = some (.ok (.send m', some s)) ∧ s.round = 1
end Setup

end Refine.GlazeSamples
