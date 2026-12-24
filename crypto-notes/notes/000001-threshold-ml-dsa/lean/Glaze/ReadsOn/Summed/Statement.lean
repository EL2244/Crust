import Glaze.Game.Quantum.Statement.Closed
import Glaze.Game.Quantum.At228.Quantum.Statement.Closed
import Fips204.ReadsOn.Parts.Statement
/-! # Glaze on real messages where SampleInBall reads on, for quantum adversaries

The bounds in numbers hold for each game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`), with the argument at 192 bits and at 228. The oracles are those of
the protocol and the engine's hash G. -/
noncomputable section
namespace Glaze.Game.Quantum.Tossing.ReadsOn
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine _root_.ReadsOn
open MoulinUnaided.EngineWire (Suite)

section
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)}
/-- The game of `OnWire.forgery`, with G as an oracle (`AllPlayed`), has the model's chance, and A wins each game that follows it with chance at most x. -/
def Wins (H : HashAt P.ν) (r : ℕ) (A : OnWire.Attacker M Φ) (x : ℝ) : Prop := let L := gameLayer Φ (rules r) ((rest C R M).after layout)
  (Parts.closed P.ν L).chance A = OnWire.forgery r A ∧ WithinGames (Parts.closed P.ν L) (Parts.left H L.ν) isHashed A x
end
/-- The game's own calls of all oracles, for k deals, Qa attempts and l moves. -/
def calls (Γ : Setting) (k Qa l : ℕ) : ℕ := k * 2 ^ (Γ.ρ.N + 2) + 2 ^ 17 * Qa + (2 ^ 22 + 2 ^ 11) * (l + 1)
/-- The place of H among the oracles of the protocol. -/
def hash {Γ : Setting} (D : Draws Γ.ρ Γ.R) (oneKey : Bool) (k : ℕ) : HashAt (All.protocol D oneKey k).ν :=
  ⟨(· matches .inl (.inl _)), fun | .inl (.inl _), o => o | _, _ => 0, fun | .inl (.inl _), _ => PMF.map_id _ | .inl (.inr _), e | .inr _, e => nomatch e⟩
/-- The step, for classical and quantum adversaries with l moves that call no oracle. -/
def Step : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) r (A : OnWire.Attacker (All.model D oneKey k n Qr) Φ)
  (v : Gains) (l : ℕ), Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 → v.Bounds isHashed A → (∀ x, Law.Calls OnWire.isMove (A x) l) →
  Wins (hash D oneKey k) r A (OnWire.forgery r A + max 0 (v.search 1 (calls Γ k n.Qa l) (1 / 2 ^ 425)))
/-- The bound of `Tossing.ClosedSummed`, with `Summed` written out. -/
def Summed : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs 0 0; let P : Routine Γ.ρ Γ.R := programs ρ (.printed ρ reciprocal root)
  ∀ oneKey C R Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
    (𝒜 : Networked (All.model P.draws oneKey 256 n Qr) Φ V) q d h l m, C ⊆ U.1 → AllCounts 𝒜 q d h l → Mailed (Networked.plays 𝒜 ν) m →
  q ≤ 2 ^ 96 → d ≤ 2 ^ 64 → h + 520 * l ≤ 2 ^ 96 → l ≤ 2 ^ 72 → m ≤ 2 ^ 72 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A := Networked.plays 𝒜 ν
  let z := advantageRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))
  Wins (hash P.draws oneKey 256) r A (allAdvantages r A + 1.0003 * (z ^ 2 + 2 * (1.32 / 2 ^ 15) * z) + (2 ^ (-29.2 : ℝ) + 2⁻¹ ^ 100) +
    (Gains.quantum q d h).search 1 (calls Γ 256 Qa l) (1 / 2 ^ 425))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k y o, o ∈ (hash D oneKey k).short (.inl (.inl y)) ↔ o ∈ Fips204.LongBall.short
end Glaze.Game.Quantum.Tossing.ReadsOn

namespace Glaze.Game.At228.Quantum.Tossing.ReadsOn
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine _root_.ReadsOn
open MoulinUnaided.EngineWire (Suite)
open Game.Quantum.Tossing (isHashed)
open Game.Quantum.Tossing.ReadsOn (Wins calls)

/-- The place of H among the oracles of the protocol. -/
def hash {Γ : Setting} (D : Draws Γ.ρ Γ.R) (oneKey : Bool) (k : ℕ) : HashAt (All.protocol D oneKey k).ν :=
  ⟨(· matches .inl (.inl _)), fun | .inl (.inl _), o => o | _, _ => 0, fun | .inl (.inl _), _ => PMF.map_id _ | .inl (.inr _), e | .inr _, e => nomatch e⟩
/-- The step, for classical and quantum adversaries with l moves that call no oracle. -/
def Step : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k C R (n : Numbers) Qr (Φ : Suite (setup Γ C R)) r (A : OnWire.Attacker (All.model D oneKey k n Qr) Φ)
  (v : Gains) (l : ℕ), Γ.ρ ∈ rows → n.Qa ≤ 2 ^ 72 → v.Bounds isHashed A → (∀ x, Law.Calls OnWire.isMove (A x) l) →
  Wins (hash D oneKey k) r A (OnWire.forgery r A + max 0 (v.search 1 (calls Γ k n.Qa l) (1 / 2 ^ 425)))
/-- The bound of `At228.Quantum.Tossing.ClosedSummed`, with `Summed` written out. -/
def Summed : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs 0 0; let P : Routine Γ.ρ Γ.R := programs ρ (.printed ρ reciprocal root)
  ∀ oneKey C R Qr (Φ : Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] ν
    (𝒜 : Networked (All.model P.draws oneKey 256 n Qr) Φ V) q d h l m, C ⊆ U.1 → AllCounts 𝒜 q d h l → Mailed (Networked.plays 𝒜 ν) m →
  q ≤ 2 ^ 128 → d ≤ 2 ^ 64 → h + 520 * l ≤ 2 ^ 96 → l ≤ 2 ^ 72 → m ≤ 2 ^ 72 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → Fintype.card Φ.Tag = 2 ^ 256 →
  let A := Networked.plays 𝒜 ν
  let z := advantageRoot n (hardnessBy U (wholeCircuit n Qr C U j (strippedShortLaw (Φ := Φ) r ν) (strippedShort r 𝒜 ν) (2 * l)))
  Wins (hash P.draws oneKey 256) r A (allAdvantages r A + 1.0003 * (z ^ 2 + 2 * (3.25 / 2 ^ 18) * z) + (2 ^ (-32.6 : ℝ) + 2⁻¹ ^ 100) +
    (Gains.quantum q d h).search 1 (calls Γ 256 Qa l) (1 / 2 ^ 425))
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey k y o, o ∈ (hash D oneKey k).short (.inl (.inl y)) ↔ o ∈ Fips204.LongBall.short
end Glaze.Game.At228.Quantum.Tossing.ReadsOn
