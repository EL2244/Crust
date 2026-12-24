import Ml87.Glaze.Centred.Statement.Dealt
import Ml87.Fips204.ReadsOn.Statement
-- A copy of `Glaze.Centred.ReadsOn.Statement` at the constants of ML-DSA-87.
/-! # Glaze with the centred row where SampleInBall reads on

The bound in numbers for a dealt key holds for each run that agrees with the run on real messages up to a short answer of H (`Ml87/Fips204/ReadsOn`). -/
noncomputable section
namespace Glaze.Game.Dealt.ReadsOn
open Common hiding Vec
open Common.Channels OnEngine _root_.ReadsOn
open MoulinUnaided.EngineWire (Suite toPrf Bounded)
variable {Γ : Setting} {D : Draws Γ.Δ Γ.R} {oneKey : Bool} {d : ℕ}

/-- The place of H among the oracles of signers, names and dealer. -/
def hash (D : Draws Γ.Δ Γ.R) (oneKey : Bool) (d : ℕ) : HashAt (protocol D oneKey d).ν :=
  ⟨(· matches .inl (.inl (.inl _))), fun | .inl (.inl (.inl _)), o => o | _, _ => 0,
    fun | .inl (.inl (.inl _)), _ => PMF.map_id _ | .inl (.inl (.inr _)), e | .inl (.inr _), e | .inr _, e => nomatch e⟩
/-- The run whose chance is `OnWire.forgery`. -/
def run {n Qr C cap} {Φ : Suite (setup Γ C cap)} (r : ℕ) (A : OnWire.Attacker (model D oneKey d n Qr) Φ) :=
  let K := (rest C cap (model D oneKey d n Qr)).after layout
  Prod.fst <$> (toPrf K (OnWire.openGame (rules r) K A)).serve (underKeys Φ.F) fun _ => none
/-- Each run that agrees with it up to a short answer of H is won with chance at most x. -/
def Wins {n Qr C cap} {Φ : Suite (setup Γ C cap)} (r : ℕ) (A : OnWire.Attacker (model D oneKey d n Qr) Φ) (x : ℝ) : Prop :=
  Within (hash D oneKey d) (run r A) x
/-- The term for a short answer. Each of the `qM / 2` moves makes at most `2¹⁹` calls of H, as an install does, and the verifier makes 4. -/
def term (n : Numbers) : ℝ := (n.q + 2 ^ 18 * n.qM + 4 : ℕ) / 2 ^ 331
def Step : Prop := AtLists fun Γ D => ∀ oneKey d C cap n Qr (Φ : Suite (setup Γ C cap)) r (A : OnWire.Attacker (model D oneKey d n Qr) Φ),
  OnWire.Counted A n.q n.qM → Wins r A (OnWire.forgery r A + term n)
/-- The bound of `Glaze.Game.Dealt.InNumbers`. -/
def Lead : Prop := AtLists fun Γ D => ∀ (R : ℝ) Qa Qs q₀ qM, let n := Numbers.proved R Qa Qs q₀ qM
  ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal * R = 1 → R ≤ 2 → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.unnamed.total ≤ 2 ^ 128 →
  ∀ oneKey C cap Qr (Φ : Suite (setup Γ C cap)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model D oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → Bounded A m q → OnWire.Counted A n.q n.qM → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  Wins r A (2⁻¹ ^ 63 + engineAdvantages r A m q +
    1.0003 * (2 ^ (0.5 : ℝ) * R * max (2⁻¹ ^ 192) (hardness U (forging C n Qr U j (OnWire.reduce r A)) + 2⁻¹ ^ 199)) + term n)
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) (oneKey : Bool) (d : ℕ) y o, o ∈ (hash D oneKey d).short (.inl (.inl (.inl y))) ↔ o ∈ Fips204.LongBall.short
/-- The run has the model's chance. -/
def Same : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) oneKey d n Qr C cap (Φ : Suite (setup Γ C cap)) r (A : OnWire.Attacker (model D oneKey d n Qr) Φ),
  (Env.random (protocol D oneKey d).ν).Pr (run r A) = OnWire.forgery r A
end Glaze.Game.Dealt.ReadsOn
