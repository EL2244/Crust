import MoulinUnaided.Requests.Plain.Statement
import Moulin.IdealSigner.ReadsOn.Statement
/-! # Unaided Moulin where SampleInBall reads on

The figure holds for every run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). The oracles are the ideal signer's. -/
noncomputable section
namespace MoulinUnaided.ReadsOn
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Requests Requests.Tries
open Requests.Tries.Plain (won)
open OneKey (AtCaps)
open EngineWire (naming)
open IdealSigner (Oracle)
open IdealSigner.ReadsOn (hash)

/-- The step, for k oracle calls and s steps of honest parties. A step makes at most 1,248 oracle calls and the verifier 5. -/
def Step : Prop := Tries.Always fun G _ _ _ _ T _ _ _ _ _ _ _ _ _ party F₀ Ψ A k s _ _ _ _ =>
  _root_.ReadsOn.Within hash (Crossed.unvoided party F₀ Ψ.prf (flat T) (Tries.game (G := G) won (Tries.screened party A)))
    (Tries.chance (G := G) party F₀ Ψ won A + (k + 1248 * s + 5 : ℕ) / 2 ^ 425)
/-- The figure of `Requests.Tries.Plain.Figure`. -/
def Lead : Prop := Tries.Always fun G Q Z C _ T L n _ _ κ σ _ _ _ party F₀ Ψ A k s m w p _ => ∀ ε ε', let B := Tries.screened party A
  Z.Ok C → Injective party → AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → σ.n ≤ 2 ^ 38 → κ.failure ≤ 1 / 2 ^ 174 → Crossed.Spread κ (1 / 2 ^ 240) →
  0 ≤ ε → 0 ≤ ε' → Crossed.Hard party F₀ Ψ.prf (flat T) (Tries.game ((Tries.board G Q T L n).bearing.unanswered 4) B) (.random Oracle.law) ε ε' →
  let D g := reduction Q C (atKey g C (Lists.Keys.unlist C (Tries.reduce G party F₀ B)))
  let rest := 2 ^ 38 * (ε + 3 * ε') + Tries.lattices G party F₀ B + Tries.collisions G party F₀ B + 1 / 2 ^ 68 + G / 2 ^ 71
  let run := Crossed.unvoided party F₀ Ψ.prf (flat T) (Tries.game (G := G) won B); let δ : ℝ := (k + 1248 * s + 5 : ℕ) / 2 ^ 425
  _root_.ReadsOn.Within hash run (rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toLattices Q.signer (D g) + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) + δ) ∧
  _root_.ReadsOn.Within hash run (rest + 1.03 * ∑ g ∈ Finset.range G, (IdealSigner.toForgery Q.signer (D g) + 1 / 2 ^ 300) ^ (0.9978 : ℝ) + δ)
end MoulinUnaided.ReadsOn
