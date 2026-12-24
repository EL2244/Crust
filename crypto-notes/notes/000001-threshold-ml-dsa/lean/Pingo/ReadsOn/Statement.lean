import Pingo.Calls.Statement
import Fips204.ReadsOn.Statement
/-! # Pingo where SampleInBall reads on

The figures hold for every run that agrees with the model's up to a short answer of FIPS 204's hash (`Fips204/ReadsOn`). -/
noncomputable section
namespace Pingo.ReadsOn
open Finset Common Common.Threshold Coin JointTest Looped Rate Refused _root_.ReadsOn
variable {Γ : Family}

open Classical in
/-- The distributions of the oracles in `Arith.rom`. -/
def law (κ : Arith Γ) : (z : κ.Ora) → PMF (κ.Ans z)
  | .inl z => Folding.answers (unif Dig) (unif F) Other.law z
  | .inr _ => unif (Dig × κ.bare.Coins)
/-- The place of FIPS 204's hash among these oracles. -/
def hash (κ : Arith Γ) : HashAt (law κ) := ⟨(· matches .inl (.other (.fips _))), fun | .inl (.other (.fips _)), o => o | _, _ => 0, fun z e => by
  rcases z with (_ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | _ <;> first | exact PMF.map_id _ | exact nomatch e⟩
/-- The run whose chance `strictWhole` is. -/
abbrev run (κ : Arith Γ) (C : Finset (Party Γ)) (A : Adversary (whole κ) (Forgery (types Γ))) :=
  Refused.game (whole κ) (·.plain) (·.state.desk) C A
/-- The step. An honest step calls the hash at most 2^23 times, which is 128 times for each attempt of a block, and the verifier 4 times. -/
def Step : Prop := ∀ (Γ : Family) (κ : Arith Γ) C A (N : Budget), N.Covers A →
  _root_.ReadsOn.Within (hash κ) (run κ C A) (strictWhole κ C A + (N.q + 2 ^ 23 * N.m + 4 : ℕ) / 2 ^ 425)
/-- The figures of `Calls.Ranged`. Each such run is won with at most the term more than a number x that meets them. -/
def Lead : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (h : ρ.T < prime) (C U : Finset (Fin ρ.N)) (some : 0 < ρ.active)
  (N : Budget) (k n : ℕ), let K := rampOf ρ; let shape := rampRule ρ
  Ample ρ k n → ρ.key = .ramp → C ⊆ U → #U = ρ.f →
  let Γ := coded ρ h (1024 * Ramp.scale ρ) Pair ((given (K.deal ρ shape) (AllRanged ρ)).map Prod.swap)
  ∀ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit → N.Covers A →
  let B := fixedLooped C (Handed.coded (Γ := Γ) (K.handed (h := h) shape U C)) some (relay C ((whole κ).swap.run A)) N.relayed (2 ^ 18) k n
  ∃ x, N.AnyCalls ρ (factor ρ) x ((1 + 2⁻¹ ^ 14) *
      (Ramp.advantage U Ramp.premise (accepting B) + World.rom.stmsis65 (solving (K.blind U) B))) ∧
    _root_.ReadsOn.Within (hash κ) (run κ C A) (x + (N.q + 2 ^ 23 * N.m + 4 : ℕ) / 2 ^ 425)
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (Γ : Family) (κ : Arith Γ) y o, o ∈ (hash κ).short (.inl (.other (.fips y))) ↔ o ∈ Fips204.LongBall.short
/-- The run has the model's chance. -/
def Same : Prop := ∀ (Γ : Family) (κ : Arith Γ) C A, (Env.random (law κ)).Pr (run κ C A) = strictWhole κ C A
end Pingo.ReadsOn
