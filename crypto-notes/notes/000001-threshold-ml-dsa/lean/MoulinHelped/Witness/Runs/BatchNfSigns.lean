import MoulinHelped.Witness.Runs.RestFits
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem key_fitsN (_hP : Pins) {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → MoulinMajority.Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) :
    ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), PathN g Play.init xs (w', (sM, false)) ∧ w'.runs.length = 3 ∧
      (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j, (j, key) ∈ sM.reports) ∧ BatchBase (w', (sM, false)) key :=
  key_fits' he hl

end MoulinHelped.Witness
