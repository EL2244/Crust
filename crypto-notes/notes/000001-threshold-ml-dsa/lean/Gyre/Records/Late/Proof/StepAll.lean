import Gyre.Records.Late.Proof.StepReceive
import Gyre.Records.Late.Proof.StepParts
import Gyre.Records.Late.Proof.StepTest
/-! # One call, in both games -/
namespace Gyre.Records.Late
open Common

theorem step_holds : Step := by
  rintro p κ F Γ G H E Q σ σ' R ρ g ⟨ω, ν⟩ hook hook' Z x s s' z z' hp hF hS hfit hi hu hr hZ
  have hf : Facts F Γ H E ν ρ := facts F hp G hS
  have hZm := fun t a b => hfit.2.1 s t z z' a b hZ
  rcases x with x | mv
  · exact step_call hS hf g ω hook hook' hi hu hr hZ x
  cases mv with
  | start i job ek => exact step_start hF G hS hf g ω hook hook' hi hu hr hZ hZm i job ek
  | deal n M obj d => exact step_deal hF G hS hf g ω hook hook' hi hu hr hZ hZm n M obj d
  | test n D h w pads => exact step_test hF G hS hf g ω hook hook' hi hu hr hZ hZm n D h w pads
  | parts n gr => exact step_parts hF G hS hf g ω hook hook' hi hu hr hZ hZm n gr
  | sums n o => exact step_sums hF G hS hf g ω hook hook' hi hu hr hZ hZm n o
  | coin n => exact step_coin hF G hS hf g ω hook hook' hi hu hr hZ hZm n
  | vouch n => exact step_vouch hF G hS hf g ω hook hook' hi hu hr hZ hZm n
  | pass n => exact step_pass hp hF G hS hf g ω hook hook' hi hu hr hZ hZm n
  | release n => exact step_release hp hF G hS hf g ω hook hook' hfit hi hu hr hZ n
  | take n P => exact step_take hp hF G hS hf g ω hook hook' hi hu hr hZm n P
  | message n m => exact step_message hF G hS hf g ω hook hook' hi hu hr hZ hZm n m
  | vote n => exact step_vote hp hF G hS hf g ω hook hook' hi hu hr hZ hZm n
  | disclose n => exact step_disclose hp hF G hS hf g ω hook hook' hi hu hr hZ hZm n
  | receive j job sid V J v => exact step_receive hF G hS hf g ω hook hook' hi hu hr hZ hZm j job sid V J v
end Gyre.Records.Late
