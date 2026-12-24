import Rime.Estimates.Witness.Live.SignMask
noncomputable section
namespace Rime.Estimates.Recorded
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_map)
open Rime.Live (Goes fine)
open Rime.Live.Sign (ev ev_bind ev_pure ev_each ev_call mem_bind mem_ev free fixed_via ev_digest)
open Rime.Estimates.Masked Rime.Estimates.Live.Sign Rime.Estimates.Live.Sign.M
attribute [local irreducible] keyCheck gaussianSample steer cells choose admissible accept fine Masked.ready Masked.rest
variable {ρ : Row} {W : World ρ.n}
structure Short (l : Moves ρ W) (ms : List (Fin ρ.n)) (S : SignerSet (setting ρ W)) (j : Fin ρ.n) (u : Fin ρ.n → Dig)
    (sd : Fin ρ.n → Seed) (cms : Fin ρ.n → Dig) (sealed : Wraps ρ) (ct : Dig) (pts : Fin ρ.n → List (ℕ × Bytes)) : Prop where
  seats : ∀ y ∈ l, y.i ∈ ms
  length : l.length ≤ 4 * ms.length
  reveal : ∀ i ∈ ms, ⟨i, .reveal (u i) S cms sealed [] [], some (sd i), [.bind S ct (format [] [])]⟩ ∈ l
  sign : ∀ i ∈ ms, i ≠ j → ⟨i, .sign (u i) sd, some fun _ => true, [.answer ct (pts i)]⟩ ∈ l
  points : ∀ i ∈ ms, ∀ m : Fin ρ.K, ∃ x, (m.val, x) ∈ pts i
  unanswered : ∀ y ∈ l, ∀ u want, y.x ≠ .answer u want
  unsigned : ∀ y ∈ l, y.i = j → (∀ u sd, y.x ≠ .sign u sd) ∧ ∀ ct pts, .answer ct pts ∉ y.n
  bound : ∀ y ∈ l, ∀ S' ct msg, .bind S' ct msg ∈ y.n → S' = S
theorem short_of {ms : List (Fin ρ.n)} (n : ms.Nodup) {S : SignerSet (setting ρ W)} {j u sd cms sealed ct pts}
    (r₁ : Fin ρ.n → Option Dig) (r₂ : Fin ρ.n → Option (Dig × Wraps ρ × Dig)) (t : ∀ i ∈ ms, ∀ m : Fin ρ.K, ∃ x, (m.val, x) ∈ pts i) :
    Short (ms.map (fun i => ⟨i, .offer, r₁ i, [.offer]⟩) ++ (ms.map (fun i => ⟨i, .commit (u i) 0, r₂ i, [.offer, .commit]⟩) ++
      (ms.map (fun i => ⟨i, .reveal (u i) S cms sealed [] [], some (sd i), [.bind S ct (format [] [])]⟩) ++
      (ms.erase j).map fun i => ⟨i, .sign (u i) sd, some fun _ => true, [.answer ct (pts i)]⟩))) ms S j u sd cms sealed ct pts := by
  refine ⟨fun y hy => ?_, ?_, fun i hi => ?_, fun i hi ne => ?_, t, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  case refine_2 => have := List.length_erase_le (l := ms) (a := j); simp only [List.length_append, List.length_map]; omega
  case refine_3 => exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, hi, rfl⟩)))
  case refine_4 =>
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, n.mem_erase_iff.2 ⟨ne, hi⟩, rfl⟩)))
  all_goals
    simp only [List.mem_append, List.mem_map, n.mem_erase_iff] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, ⟨ne, hi⟩, rfl⟩ <;> simp +contextual [*]
end Rime.Estimates.Recorded
