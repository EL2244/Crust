import Resets.Proof.Transfer
import Common.Threshold.Refused.Proof.Swap
/-! # Logs that tell one story do so with voided commands too -/
noncomputable section
namespace Resets
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof
variable {τ : Types} {O O' : Type} {RO : O → Type} {RO' : O' → Type} {S : Scheme τ O RO} {S' : Scheme τ O' RO'}
  {w : Log S} {w' : Log S'}

/-- The command that the log with voided commands shows. -/
def shown : Command τ → Command τ | .reshare h new aux => .reshare ⟨h.key, 1, ∅, h.com.label⟩ new aux | t => t
theorem voided_pub : w.voided.pub = w.pub := rfl
theorem started_shown {i r t} : w.voided.Started i r t ↔ ∃ t', shown t' = t ∧ w.Started i r t' := by
  refine ⟨fun ⟨o, n, m⟩ => ?_, fun ⟨t', e, o, n, m⟩ => ⟨o, n, mem_voided.2 ⟨_, by subst e; cases t' <;> rfl, m⟩⟩⟩
  obtain ⟨y, e, m⟩ := mem_voided.1 m
  obtain ⟨t', rfl⟩ := voided_inl e
  exact ⟨t', by cases t' <;> exact Sum.inl.inj e, o, n, m⟩
theorem Base.voided (m : Base w w') : Base w.voided w'.voided :=
  ⟨m.card, m.given, m.echo, fun i => by rw [corrupt_voided, corrupt_voided]; exact m.corrupt i, fun i r t s =>
    let ⟨t', e, s⟩ := started_shown.1 s; let ⟨k, s⟩ := m.started i r t' s; ⟨k, started_shown.2 ⟨t', e, s⟩⟩⟩
theorem Match.voided (m : Match w w') : Match w.voided w'.voided := by
  refine ⟨m.toBase.voided, fun i t y => ?_, fun i y => by rw [noted_voided, noted_voided]; exact m.noted i y⟩
  rw [noted_voided, noted_voided]
  constructor <;> rintro ⟨r, s, n⟩ <;> obtain ⟨t', e, s⟩ := started_shown.1 s
  · obtain ⟨k, s, n⟩ := (m.both i t' y).1 ⟨r, s, n⟩; exact ⟨k, started_shown.2 ⟨t', e, s⟩, n⟩
  · obtain ⟨k, s, n⟩ := (m.both i t' y).2 ⟨r, s, n⟩; exact ⟨k, started_shown.2 ⟨t', e, s⟩, n⟩
theorem Loose.voided (m : Loose w w') : Loose w.voided w'.voided := by
  refine ⟨m.toBase.voided, fun i t y => ?_, by rw [noted_voided, noted_voided]; exact m.quiet, by rw [noted_voided]; exact m.keyless⟩
  rw [noted_voided, noted_voided]
  rintro ⟨r, s, n⟩
  obtain ⟨t', e, s⟩ := started_shown.1 s
  obtain ⟨k, s, n⟩ := m.released i t' y ⟨r, s, n⟩
  exact ⟨k, started_shown.2 ⟨t', e, s⟩, n⟩
end Resets
