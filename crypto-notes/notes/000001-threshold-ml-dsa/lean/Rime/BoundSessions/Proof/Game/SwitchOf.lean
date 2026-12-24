import Rime.BoundSessions.Statement.Switch
open Rime.Bound Rime.BoundSessions.Bound Rime.BoundSessions.Model Rime.Model
noncomputable section
namespace Rime.BoundSessions.Switch
open Shared.Games Shared.GamesRime Common
theorem off : Off := ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl,
  fun h ρ hρ W C' ld x f ok A v N p b n => h ρ hρ W C' ld x f ok A v N ⟨p, b⟩ n,
  fun h ρ hρ W C' ld x f ok A v N p n => h ρ hρ W C' ld x f ok A v N p.1 p.2 n⟩
theorem claims_of (a : Rime.Bound.Bound ∧ Rime.Bound.Counted ∧ Rime.Bound.Quantum) (b : Bound.Bound ∧ Bound.Counted ∧ Bound.Quantum)
    (c : Rime.Model.Bound ∧ Rime.Model.Counted ∧ Rime.Model.Quantum) (d : Model.Bound ∧ Model.Counted ∧ Model.Quantum) : Claims := by
  refine ⟨off, fun s => ?_⟩
  cases s
  · exact ⟨⟨fun ρ h W C' ld x f ok A v N p n => a.1.2 ρ h W C' ld x f ok A v N p.1 p.2 n, c.1⟩,
      ⟨fun ρ h W C' ld x f ok A _ N ⟨q, e, p⟩ n => e ▸ a.2.1.2 ρ h W C' ld x f ok A q N p n, c.2.1⟩,
      fun ρ h W C' ld x f ok _ _ N ⟨F, q, d, k, e, e', p⟩ n => by
        subst e e'; exact a.2.2.2 ρ h W C' ld x f ok F q d k N p n, c.2.2⟩
  · exact ⟨⟨fun ρ h W C' ld x f ok A v N p n => b.1 ρ h W C' ld x f ok A v N p.1 p.2 n, d.1⟩,
      ⟨fun ρ h W C' ld x f ok A _ N ⟨q, e, p⟩ n => e ▸ b.2.1 ρ h W C' ld x f ok A q N p n, d.2.1⟩,
      fun ρ h W C' ld x f ok _ _ N ⟨F, q, d, k, e, e', p⟩ n => by
        subst e e'; exact b.2.2 ρ h W C' ld x f ok F q d k N p n, d.2.2⟩
end Rime.BoundSessions.Switch
