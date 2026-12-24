import Gyre.Prf.Words.Main
import Gyre.Party.Quantum.Witness
/-! # Witness: the premises of both bounds hold together at 17 of 25 -/
namespace Gyre.Prf.Words.Witness
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (prims)
theorem met : ∃ (p : Setup) (κ : Party.Fixed), Apart (prims κ).kem.EK ∧ Apart (prims κ).kem.CT ∧ Apart (prims κ).sig.PK ∧ p.Ok ∧ 2 ≤ p.T ∧
    p.rows ≤ 2 ^ 24 ∧ Function.Injective Party.Bridge.enc ∧ p.N = 25 ∧ p.T = 17 ∧ Party.Lifted.Premises false p κ 6 (2 ^ 64 - 1) := by
  obtain ⟨⟨a, b, c, d, e, -, g⟩, -⟩ := Party.Lifted.Witness.met
  exact ⟨_, _, Main.coded.2.2.1, Main.coded.2.2.1, Main.coded.2.2.1, a, c, d, Party.Bridge.enc_injective, rfl, rfl, ⟨a, b, c, d, e, by norm_num, g⟩⟩
theorem wide : ∃ (p : Setup) (κ : Party.Fixed), p.N = 25 ∧ p.T = 17 ∧ Party.Lifted.Premises true p κ 6 (2 ^ 64 - 1) := by
  obtain ⟨-, a, b, c, d, e, -, g⟩ := Party.Lifted.Witness.met
  exact ⟨_, _, rfl, rfl, ⟨a, b, c, d, e, by norm_num, g⟩⟩
end Gyre.Prf.Words.Witness
