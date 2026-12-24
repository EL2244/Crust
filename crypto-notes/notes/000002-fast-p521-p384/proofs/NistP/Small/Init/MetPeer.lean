import NistP.Small.Init.Met
import NistP.Small.Clang.Mulx384Peer
import NistP.Small.Clang.Ifma384Peer
import NistP.Small.Clang.Neon521Peer
/-! # The same with prepared peers -/
namespace NistP.Small.Init
open Isa

/-- STATUS: witness: over these fields the premises of the theorems on all six functions hold together. -/
theorem met_all : Met P384 (Text.Mulx384.dump 2) (2 ^ (64 * 6) : ℕ) formatMulx384 6 ∧ Met P384 (Text.Ifma384.dump 3) (2 ^ (64 * 6) : ℕ) X86.formatIfma384 6 ∧ Met P521 (Text.Neon521.dump 4) (2 ^ (64 * 9) : ℕ) neon521 6 :=
  ⟨met_mulx384 le_rfl fun _ => ⟨_, Clang.Mulx384.peer_2_0_none⟩, met_ifma384 le_rfl fun _ => ⟨_, Clang.Ifma384.peer_3_0_none⟩, met_neon521 le_rfl fun _ => ⟨_, Clang.Neon521.peer_4_0_none⟩⟩

end NistP.Small.Init
