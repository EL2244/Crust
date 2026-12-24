import MoulinMajority.Witness.OnBytes.MachStreams
import MoulinMajority.Witness.OnBytes.RunMachine
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def machH (rid : Dig) (y : Bytes) : Dig := if ∃ parts, y = encode (label "rid" :: parts) then rid else 0

theorem mach_hash_rid (rid : Dig) (parts : List Bytes) : hashOf (machH rid) "rid" parts = List.ofFn rid := by
  unfold hashOf machH
  rw [if_pos ⟨parts, rfl⟩]

def machTab (S : Streams) (g : Oracles) (h : Bytes → Dig) : Wit.Tab kit
  | .inl (.inl e) => e.elim
  | .inl (.inr (.inl e)) => e.elim
  | .inl (.inr (.inr o)) => g o
  | .inr (.inl (.hash y)) => h y
  | .inr (.inl (.g w y)) => S.gs w y
  | .inr (.inl (.prf _ w y)) => S.prf w y
  | .inr (.inr e) => e.elim

theorem mach_fair (S : Streams) (g : Oracles) (h : Bytes → Dig) : Wit.Fair kit (machTab S g h) := by
  intro z
  rcases z with ((e | e | o) | (f | e))
  · exact e.elim
  · exact e.elim
  · show g o ∈ (Ora.law o).support
    cases o <;> simp [Ora.law]
  · show machTab S g h (.inr (.inl f)) ∈ (Fun.law f).support
    cases f <;> (simp only [Fun.law, PMF.support_uniformOfFintype]; exact Set.mem_univ _)
  · exact e.elim

def machAct (S : Streams) (g : Oracles) (h : Bytes → Dig) (q : Vault Tri) (m : Below) (r : q.Reply) (m' : Below) : Prop :=
  (r, m') ∈ (fixed (machTab S g h) (Hop.raise (Wit.handler kit q m))).support
def machCore (m : Below) : GameState Tri := m.1.2
end MoulinMajority.ByteMove.Run
