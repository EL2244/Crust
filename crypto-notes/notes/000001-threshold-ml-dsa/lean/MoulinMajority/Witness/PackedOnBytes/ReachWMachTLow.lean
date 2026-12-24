import MoulinMajority.Witness.OnBytes.Core
import MoulinMajority.Witness.OnBytes.HandCore
import MoulinMajority.Witness.PackedOnBytes.ReachWMachT
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def machRoom (m : Below) : ℕ := kit.m - m.2.2.2.length
def machNamed (m : Below) (n : ℕ) : Prop := (m.2.1.names.getD n []).length = 64

theorem mach_ora (S : Streams) (g : Oracles) (h : Bytes → Dig) (x : Ora) (m : Below) :
    machAct S g h (.ora x) m (g x) m :=
  (PMF.mem_support_pure_iff _ _).2 rfl

theorem mach_count (S : Streams) (g : Oracles) (h : Bytes → Dig) (m : Below) : machAct S g h .count m (machCore m).1.runs.length m :=
  Wit.core_count_point kit (machTab S g h) m.1 m.2

theorem mach_look (S : Streams) (g : Oracles) (h : Bytes → Dig) (m : Below) :
    ∃ y, machAct S g h .look m y m ∧ y.1.length = (machCore m).2.runs.length ∧ y.2 = Approvals.pubs (machCore m) :=
  ⟨_, Wit.hand_look_point kit (machTab S g h) m.1 m.2, by simp [machCore], rfl⟩
end MoulinMajority.ByteMove.PkWit.R5
