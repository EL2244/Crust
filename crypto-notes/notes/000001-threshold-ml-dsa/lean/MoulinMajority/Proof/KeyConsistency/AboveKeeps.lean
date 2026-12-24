import MoulinMajority.Proof.KeyConsistency.AboveFam
noncomputable section
namespace MoulinMajority
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

def Upst.Open (z : Upst G) (no : ℕ) : Prop := (∃ I v, z.1.committed[no]? = some (I, v) ∧ I.1 matches .keygen _) ∧ z.Pending no
def Changed (g : Oracles) (x : Move G) (z : Upst G) (m : ℕ) : Prop := ∃ r ∈ (upStep g x z).support, ∃ no,
  (z.keyNo no = m ∧ z.Open no ∧ ¬ r.2.Open no) ∨ (r.2.keyNo no = m ∧ ¬ z.Open no ∧ r.2.Open no)

end MoulinMajority
