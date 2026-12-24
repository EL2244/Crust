import MoulinMajority.Proof.CallWalkShow
import MoulinMajority.Proof.LinkFindPlan
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Finding
variable {G : Setup}

def Least (t : Task G) (j : Party G) : Prop := j ∈ t.parties \ G.corrupt ∧ ∀ i ∈ t.parties \ G.corrupt, j ≤ i
structure Under (t : Task G) (h : RoundLog G) (rid : Bytes) (L : Party G → Link G) (I : SessionId G) (σ : Mach G) : Prop where
  poised : ∀ j, Least t j → Poised σ.1.1 σ.2.firsts (L j).first t I ∧ (σ.2.firsts.lookup (L j).first).map (·.1) = some I
  runs : ∀ j ∈ t.parties \ G.corrupt, runOf' σ.2.firsts I j = (L j).first
  nonces : ∀ i ∈ t.parties ∩ G.corrupt, I.2.1 i = some (.inr (integer (nonceAt h i))) ∧ (nonceAt h i).length = 64
  first : rid.length = 64 ∧ ∃ f ∈ σ.2.firsts, f.2.1 = I ∧ f.2.2.task = t ∧ f.2.2.sid = rid
def Out (g : Fix') (N : ℕ) (z : St G) (ω : Ledger G) : Prop :=
  N < (sh z.2).names.length ∨ Collided g N z.2.2.firsts ∨ ω.totals ∨ ω.row ∨ ω.guess
end MoulinMajority.ByteBlame.Road.Empty
