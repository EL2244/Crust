import MoulinHelped.Proof.LinkFindPlan
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding
variable {G : Setup} (g : Fix') (N : ℕ)

def noted (z : St G) (ω : Ledger G) (x : Mark G) (y : x.Reply) : Ledger G :=
  ω.note g N z.2.1.1 z.2.2.firsts (seen g (sh z.2)) ((sh z.2).disclosed.map (·.1)) x y
end MoulinHelped.ByteBlame.Road.Empty
