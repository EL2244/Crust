import Graupel.Statement.Circuit.Follows
noncomputable section
namespace Graupel.Proof.Noise.Wit
open Classical Finset Graupel.Proof.Rows Mldsa.LawG.VG
open Graupel.Proof.Two.Actual (engine Host Promises)

def Completes : Prop := ∀ G : Ground, ∃ G' : Ground, (Derives G' ∧ Turned G') ∧ (∀ i, G'.key (.dealt i) = G.key (.dealt i)) ∧
  G'.seed = G.seed ∧ G'.sbar = G.sbar ∧ G'.gamma = G.gamma
def Switches : Prop := ∀ G, ∃ sw, Rounds G sw
def Lifted : Prop := ∀ K (Z : Rejection.Band K) dS (T : Up.Table (engine Z dS)), ∃ G sw, Lifts T G ∧ (Derives G ∧ Turned G) ∧ Rounds G sw

end Graupel.Proof.Noise.Wit
