import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Proof.PostPlan
import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G}

theorem read_congr {h h' : RoundLog G} (h1 : h.rounds[1]? = h'.rounds[1]?) (h2 : h.rounds[2]? = h'.rounds[2]?) :
    h.read t = h'.read t := by
  funext n b j s; simp only [RoundLog.read, h1, h2]
theorem gives_congr {h h' : RoundLog G} (h1 : h.rounds[1]? = h'.rounds[1]?) (h2 : h.rounds[2]? = h'.rounds[2]?) :
    h.gives t = h'.gives t := by
  funext n b d j; simp only [RoundLog.gives, read_congr h1 h2]

end MoulinHelped.Packed.CoordinatorWitness.Show
