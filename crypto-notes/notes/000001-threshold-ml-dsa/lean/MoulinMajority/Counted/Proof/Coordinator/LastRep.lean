import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinMajority.Counted.Cheaters
import MoulinMajority.Counted.Proof.Programs.AlgTab
import MoulinMajority.Proof.Packed.Base
open Cost MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}

def filed : _root_.Cost.Rep Report := fun r w => sized (2 ^ 16) r w ∧ (code r.name).size ≤ 520 ∧ (code r.committee).size ≤ 520
def spending : _root_.Cost.Rep (Party G × Grant G) := fun g =>
  _root_.Cost.both cnt (_root_.Cost.both (sized 2) (_root_.Cost.both filed (sized 520))) (g.1, g.2.joins, g.2.r, g.2.new)
def logs (β j : ℕ) : _root_.Cost.Rep (Approvals.Hosts G) := fun d w => ∃ a b c e f, w = tuple [a, b, c, e, f] ∧
  many (_root_.Cost.both (sized β) (sized 520)) j d.committees a ∧ many (_root_.Cost.both cnt filed) j d.disk b ∧ many spending j d.spent c ∧
  many (_root_.Cost.both cnt (sized β)) j d.opened e ∧ many (_root_.Cost.both cnt filed) j d.vouched f
theorem logs.mono {β j j' : ℕ} {d : Approvals.Hosts G} {w} (h : logs β j d w) (e : j ≤ j') : logs β j' d w :=
  let ⟨a, b, c, x, f, u, h1, h2, h3, h4, h5⟩ := h
  ⟨a, b, c, x, f, u, ⟨h1.1.trans e, h1.2⟩, ⟨h2.1.trans e, h2.2⟩, ⟨h3.1.trans e, h3.2⟩, ⟨h4.1.trans e, h4.2⟩, h5.1.trans e, h5.2⟩
end MoulinMajority.Counted.Cheaters
