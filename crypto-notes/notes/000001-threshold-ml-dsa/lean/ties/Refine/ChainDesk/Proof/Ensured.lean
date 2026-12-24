import Refine.ChainDesk.Proof.EnsuredHonest
import Refine.ChainDesk.Proof.EnsuredReaders
import Refine.ChainDesk.Proof.EnsuredLacked
import Refine.ChainDesk.Proof.EnsuredRoom
import Refine.ChainDesk.Proof.EnsuredRest
/-! # All properties of the rules -/
namespace Refine.ChainDesk.Spec

theorem ensured : Ensured :=
  ⟨announcements, lacked, draws, digests, served, blocks, receipts, bridge, replies, grants, readers, requests, answers,
    alone, fragments, signatures, kept, entries, gathers, within, honest, closes⟩

end Refine.ChainDesk.Spec
