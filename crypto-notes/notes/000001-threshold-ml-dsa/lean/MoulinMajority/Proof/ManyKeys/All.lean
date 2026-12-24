import MoulinMajority.Proof.All
import MoulinMajority.Proof.ByteReduced
import MoulinMajority.Proof.ManyKeys.Figure
import MoulinMajority.Proof.ManyKeys.Link
import MoulinMajority.Proof.ManyKeys.Row
noncomputable section
namespace MoulinMajority.ManyKeys
open Shared.Games Moulin.Proof Common
open Common (Gains)
open Moulin.Proof.Box (X)

theorem security : Claims :=
  ⟨linked, bound_of Byte.reduced_counts MoulinMajority.security.2.2.1, keyWhole_of MoulinMajority.security.2.1,
    figure_of (bound_of Byte.reduced_counts MoulinMajority.security.2.2.1), summed, row⟩

end MoulinMajority.ManyKeys
