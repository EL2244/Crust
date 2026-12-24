import MoulinHelped.Proof.All
import MoulinHelped.Proof.ByteReduced
import MoulinHelped.Proof.ManyKeys.Figure
import MoulinHelped.Proof.ManyKeys.Link
import MoulinHelped.Proof.ManyKeys.Row
noncomputable section
namespace MoulinHelped.ManyKeys
open Shared.Games Moulin.Proof Common
open Common (Gains)
open Moulin.Proof.Box (X)

theorem security : Claims :=
  ⟨linked, bound_of Byte.reduced_counts MoulinHelped.security.2.2.1, keyWhole_of MoulinHelped.security.2.1,
    figure_of (bound_of Byte.reduced_counts MoulinHelped.security.2.2.1), summed, row⟩

end MoulinHelped.ManyKeys
