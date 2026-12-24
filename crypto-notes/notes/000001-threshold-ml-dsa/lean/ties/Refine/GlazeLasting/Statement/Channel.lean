import Refine.MoulinUnaided.Statement.Sessions
/-! # The channel of a pool

A pool has no reference seed. The reading of Refine.MoulinUnaided asks one of each batch, and no call below reads it, so the channel is read with a seed of zeros. -/
noncomputable section
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std moulin_mpc
open Refine.MoulinUnaided.Wire (Chan ChannelIs)

def seeded (c : channel.Channel) : channel.Channel := { c with crs_seed := some (Array.repeat 64#usize 0#u8) }
def ChanIs (c : channel.Channel) (ch : Chan) : Prop := ChannelIs (seeded c) ch

end Refine.GlazeLasting
