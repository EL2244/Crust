import MoulinUnaided.Statement.WireRelay
import MoulinUnaided.Witness.Tested
/-! # The relay delivers under a key, a matrix and a nonce other than 0

The relay is that of `Statement/Controls`, over the board and on real messages. At one table of the oracles, its run ends with a positive
chance in a signature that the verifier tells from near misses. The corrupt party's named shares, the pads and the public part of
the nonce are 0, so the share that party 2 lifts is the whole nonce. The claims show one path, and nothing on how often. -/
noncomputable section
namespace MoulinUnaided.Controls
open Common Common.Threshold Common.Channels Moulin
open IdealSigner (Oracle)
variable (g : (z : Oracle) → z.Answer)

/-- The run noted a signature that is tested for the key that the resource holds and the nonce that party 2 got in the batch. -/
def Checked (noted : Note τ → Prop) (r : Request τ) (z : Prep × Pair) : Prop := ∃ σ f, noted (.signature σ) ∧ z.1.drawn 2 = some f ∧
  Witness.Tested g r.share.key r.msg σ z.2 [((f 2).lifted true .small 0).1]
def tested : Goal (scheme caps) (Session τ × Request τ) := fun x c => do
  pure ((← (model caps).delivered x c) ∧ Checked g (c.log.Noted x.1.i x.1.run) x.2 c.shared.1)
/-- **The relay delivers a tested signature** at some table. -/
def Forced : Prop := ∃ g, 0 < fixed g ((model caps).game {1, 3} (tested g) (relay [])) True
def Wire.tested {f : Functions} : Goal (Real (protocol caps) (suite f)) (Session τ × Request τ) := fun x c => do
  pure ((← (wired (model caps)).delivered x c) ∧ Checked g (c.log.Noted x.1.i x.1.run) x.2 c.shared.1)
/-- **So it does on real messages**, for each PRF and hash of digests. -/
def Wire.Forced : Prop := ∃ g, ∀ f, 0 < fixed g ((wired (model caps)).game {1, 3} (Wire.tested g (f := f)) (Wire.relay [])) True
end MoulinUnaided.Controls
