import Prog.Proof.Tests3a
import Prog.Proof.Rep
/-! Contracts of narrow and widen, which move a challenge between residues modulo q and bytes. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf
variable (O : Oracle)

theorem narrow.spec (d c : Vec) (f : Nat → Int) (hd : d.size = 256) (hc : Res c 256 f) (hf : Tern f) :
    narrow.Does O [] [d, c] fun _ out => IsC8 (out 0) f := gr_narrow O d c f hd hc hf
theorem widen.spec (c d : Vec) (f : Nat → Int) (hc : c.size = 256) (hd : IsC8 d f) (hf : Tern f) :
    widen.Does O [] [c, d] fun _ out => Res (out 0) 256 f := gr_widen O c d f hc hd hf
end Threshold.Code
