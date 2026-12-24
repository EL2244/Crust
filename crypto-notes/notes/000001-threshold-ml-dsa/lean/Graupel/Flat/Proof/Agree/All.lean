import Graupel.Flat.Proof.Agree.Close
import Graupel.Flat.Proof.Agree.Fix
import Graupel.Flat.Proof.Agree.Later
import Graupel.Flat.Proof.Agree.Quiet
import Graupel.Flat.Proof.Agree.Top
/-! # Flat Graupel: from uniform pads to sums over the honest signers -/
namespace Graupel.Flat
open Agree.Ground

theorem agrees : Agrees := Agree.agrees_of (fun _ _ => inv_start) fun _ _ _ x z a => match x, a with
  | .ora _, _ => kept_ora z | .hash _, _ => kept_hash z | .coin .., a => kept_coin z a | .reveal .., a => kept_reveal z a
  | .test .., _ => kept_test z | .fix .., a => kept_fix z a | .opens .., a => kept_opens z a | .tell .., a => kept_tell z a
  | .close .., a => kept_close z a
end Graupel.Flat
