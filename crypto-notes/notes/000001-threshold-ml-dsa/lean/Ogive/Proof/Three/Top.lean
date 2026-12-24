import Ogive.Proof.Three.Real
import Ogive.Proof.Three.OrderTop
import Ogive.Proof.Three.Few
import Ogive.Proof.Three.HideTop
import Ogive.Proof.Three.Even
import Ogive.Proof.Three.Halves
import Ogive.Proof.Three.KeysTop
import Ogive.Proof.Three.Rows
import Ogive.Proof.Three.Names
import Ogive.Proof.Three.Bare
import Ogive.Proof.Three.Strings
import Ogive.Proof.Three.Parts
import Ogive.Proof.Three.Direct
import Ogive.Proof.Three.Marks
import Ogive.Proof.Three.Core
import Ogive.Proof.Three.Mix
import Ogive.Proof.Three.TidyClosed
import Ogive.Proof.Three.SettleTop
/-! # Three signers: a win is a win of the front against the core -/
namespace Ogive.Three
open Proof

theorem frontStep : FrontStep :=
  frontStep_of splits (orders tidies) (fews tidies) hides evens (halves' mixes tidies settles) (keys mixes tidies settles) (rows tidies settles mixes)
    names (bares tidies) (strings tidies settles) parts (directs tidies settles) (marks tidies) (ties tidies mixes)
end Ogive.Three
