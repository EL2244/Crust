import Refine.GlazeNamed.Proof.Game.EarlyBase
import Refine.GlazeNamed.Proof.Game.Dry
/-! # Imports for the lemmas on Commit and Score -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

open Function
variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

end Refine.Glaze.Play
