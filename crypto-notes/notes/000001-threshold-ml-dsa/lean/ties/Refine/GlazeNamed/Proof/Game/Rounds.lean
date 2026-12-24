import Refine.GlazeNamed.Proof.Game.Across
import Refine.GlazeNamed.Proof.Game.Block
/-! # A lemma on reads of a stream -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

variable {G : Game} {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges} {i : Party G.ρ}

theorem read_take (f : Flow) (m n : ℕ) (h : m ≤ n) : (read f 0 n).take m = read f 0 m :=
  List.ext_getElem (by simp [Mldsa.read, h]) fun j _ _ => by simp [Mldsa.read]

end Refine.Glaze.Play
