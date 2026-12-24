import Refine.GlazeNamed.Proof.Carried.Early.Commit
/-! # Commit, Reveal and Score -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
theorem handles_early : Handles (· matches .commit _ | .reveal .. | .score _) := fun Y K g pub dealt hg hk i a x hx hi => by
  cases x <;> first
    | exact handles_commit Y K g pub dealt hg hk i a _ rfl hi
    | exact handles_reveal Y K g pub dealt hg hk i a _ rfl hi
    | exact handles_score Y K g pub dealt hg hk i a _ rfl hi
    | cases hx

end Refine.Glaze.Play
