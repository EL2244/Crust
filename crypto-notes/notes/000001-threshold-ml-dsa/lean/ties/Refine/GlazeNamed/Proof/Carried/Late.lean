import Refine.GlazeNamed.Proof.Carried.Answer
/-! # Prove and Answer -/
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
theorem late_of (hp : Handles (· matches .prove _)) : Handles (· matches .prove _ | .answer _) := by
  intro Y K g pub dealt hg keys i S x hx hi
  cases x <;> first | cases hx | skip
  · exact hp Y K g pub dealt hg keys i S _ rfl hi
  · exact handles_answer Y K g pub dealt hg keys i S _ rfl hi

end Refine.Glaze.Play
