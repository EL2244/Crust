import Refine.Glaze.Proof.Reasons.Score
import Refine.Glaze.Proof.Reasons.Prove
import Refine.Glaze.Proof.Reasons.Answer
/-! # Reasons in Score, Prove and Answer -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
theorem sees_block : Sees (· matches .score _ | .prove _ | .answer _) := fun Y K g pub dealt s t c hg keys h i S x hx => by
  cases x <;> first | cases hx | skip
  exacts [sees_score Y K g pub dealt s t c hg keys h i S _ rfl, sees_prove Y K g pub dealt s t c hg keys h i S _ rfl,
    sees_answer Y K g pub dealt s t c hg keys h i S _ rfl]

end Refine.Glaze.Play
