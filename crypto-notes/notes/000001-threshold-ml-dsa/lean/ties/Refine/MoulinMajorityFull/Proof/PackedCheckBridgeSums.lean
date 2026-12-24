import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.Draw
import Refine.MoulinMajorityFull.Proof.PackedProgCheckBase
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Refine.MoulinMajorityFull.Proof.Quorum
import Refine.MoulinMajorityFull.Proof.Round
import MoulinMajority.Proof.Packed.SizeForms
open Common MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup}
  {t : MoulinMajority.Task G}

structure Taken (t : MoulinMajority.Task G) (c : packed.program.Packed) (v : Dealt) (vq : ℕ → Fq) (seat keeps : Bool)
    (own pair : alloc.vec.Vec field.Fp) (rq : alloc.vec.Vec field.Fq) (packed2 : packed.program.Packed) : Prop where
  own : OkP own ∧ wordsP own = if keeps then (List.range (ownCount t)).map fun j => keptAt t v (2816 + 256 * t.attempts + j) else []
  pair : OkP pair ∧ wordsP pair = if seat then (List.range 16).map fun j => plainAt t v (start t 11 + j) else []
  rq : OkQ rq ∧ wordsQ rq = if keeps then ((List.range (count t true).2).map vq).drop ((count t true).2 - 16) else []
  closed : AfterClose packed2 c t

end Refine.MoulinMajorityFull.Packed
