import Gyre.Async.Proof.Digests.CalcPart
namespace Gyre.Async.Rename
open Classical Gyre.Async.Rename.Mv
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}
theorem calc_key (R : Rel m c') (X : Here m x) (_ha : ∀ q b, au' q (onSigned m.leaf b) = au q b) (a) :
    c'.act .none au' (m.proc x) (m.local x.party (.arith a)) = (m.c.act .none au x (.arith a)).map (m.res x.party) := by
  cases a with
  | toKings s st => exact Calc.toKings_key R s st
  | king s st js n => exact Calc.king_key R s st js n
  | opened s st js cols => exact Calc.opened_key R s st 1 js cols
  | showPts s st => exact Calc.showPts_key R s st
  | showDec s st js n => exact Calc.showDec_key R s st js n
  | part s st => exact Calc.part_key R st X s
  | kingSum s st => exact Calc.kingSum_key R s st
  | digestEcho s st => exact Calc.digestEcho_key R s st
  | digestHold s st => exact Calc.digestHold_key R s st
  | check s st => exact Calc.check_key R s st
  | take s st js => exact Calc.take_key R s st js
  | fallback s => exact Calc.fallback_key R s
  | mulSend s st salts => exact Calc.mulSend_key R s st salts
  | proofEcho s st run j => exact Calc.proofEcho_key R s st run j
  | proofHold s st run j => exact Calc.proofHold_key R s st run j
  | endsShow s st run j => exact Calc.endsShow_key R s st run j
  | endsDec s st run j js => exact Calc.endsDec_key R s st run j js
  | mulKing s st js n => exact Calc.mulKing_key R s st js n
  | mulTake s st js cols => exact Calc.opened_key R s st 2 js cols
end Gyre.Async.Rename
