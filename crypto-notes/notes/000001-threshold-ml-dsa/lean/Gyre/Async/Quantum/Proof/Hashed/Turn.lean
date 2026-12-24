import Gyre.Async.Quantum.Proof.Hashed.KeepVals
import Gyre.Async.Quantum.Proof.Hashed.TurnDeal
import Gyre.Async.Quantum.Proof.Hashed.TurnMul
namespace Gyre.Async.Hashed
open Gyre.Async Gyre.Async.Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {O : Opn P A} {c c' : Ctx K A P} {x : Proc P A} {au au' : P → Signed P A → Bool}
open Gyre.Async.Hashed.Keep in
theorem Turn.reads (R : O.Rel c c') (ha : ∀ q y, au' q (O.signed y) = au q y) : Turn.Reads O c c' au au' x :=
  haveI := inj_of R
  { live := live_proc x c c', frame := frame_proc x, firstHd := firstHd_proc x, dealtHd := dealtHd_proc x
    goodOn := goodOn_proc x, ptsOn := ptsOn_proc x, counted := countedHere_proc, prevFor := prevFor_proc R
    madeTo := madeTo_proc x, firstGood := firstGood_proc ha, goodCount := goodCount_proc ha
    failed := fun s b i q => has_fact x (.failed s b i q)
    complaint := fun s b i H l => by
      simp only [complaintOf, gateDeal_proc, frame_proc]
      cases gateDeal .none x s b with
      | none => rfl
      | some D =>
      cases x.frame s l (5, none, b, i) with
      | none => rfl
      | some p =>
      cases p <;> try rfl
      simp only [Option.map_some, Option.bind_some, Opn.pay, Opn.sts, List.any_map, Function.comp_def, goodOn_stmt]
      split_ifs <;> rfl
    fell := fun s => has_fact x (.fellBack s), king := fun s st run => has_fact x (.king s st run)
    provedIn := provedIn_proc x, openedAt := openedAt_proc x, gate := gate_proc R, mulOn := mulOn_proc R
    stands := fun s st run j => by
      simp only [stands, Turn.off, Bool.false_eq_true, if_false, heldProof_proc, endsAt_proc, Option.filter_map]
      rfl
    shapes := shapes_sts R, wires := wires_myPt R, stepVals := stepVals_myPt R }
theorem Turn.positioned {D : Digs P A} {F way b} (R : O.Rel c c') (S : Sound c D O) (ha : ∀ q y, au' q (O.signed y) = au q y)
    (X : Positioned x) (hb : Changed b) (B : Fit c x way D O b) (hs : ∀ s y, x.joinedAt s = some y → 1 ≤ y.1) :
    (¬ guard c x way D b → act D c F au x way b = none) ∧ (guard c x way D b →
      c'.act .none au' (O.proc x) (O.local x.party b) = (act D c F au x way b).map (O.res x.party)) := by
  have T : Turn.Reads O c c' au au' x := Turn.reads R ha
  refine ⟨Turn.refused, fun g => ?_⟩
  rcases b with a | a | _ | _ | _ | _ | _ | _ <;> try cases hb
  · cases a <;> try cases hb
    · exact Turn.deal_turn R T B g
    · exact Turn.good_turn R T S B g
    · exact Turn.answer_turn R T X B
    · exact Turn.forward_turn R T X B g
    · exact Turn.rebuild_turn R T X B g
    · exact Turn.confirm_turn R T B g
    · exact Turn.relay_turn R T X B g
  · cases a <;> try cases hb
    · exact Turn.mulSend_turn R T X B
    · exact Turn.mulKing_turn R T X S B hs
theorem turns : Turns K A P := fun _ _ _ _ _ _ _ _ _ _ R S ha X hb B => Turn.positioned R S ha X hb B B.position
end Gyre.Async.Hashed
