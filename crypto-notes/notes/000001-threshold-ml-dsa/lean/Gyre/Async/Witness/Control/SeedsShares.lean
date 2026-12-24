import Gyre.Async.Proof.Model.OutputOpen
import Gyre.Async.Witness.Control.OutDecode
import Gyre.Async.Witness.Model.Seeds

namespace Gyre.Async

namespace Wit

open Gyre.Async.ControlBase

def honestPositions (c : Ctx Z Z ℕ) (o : Out ℕ Z) (js : List ℕ) : Bool :=
  positionSet o.body.committee.n js && decide (o.body.committee.d < js.length) &&
    js.all fun j => (o.body.committee.party j).any fun p => !c.cor p

theorem chunkBy_value {c : Ctx Z Z ℕ} {σ : St} (hb : c.BitsOk) (hS : c.SeedsFixKey Faults.none σ) {o : Out ℕ Z}
    (ho : σ.Had (.holds o)) : ∃ ys, c.ValuesAre Faults.none σ o.sid.origin ys ∧
      ∀ {js : List ℕ}, honestPositions c o js = true → chunkBy c o js = ys 0 := by
  obtain ⟨-, -, -, ys, hys, -, sh, hread, hI⟩ := hS hb o ho
  refine ⟨ys, hys, fun {js} e => ?_⟩
  simp only [honestPositions, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.any_eq_true,
    Bool.not_eq_true'] at e
  rw [← hI js e.1.1 e.1.2 e.2 0 (by unfold Body.chunks; split_ifs <;> omega), chunkBy]
  refine congrFun (interp_congr c.I fun j hj => ?_) 0
  obtain ⟨p, hp, hc⟩ := e.2 j hj
  simp only [hp, Option.bind_some, (hread j p hp hc).1, Option.getD_some]

theorem seedsFixKey_needs_distinct : one3.Fails (Faults.only .committeeRepeats) (one3.SeedsFixKey Faults.none) :=
  fails (ps := [fun _ => starts [0, 1, 2] ++ joins gTwice [0, 1, 2]] ++ toHeld gTwice [2, 3, 4] [3, 4])
    (t := fun σ => holdsB σ fun o => honestPositions one3 o [1, 2, 3] && honestPositions one3 o [2, 3, 4] &&
      decide (chunkBy one3 o [1, 2, 3] ≠ chunkBy one3 o [2, 3, 4]))
    (by decide +kernel) fun _ h hS => by
      obtain ⟨o, ho, e⟩ := holdsB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨ys, -, k⟩ := chunkBy_value (par_bitsOk _) hS ho
      exact e.2 ((k e.1.1).trans (k e.1.2).symm)

def trueS1 (D : Stmts ℕ Z) : Z :=
  one3.newVal g4 (one3.shape Faults.none g4 1 D) [] (Output.trueWires one3 Faults.none g4 D) 0

theorem valuesAre_g4 {σ : St} {ys : ℕ → Z} (h : one3.ValuesAre Faults.none σ g4 ys) :
    ∃ D, σ.Had (.held (.deal g4 1 D)) ∧ ys 0 = trueS1 D := by
  obtain ⟨pub, hP, hys⟩ := h
  refine ⟨pub.deal, Output.presc_held hP, ?_⟩
  have hr : pub.vals.map (·.1) = [] := Output.presc_reads hP (by simp [Step.needs])
  rw [hys, Output.presc_shape hP, Output.presc_wires hP, List.map_eq_nil_iff.1 hr]
  rfl

theorem seedsFixKey_needs_givers : one3.Fails (Faults.only .decodeShort) (one3.SeedsFixKey Faults.none) :=
  fails (ps := bentGive 1 [4, 1])
    (t := fun σ => holdsB σ fun o => decide (o.sid.origin = g4) && honestPositions one3 o [1, 2, 3] &&
      allB σ fun y => match y with
        | .held (.deal s b D) => decide (s = g4 ∧ b = 1 → chunkBy one3 o [1, 2, 3] ≠ trueS1 D)
        | _ => true)
    (by decide +kernel) fun _ h hS => by
      obtain ⟨o, ho, e⟩ := holdsB_sound h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨ys, hys, k⟩ := chunkBy_value (par_bitsOk _) hS ho
      obtain ⟨D, hD, e0⟩ := valuesAre_g4 (e.1.1 ▸ hys)
      exact of_decide_eq_true (allB_sound e.2 hD) ⟨rfl, rfl⟩ ((k e.1.2).trans e0)

theorem seedsFixKey_needs_form : one3.Fails (Faults.only .openNoOutput) (one3.SeedsFixKey Faults.none) :=
  fails (ps := [fun _ => starts [0, 1, 2] ++ joins fromNothing [0, 1, 2]] ++ toHeld fromNothing [1, 2, 3] [1, 2])
    (t := fun σ => holdsB σ fun o => decide (o.sid.origin.hd.kind ≠ .keygen)) (by decide +kernel) fun _ h hS => by
      obtain ⟨o, ho, e⟩ := holdsB_sound h
      exact of_decide_eq_true e (hS (par_bitsOk _) o ho).2.2.1

theorem seedsFixKey_needs_pass : one3.Fails (Faults.only .decodeShort) (one3.SeedsFixKey Faults.none) :=
  fails (ps := bentGive 1 [4, 1]) (t := falseShareB) (by decide +kernel) fun _ h hS => by
    obtain ⟨o, ho, e⟩ := heldB_sound h
    obtain ⟨-, -, -, ys, -, -, sh, hR, -⟩ := hS (par_bitsOk _) o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    rw [(hR 1 0 e.1.1 rfl).1, Option.any_some, (hR 1 0 e.1.1 rfl).2] at e
    exact absurd e.2 (by decide)

end Wit

end Gyre.Async
