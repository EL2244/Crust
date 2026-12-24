import KeyMoves.Witness.FanoTools
import KeyMoves.Witness.LifeMore

/-! # A control: the padded load on a set-up of the kind pairs

* `padded_on_pairs_shows_key`: `Realizes` and `MovesHide` fail if a place draws a salt for a load on a set-up with no seeds.
* `padded_on_pairs_refused`: the step of the model refuses this salt, and with no salt it sends no term.

The committee is a large group of five lines with `f = 1`, and line 5 is named. -/
namespace KeyMoves.Witness
open Finset Function Common More

/-- `MovesHide` with the steps `f`. -/
def HidesIn (f : Steps) : Prop := ∀ (T : Sorts) (D : Design T) (C : Picks T) (e₁ e₂ e₃ : ℝ) (α : Type) (A : Environment T α), D.Ok e₁ e₂ e₃ → C.Ok D →
  Law.Calls Act.reads A 0 → (play (world (f T D C)) ({}, 0) A).map (·.1) = (play (host State.logs (f T D C 0)) {} A).map (·.1)
theorem hidesIn_step : HidesIn model = MovesHide := rfl
/-- Acts that read no entry of the table, and a test of the last reply. -/
theorem quiet_last {T : Sorts} {σ : Type} {h : Act T → σ → Tab T (Reply T × σ)} {xs s x} {φ : Reply T → Prop} (P : Prop → Prop)
    (e : ∃ z ∈ quiet h xs s, ∃ r ∈ still (h x z), P (φ r.1)) (t) : ∃ r ∈ tabVal t ((making xs (.ask x fun r => .ret (φ r))).serve h s), P r.1 := by
  obtain ⟨z, e, r, e', w⟩ := e
  refine ⟨(φ r.1, r.2), (quiet_val e t _).trans ((tabVal_bind ..).trans ?_), w⟩
  rcases e₂ : h x z with a | _ | _ <;> rw [e₂] at e' <;> cases e'
  rfl
/-- The steps of the model, but a place draws a salt on each kind of set-up. -/
def saltAny (T : Sorts) (D : Design T) (C : Picks T) (k : ℕ → T.V) (x : Act T) (st : State T) : Step T := match x with
  | .drawSalt p R su => do
    let _ ← st.member D p; let _ ← st.admitted D p su; let x := st.place p
    guard (x.rows.lookup R).isSome
    pure ([], st.put p { x with count := x.count + 1, salt := some ((p, x.count), R, su) })
  | x => step D C k x st

namespace PaddedOnPairs
/-- A set-up on pairs, a key on it and genesis. Then `act` asks line 1 for a salt. The request names line 1 as the only preparer. -/
def course (act : Act T₀ → Script T₀ Unit) : Script T₀ (Order T₀) := do
  enterAll wide (big 0)
  let z ← setUp wide (big 0) .pairs (big 0).all (big 0).all
  let G ← firstKey wide ⟨big 0, .pairs, (big 0).all, z.heard, z.list, false, [0, (3, 4)]⟩ 1 (5, 7)
  let n := ((← look).place 1).count
  act (.drawSalt 1 G.kid (z.su wide))
  pure ⟨name (.genesis G), big 0, G.kid, z.su wide, [1], [(1, n)]⟩
def ran := (course fun x => each [x] id).run (world (saltAny T₀ wide (picks wide))) (·.1) 0 ({}, 0)
@[irreducible] def acts : List (Act T₀) := (ran.map (·.2.2)).getD []
@[irreducible] def last : Act T₀ := (ran.map fun r => .sendTerm 1 r.1).getD (.restart 0)
/-- The value at 0 through the shown value, read as the point of line 1, and the point of the named line is the key. -/
def test (r : Reply T₀) : Prop := rings.through {1, 5} (fun j => if j = 1 then vec ((r.map (·.1)).getD []) else poly [0, (3, 4)] (rings.pt j)) 0 = (5, 7)
instance (r) : Decidable (test r) := by unfold test; infer_instance
set_option maxRecDepth 100000 in
theorem facts : (∃ z ∈ quiet (world (saltAny T₀ wide (picks wide))) acts ({}, 0), ∃ r ∈ still (world (saltAny T₀ wide (picks wide)) last z), test r.1) ∧
    (∃ z ∈ quiet (idealIn wide (picks wide) (saltAny T₀ wide (picks wide))) acts (({}, {}), 0),
      ∃ r ∈ still (idealIn wide (picks wide) (saltAny T₀ wide (picks wide)) last z), ¬ test r.1) ∧
    (∃ z ∈ quiet (host State.logs (saltAny T₀ wide (picks wide) 0)) acts {}, ∃ r ∈ still (host State.logs (saltAny T₀ wide (picks wide) 0) last z), ¬ test r.1) ∧
    ∀ o ∈ [Act.opensCoin, Act.weighs, Act.tests, Act.reads], acts.countP o = 0 ∧ o last = false := by decide +kernel
end PaddedOnPairs

open PaddedOnPairs in
/-- **The padded load needs seeds.** On the kind pairs the mask is zero and the degree is 0, so one preparer suffices, and its term is its point. With the
point of the named line this gives the key, on each table. The theorem speaks of the written simulator and of one key. -/
theorem padded_on_pairs_shows_key : ¬ RealizesIn saltAny ∧ ¬ HidesIn saltAny := by
  obtain ⟨a, b, c, d⟩ := facts
  have calls (o) (ho : o ∈ [Act.opensCoin, Act.weighs, Act.tests, Act.reads]) : Law.Calls o (making acts (.ask last fun r => .ret (test r))) 0 := by
    simpa [(d o ho).1] using making_calls o acts (A := .ask last fun r => .ret (test r)) (q := 0) ⟨by simp [(d o ho).2], fun _ => trivial⟩
  refine ⟨not_realizesIn _ wide_ok (picks_ok _) (calls _ (by simp)) (calls _ (by simp)) (calls _ (by simp)) (by simp) (quiet_last id a) (quiet_last Not b),
    fun h => ?_⟩
  have := congrArg (chance · id) (h _ _ _ _ _ _ _ _ wide_ok (picks_ok _) (calls _ (by simp)))
  simp only [chance, PMF.toOuterMeasure_map_apply] at this
  exact one_ne_zero ((chance_one (quiet_last id a)).symm.trans (this.trans (chance_zero (quiet_last Not c))))
/-- Under the steps of the model line 1 refuses the salt and the request. -/
theorem padded_on_pairs_refused :
    ((do refuse (.sendTerm 1 (← PaddedOnPairs.course refuse)) : Script T₀ Unit).ends (step wide (picks wide)) 0).isSome := by decide +kernel

end KeyMoves.Witness
