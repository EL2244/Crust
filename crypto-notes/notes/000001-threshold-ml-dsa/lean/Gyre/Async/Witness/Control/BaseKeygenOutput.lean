import Gyre.Async.Witness.Control.BaseStage

namespace Gyre.Async

namespace ControlBase

open Gyre.Async.Wit

def regen : Sd := ⟨⟨0, .keygen, committee2, 5, 2, [some 6, some 7, some 8]⟩, blank2.chain⟩

def blankAgain : Out ℕ Z := outOf regen 6 (wiresOf regen 6 fun _ => 0) false

def reshareAgain : Sd := ⟨⟨0, .reshare, committee1, 6, 2, [some 9, some 10, some 11]⟩, blankAgain.chain⟩

def FirstCard (σ : St) : Prop := ∃ o, σ.Had (.holds o) ∧ o.sid.origin = g2 ∧ o.body.key = some (keyOf false)

def toCard (s : Sd) (as : List ℕ) : List (St → List Ac) :=
  toFix s as [1, 2, 3] ++ opens s .coms as ++ opens s .rho as ++ opens s .pub as ++
    [shows s as, keeps s (as.headD 0) [1, 2]]

theorem keygenOutput_keygen : keygenRun (Faults.only .keygenWithOutput) = true := by decide +kernel

theorem keygenOutput_regen : playOn one3 (Faults.only .keygenWithOutput) 3 (showsOf blank2 0) NoMsg
    ([fun _ => restart 3 blank2 ++ joins (reshare 1) [3, 4, 5]] ++ toCard (reshare 1) [3, 4, 5] ++
      [fun _ => [.stop 3, .stop 4, .stop 5] ++ restart 6 blank2 ++ joins regen [6, 7, 8]] ++
      toFix regen [6, 7, 8] [1, 2, 3] ++ opens regen .coms [6, 7, 8] ++ [shows regen [6, 7, 8]])
    (fun τ => endsWith 9 (showsOf blankAgain 6) τ &&
      heldB τ fun o => decide (o.sid.origin = g2 ∧ o.body.key = some (keyOf false))) = true := by
  decide +kernel

theorem keygenOutput_reshare : playOn one3 (Faults.only .keygenWithOutput) 9 (showsOf blankAgain 6) FirstCard
    ([fun _ => restart 9 blankAgain ++ joins reshareAgain [9, 10, 11]] ++ toCard reshareAgain [9, 10, 11])
    (fun τ => heldB τ fun o => decide (o.sid.origin = g2) && o.body.key.any fun y => decide (y ≠ keyOf false)) =
      true := by
  decide +kernel

theorem oneKey_needs_noOutput : one3.Fails (Faults.only .keygenWithOutput) one3.OneKey :=
  fails_of_stage (par_good _) (par_preFree _)
    (stage_next (par_preFree _) (keygenStage keygenOutput_keygen) keygenOutput_regen fun _ _ _ h hI =>
      (heldB_sound h).imp fun _ k => ⟨had_graft_right hI k.1, of_decide_eq_true k.2⟩)
    keygenOutput_reshare fun σ τ ⟨o, ho, e, k⟩ h hI hO => by
      obtain ⟨o', ho', h⟩ := heldB_sound h
      rw [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨e', y, k', hne⟩ := h
      exact of_decide_eq_true hne ((hO (par_bitsOk _)).2 o' o y _ (had_graft_right hI ho') (had_graft_left τ ho)
        (e'.trans e.symm) k' k)

end ControlBase

end Gyre.Async
