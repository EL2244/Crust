import Gyre.Async.Proof.Fallback.ActsMem
import Gyre.Async.Proof.Signing.ActsDeal
open Gyre.Async.Both.Move
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace Gyre.Async.Both.Two
open Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c d : Ctx K A P} {μ : Move₂ K A P} {x : Proc P A} {au : P → Signed P A → Bool}

def reads (s : Sid P A) : Fact P A → Prop
  | .pts s' .. | .made s' .. | .sent s' .. | .got s' .. => s' = s
  | _ => False
theorem position_add {r : List (Fact P A)} {s : Sid P A} (h : ∀ j sh, .joined s j sh ∉ r) :
    position { x with mem := r ++ x.mem } s = position x s := by
  unfold position Proc.joinedAt
  rw [List.findSome?_append, List.findSome?_eq_none_iff.2 fun y hy => ?_, Option.none_or]
  cases y with
  | joined s' j sh =>
    by_cases e : s' = s
    · subst e; exact absurd hy (h j sh)
    · exact if_neg e
  | _ => rfl

theorem running_state (σ : State P A) (pid : ℕ) : (μ.state σ).running pid = (σ.running pid).map μ.proc := by
  simp only [State.running, Move₂.state, List.getElem?_map]
  rcases σ.procs[pid]? with _ | y
  · rfl
  · by_cases h : y.up = true <;> simp [Option.filter, h, Move₂.up_proc]
def stmtIn : Pay P A → Option (Stmt P A)
  | .stmt st => some st
  | _ => none
def kept (au : P → Signed P A → Bool) (x : Proc P A) (s : Sid P A) (i : ℕ) (pay : Pay P A) : List (Fact P A) :=
  match stmtIn pay with
  | some st => if Ctx.stmtOk .none au s st.b i st then [.got s i pay] else []
  | none => if (x.frame s i pay.name).isNone then
      match pay.dealerHd with
      | some H => if (x.firstHd s H.b i).isNone then [.first s i H, .got s i pay]
        else if x.firstHd s H.b i = some H then [.got s i pay] else []
      | none => [.got s i pay]
    else []
theorem takeFrame_kept (q : P) (fr : Frame P A) : c.takeFrame .none au x q fr =
    if (c.live x fr.sid).any (fun y => decide (y.1 = fr.dst ∧ fr.src ≠ y.1)) && decide (fr.sid.party fr.src = some q) &&
      decide (fr.sid.life fr.src = some fr.srcLife ∧ fr.sid.life fr.dst = some fr.dstLife) then
      kept au x fr.sid fr.src fr.pay else [] := by
  obtain ⟨s, i, a, l, b, pay⟩ := fr
  cases pay <;> rfl
theorem take_unjoined (q : P) (m : Msg P A) (s : Sid P A) (j : ℕ) (sh : Share A) : .joined s j sh ∉ c.take .none au x q m := by
  intro hy
  cases m with
  | frame fr =>
    simp only [Ctx.take, Ctx.takeFrame] at hy
    repeat' split at hy
    all_goals simp at hy
  | give s j v =>
    simp only [Ctx.take, Ctx.takeGive] at hy
    split at hy <;> simp at hy
  | obj => cases hy
theorem take_other {q : P} {fr : Frame P A} (h : fr.sid.party fr.src ≠ some q) : c.take .none au x q (.frame fr) = [] := by
  simp [Ctx.take, Ctx.takeFrame, h]
end Gyre.Async.Both.Two
