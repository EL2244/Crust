import Proof.Model.Logic

/-!
# Runs that end with the first return

`returns_with step ret P s`: every run from `s` reaches a state of `ret`, and `P` holds after the one
step from there.
-/

namespace FrodoAsm

variable {S : Type}

/-- The steps from states that are not at a return. -/
def body (step : S → S → Prop) (ret : S → Prop) (s s' : S) : Prop := ¬ ret s ∧ step s s'

def returns_with (step : S → S → Prop) (ret P : S → Prop) : S → Prop :=
  surely (body step ret) fun r => ret r ∧ after (step r) P

/-- From each state of `pre` the run returns with `post`, and with `frame` between its first
state and its last. -/
def calls (step : S → S → Prop) (ret pre post : S → Prop) (frame : S → S → Prop) : Prop :=
  ∀ s, pre s → returns_with step ret (fun s' => post s' ∧ frame s s') s

theorem returns_with_mono {step : S → S → Prop} {ret P Q : S → Prop} (h : ∀ s, P s → Q s) {s : S}
    (hs : returns_with step ret P s) : returns_with step ret Q s :=
  surely_mono (fun _ hr => ⟨hr.1, after_mono h hr.2⟩) hs

theorem surely_of_returns_with {step : S → S → Prop} {ret P : S → Prop} {s : S}
    (h : returns_with step ret P s) : surely step P s := by
  unfold returns_with at h
  induction h with
  | now h => exact .later h.2.1 fun s' hs => .now (h.2.2 s' hs)
  | later h _ ih =>
    obtain ⟨s', hs'⟩ := h
    exact .later ⟨s', hs'.2⟩ fun t ht => ih t ⟨hs'.1, ht⟩

end FrodoAsm
