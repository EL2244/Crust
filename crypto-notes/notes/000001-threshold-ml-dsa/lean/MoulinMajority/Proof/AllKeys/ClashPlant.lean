import Moulin.Proof.Chain.GateInst
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.AllKeys
open Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
variable (C : Caps)

abbrev Plants := (ℕ → Option Pair) × (ℕ → Option Omega) × (ℕ → Option Moulin.Proof.Quotient)
def Plants.none : Plants := (fun _ => Option.none, fun _ => Option.none, fun _ => Option.none)
def stepP (ω₀ : Option Omega) (qm₀ : Option Moulin.Proof.Quotient) : (x : IdealSigner.Step) → KeyState → X (Option (x.Value × KeyState))
  | .seed j, k => match k.runs.lookup j with
    | some x@{ ω := Option.none, .. } => (fun ω => some (ω, k.put j { x with ω := ω })) <$>
        (if j = 0 then ω₀.elim (sample (unif Omega)) pure else sample (unif Omega))
    | _ => pure Option.none
  | .publish, k => match k.runs.lookup 0, k.shown with
    | some { ω := some ω, .. }, Option.none => do
      let A ← call (Ora.a (rhoOf ω)); let qm ← qm₀.elim (sample (unif Moulin.Proof.Quotient)) pure
      let Tz := opened A k.s qm; let b := bits k.cls.row k.s
      pure (some ((b, Tz), { k with
        shown := some (qm, Tz), live := if Lives b Tz then some (⟨rhoOf ω, A, high (Moulin.Proof.reduced Tz)⟩, Moulin.Proof.reduced Tz) else Option.none }))
    | _, _ => pure Option.none
  | x, k => step C x k
def answerP (w : Plants) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .key cls, l => if l.length < C.keys then
      (fun s => (some l.length, l ++ [⟨cls, s, [], Option.none, Option.none, ⟨[], []⟩⟩])) <$> (w.1 l.length).elim (sample keyLaw) pure
    else pure (Option.none, l)
  | .under κ x, l => IdealSigner.answer C (stepP C (w.2.1 κ) (w.2.2 κ)) (.under κ x) l
  | x, l => IdealSigner.answer C (step C) x l
def hostP (w : Plants) : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then answerP C w (.under κ (.use u)) l else pure (Option.none, l)
  | x, l => answerP C w x l

def Plants.putS (i : ℕ) (v : Pair) (w : Plants) : Plants := (update w.1 i (some v), w.2)
def Plants.putO (i : ℕ) (v : Omega) (w : Plants) : Plants := (w.1, update w.2.1 i (some v), w.2.2)
def Plants.putQ (i : ℕ) (v : Moulin.Proof.Quotient) (w : Plants) : Plants := (w.1, w.2.1, update w.2.2 i (some v))
def DrawsS (i : ℕ) (x : Call) (l : List KeyState) : Prop := (∃ cls, x = .key cls) ∧ l.length = i ∧ i < C.keys
def DrawsO (i : ℕ) (x : Call) (l : List KeyState) : Prop :=
  x = .under i (.seed 0) ∧ ∃ k ∈ l[i]?, ∃ r ∈ k.runs.lookup 0, r.ω = Option.none
def DrawsQ (i : ℕ) (x : Call) (l : List KeyState) : Prop :=
  x = .under i .publish ∧ ∃ k ∈ l[i]?, (∃ r ∈ k.runs.lookup 0, r.ω ≠ Option.none) ∧ k.shown = Option.none
theorem stepP_none : stepP C Option.none Option.none = step C := by
  funext x k
  cases x with
  | seed j =>
    simp only [stepP, step]
    rcases List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · split_ifs <;> rfl
    · rfl
  | publish => rfl
  | _ => rfl
theorem hostP_none : hostP C Plants.none = fun x l => match x, l with
    | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then IdealSigner.answer C (step C) (.under κ (.use u)) l
        else pure (Option.none, l)
    | x, l => IdealSigner.answer C (step C) x l := by
  funext x l
  rcases x with z | cls | ⟨κ, _ | _ | _ | _ | u⟩
  all_goals first | rfl | simp [hostP, answerP, Plants.none, stepP_none]
end MoulinMajority.AllKeys
