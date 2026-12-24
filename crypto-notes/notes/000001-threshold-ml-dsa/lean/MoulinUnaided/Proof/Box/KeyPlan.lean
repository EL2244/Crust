import MoulinUnaided.Proof.Box.Plan
import MoulinUnaided.Whole.KeyWhole
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (O : Table)

def State.Hides (s : State G) : Prop := ∃ x ∈ s.tosses,
  ¬ OnCurve x.1 (fun p => x.2.1 none (.inl p)) (fun j p => x.2.1 (some j) (.inl p)) ∧
    OnCurve x.1 (said x.2.2 (x.2.1 none)) fun j => said x.2.2 (x.2.1 (some j))
def Fools (ρ : ℕ) (rid : Dig) (held : Party G → Held) (γ : Ghost) (d1 : Vec 5 Fp) (a : Mv Fp) : Prop :=
  let g := O (.tie rid γ.2.2); let dq := shifted a.1 d1
  ∃ s1 : Vec 5 ℤ, size s1 ≤ 15 ∧ (fun i => (s1 i : Fp)) = γ.1 + d1 ∧ ¬ OnCurve ρ (modq s1) (fun j => (held j).2.1 + modq dq) ∧
    OnCurve ρ (fun l => (((weighed g (γ.1 + d1) l + γ.2.1 l - a.2 l).valMinAbs - weigh g dq l : ℤ) : Fq))
      fun j => listed g (held j).2
structure Log where (ghost : ℕ → Option Ghost) (fooled : Prop)
def State.Fooling (s : State G) (ghost : ℕ → Option Ghost) : Call G → Prop
  | .net r j (.sums d _ a) => ∃ u ∈ s.runs[r]?, lead u.parties = some j ∧ ∃ γ ∈ ghost r, match (s.place r j).stage with
    | .made .. => Fools O u.home u.sid (s.held r) γ 0 a
    | .resharing .. => Fools O u.home u.sid (s.held r) γ d.v.s.1 a
    | _ => False
  | _ => False
def Log.after (l : Log) (s : State G) (x : Call G) (s' : State G) : Log :=
  ⟨if (s.named x).isSome then update l.ghost s.runs.length (s.ghost x s') else l.ghost, l.fooled ∨ s.Fooling O l.ghost x⟩
def logged (x : Call G) (s : State G × Log) : PMF (x.Reply × State G × Log) :=
  (fixed O (answer x s.1)).map fun r => (r.1, r.2, s.2.after O s.1 x r.2)
def chanceLogged (A : Attacker G Unit) (E : State G → Log → Prop) : ℝ≥0∞ :=
  Hop.val (logged O) (fun _ s => if E s.1 s.2 then 1 else 0) (A ()) (.init, ⟨fun _ => none, False⟩)
def Good : Prop := ∀ (r : Dig) (φ : Vec 5 Fq) (a b : Fin 21 → Fq), φ ≠ 0 → avg (unif Omega) (fun ω =>
  if ∀ l, weighed (O (.tie r ω)) φ l = a l ∨ weighed (O (.tie r ω)) φ l = b l then 1 else 0) ≤ 3 / 2 ^ 148
def State.Broken (s : State G) : Prop :=
  ∃ of, ¬ ∃ k, ∀ x ∈ s.reports, x.2.of = of → x.2.run ∈ s.fair → s.Whole (O (.a x.2.rho)) x.2 k

def Rarely : Prop := ∀ (p : X Bool) (d : ℝ≥0∞), (∀ O, Good O → fixed O p true ≤ d) →
  lazy Ora.law p (fun _ => none) true ≤ d + 1 / 2 ^ 148
def Fooled : Prop := ∀ (G : Setup) O (A : Attacker G Unit), G.Ok → Good O →
  chanceLogged O A (fun _ l => l.fooled) ≤ (G.R + G.Rh) * (3 / 2 ^ 148)
def Tested' : Prop := ∀ (c : Proof.Class) s, InRange s → Proof.bits c.row s = (true, true) → Passes c.row s
end MoulinUnaided.Box
