import Selection.Spec.Single
import Faest.Proof.ProbSim
/-! The games of the proof, with the other functions fixed and the hashes sampled lazily. -/
namespace Selection.Single
open Faest Scheme
open Faest.Prog hiding pure bind
variable {S : Scheme} {α τ ρ : Type}

abbrev P0 := Prog Sig.empty

def ev (f : S.Others) (p : Prog S.O α) : P0 α := p.lift (S := S.O) (S' := Sig.empty) fun q => .pure (f q)
def rom (f : S.Others) : Handler S.All Sig.empty (Cache S) := fun q c => ev f (S.lazy q c)
def run (f : S.Others) (p : Prog S.All α) (c : Cache S) : P0 (α × Cache S) := p.simulate (rom f) c

theorem probOthers_eq (f : S.Others) (p : Prog S.O Bool) :
    S.probOthers f p = (ev f p).expect fun b => ind (b = true) := prob_eq _
theorem ev_bind {β} (f : S.Others) (p : Prog S.O α) (g : α → Prog S.O β) :
    ev f (p.bind g) = (ev f p).bind fun a => ev f (g a) := lift_bind ..
theorem ev_simulate (f : S.Others) (p : Prog S.All α) (c) : ev f (p.simulate S.lazy c) = run f p c :=
  lift_simulate (S := S.All) S.lazy _ p c
theorem probROM_eq (f : S.Others) (p : Prog S.All Bool) :
    S.probROM f p = (run f p {}).expect fun r => ind (r.1 = true) := by
  simp only [Scheme.probROM, probOthers_eq, bind_eq, pure_eq, ev_bind, ev_simulate, expect_bind]; rfl
theorem run_bind {β} (f : S.Others) (p : Prog S.All α) (g : α → Prog S.All β) (c) :
    run f (p.bind g) c = (run f p c).bind fun r => run f (g r.1) r.2 := simulate_bind ..
@[simp] theorem run_pure (f : S.Others) (a : α) (c) : run f (.pure a) c = .pure (a, c) := rfl
theorem run_others (f : S.Others) (p : Prog S.O α) (c) :
    run f (S.others p) c = (ev f p).bind fun a => .pure (a, c) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact ih (f q)

/-- A signer whose sessions have type `τ`, with further state `ρ`. -/
structure Signer (S : Scheme) (τ ρ : Type) where
  fn : (q : S.All.Q) → ρ → P0 (S.All.R q × ρ)
  src : Bool → P0 τ
  pub : τ → S.Pub
  fin : τ → Bits → ρ → P0 ((S.Hidden × List S.K) × ρ)

def Signer.serve (G : Signer S τ ρ) : Handler S.PreSig Sig.empty (List τ × List (Option τ) × ρ)
  | .fn q, s => (G.fn q s.2.2).bind fun r => .pure (r.1, s.1, s.2.1, r.2)
  | .pre k, s => (s.1.head?.elim (G.src k) .pure).bind fun t => .pure (G.pub t, s.1.tail, s.2.1 ++ [some t], s.2.2)
  | .fin j μ, s => (s.2.1.getD j none).elim (.pure (none, s)) fun t =>
    (G.fin t μ s.2.2).bind fun r => .pure (some r.1, s.1, s.2.1.set j none, r.2)

/-- The expected value of `F` on the output and the further state. -/
def Signer.value (G : Signer S τ ρ) (A : Prog S.PreSig α) (waiting : List τ) (r : ρ) (F : α → ρ → Rat) : Rat :=
  (A.simulate G.serve (waiting, [], r)).expect fun x => F x.1 x.2.2.2

abbrev Rest (S : Scheme) := Book S × Cache S

def inRom (f : S.Others) (p : Prog S.All (α × Book S)) (c : Cache S) : P0 (α × Rest S) :=
  (run f p c).bind fun r => .pure (r.1.1, r.1.2, r.2)

/-- Sessions are drawn from `src` and completed by `late` at `Fin`. -/
def booked (f : S.Others) (src : Bool → P0 τ) (pub : τ → S.Pub) (late : τ → P0 S.Session) : Signer S τ (Rest S) where
  fn q r := inRom f (S.callBook q r.1) r.2
  src := src
  pub := pub
  fin t μ r := (late t).bind fun u => inRom f (S.finBook u μ r.1) r.2

def whole (f : S.Others) (src : Bool → P0 S.Session) : Signer S S.Session (Rest S) := booked f src (·.2.1) .pure

def uniformRow (S : Scheme) : P0 S.Row := vec (bits S.h) S.c

def lateRow (f : S.Others) (p : S.Presig) : P0 S.Session :=
  (uniformRow S).bind fun R => (ev f (S.sel R)).bind fun ch => .pure (R, p.1, p.2.1, S.phi ch p.2.2)

/-- Game 1, with each row drawn at `Fin`. -/
def game1 (f : S.Others) (pk : S.PK) (w : S.Key) : Signer S S.Presig (Rest S) :=
  booked f (fun k => ev f (S.preBy k pk w)) (·.1) (lateRow f)

noncomputable def win (f : S.Others) (pk : S.PK) (signed : List Bits) (c : Cache S) (out : Bits × S.Signature) : Rat :=
  (run f (S.check pk out.1 out.2) c).expect fun r => ind (r.1 = true ∧ out.1 ∉ signed)

noncomputable def winOrBad (f : S.Others) (pk : S.PK) (out : Bits × S.Signature) (r : Rest S) : Rat :=
  (run f (S.check pk out.1 out.2) r.2).expect fun x => ind ((x.1 = true ∧ out.1 ∉ r.1.signed) ∨ r.1.bad = true)

end Selection.Single
