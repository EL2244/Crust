import Moulin.Proof.Lines.Chain.Plan
open Common Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Rows
open Moulin.Proof.Lines.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Common (Game)

variable (C : Caps)
def number : Use → ℕ | .draw no | .block no _ | .commit no .. | .test no .. | .release no _ => no
def kind (_ : ℕ) : Class := .c32
def step : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .mask j rid, k => if k.runs.lookup j = none ∧ k.runs.length ≤ C.resharings ∧ (j = 0 ∨ k.live.isSome) then do
      let D := k.s.1 - (← sample (each _ fun _ => gauss sW))
      pure (some (D, { k with runs := k.runs ++ [(j, ⟨rid, D, none, none⟩)] }))
    else pure none
  | .seed j, k => match k.runs.lookup j with
    | some x@{ ω := none, .. } => (fun ω => some (ω, k.put j { x with ω := ω })) <$> sample (unif Omega)
    | _ => pure none
  | .sums j, k => match k.runs.lookup j with
    | some x@{ ω := some ω, Xi := none, .. } => do
      let Xi := weigh (← call (Ora.tie x.rid ω)) k.s.1 + (← sample (each _ fun _ => gauss sW))
      pure (some (Xi, k.put j { x with Xi := Xi }))
    | _ => pure none
  | .publish, k => match k.runs.lookup 0, k.shown with
    | some { ω := some ω, .. }, none => do
      let A ← call (Ora.a (rhoOf ω)); let qm ← sample (unif Quotient)
      let Tz := opened A k.s qm; let b := bits k.cls.row k.s
      pure (some ((b, Tz), { k with
        shown := some (qm, Tz), live := if Lives b Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none }))
    | _, _ => pure none
  | .use u, k => match k.live with
    | some (pk, _) => Option.map (fun r => (r.1, { k with tries := r.2 })) <$>
        use C (fun y => call (Ora.h y)) (kind (number u)).row k.s pk u k.tries
    | none => pure none

def signs : Game Unit Call.Reply Output := .on Ora.law (pure ((), [])) (answer C (step C)) verdict
end Moulin.Proof.Lines.Rows
end
noncomputable section
namespace Moulin.Proof.Lines.Rows
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box
open Shared.Gauss (Chal Key selfTarget)
open Common (Game Layer Gains Nothing Closed Sends odds)
open Common.Hop (lower)
open Shared.Gauss.Numbers (RealPair gaussAt coin)
open Moulin.Sampler (weights spread)

def reply (code : Row → PK → Vec 6 Fq → (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))) :
    (x : Ask) → State → Common.P (x.Reply × State)
  | .f y, s => (·, s) <$> Chain.read s.set y
  | .opens cls rho, s => pure (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s))
  | .use u, s => match s.named with
    | some (_, rho) => (fun | some x => (some x.1, { s with tries := x.2.1, set := x.2.2 }) | none => (none, s)) <$>
        code (kind (number u)).row (s.pk rho) s.T u (s.tries, s.set)
    | none => pure (none, s)

end Moulin.Proof.Lines.Rows
end
noncomputable section
namespace Moulin.Proof.Lines.Rows
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box MeasureTheory
open Shared.Gauss (Chal Key)
open Common (Game Layer Gains)
open Shared.Gauss.Numbers (RealPair gaussAt onCoset coin chance)
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
variable (C : Caps)

def ideal (m : Form) : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .publish, k => match k.runs.lookup 0, k.shown with
    | some { ω := some ω, .. }, none => do
      let A ← call (Ora.a (rhoOf ω)); let U ← sample (unif Quotient); let T := Common.image A k.s
      pure (some (((true, true), raised T U), { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) }))
    | _, _ => pure none
  | .use u, k => step C (.use u) k
  | x, k => if m = .moved then moves C none x k else step C x k
def single (m : Form) : Game Unit Call.Reply Output :=
  .on Ora.law (pure ((), [])) (answer (one C) (ideal C m)) fun o l => verdict o (passing l)

def core (m : Mode) (good : Bool) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (Common.image A s)))
  (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2)
  fun o σ => (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → ∀ k, Good k σ.2.A))) <$> ending o σ.2

def Tests : Prop := ∀ C B, (signs (one C)).chance B ≤ (single C .tested).chance B
def Moves : Prop := ∀ C B (a : ℝ), 1 < a → a ≤ 2 ^ 16 → (single C .tested).chance B ≤
  eTable + psibar a ^ ((1 + C.resharings) / a) * (single C .moved).chance B ^ (1 - 1 / a)
def Plants : Prop := ∀ C B, (single C .moved).chance B ≤ (core C .real false).chance ((toCore C).run B)
def Guards : Prop := Matrices → ∀ C B, (core C .real false).chance B ≤ (core C .real true).chance B + eMatrix
def Dithers : Prop := Fits → ∀ C B, (core C .real true).chance B ≤ dithered ^ (Kit.m * C.blocks) * (core C .split true).chance B
def Tilts : Prop := ∀ C (L : Constants) (B : Chain.Inner), Premises L →
  let N : ℕ := L.charged C.blocks C.opens
  (core C .split true).chance B ≤
    (L.s0 ^ N * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * (core C .sim true).chance B ^ (((L.a : ℝ) - 1) / L.a) + N * L.eps
def Sets : Prop := ∀ C B (v : Gains), v.Bounds Ask.isOra B → let n := 34 * C.opens + 6
  Near ((core C .sim true).chance B) ((core C .set true).chance B) (v.freshX 1 n C.opens eCell) (v.freshE 1 n C.opens eCell)
def Swaps : Prop := Fits → ∀ C B, (core C .set true).chance B ≤ swapped ^ C.opens * (core C .first true).chance B
end Moulin.Proof.Lines.Rows
end
