import Glaze.Committees.Statement.Core
import Ogive.Proof.Core.All
import Ogive.Proof.Plan.Attempt
/-! # The core: runs, plans and the games between -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Real Ogive
open Finset hiding image
open scoped ENNReal
open Ogive.Three (Kind Known Sound hiddenSet knownCount triple Hidden Errors)
open Ogive.Core (State Stage vector forged Start start base ro Table pickAt Stake)
open Ogive.Core.Fresh (worth)
open Rime.Constants (Good ec)
open AllLive.Proof (Balanced)
variable {Γ : Setting} {σ : Type}

/-- The exact laws. -/
def exact (Γ : Setting) : Laws := ⟨some <$> Γ.ρ.dist.exact, Γ.ρ.exactNonce, Γ.ρ.exactCount⟩
/-- What a first deal needs. -/
def Fine (w : Start) (r : Γ.Party → Pair) : Prop := Good w.a.2 ∧ Balanced w.g ∧ (Three.model Γ).check r w.s
def Fair (w : Start) (dealt : Bool) : Call Γ → Prop
  | .deal r => dealt ∨ Fine w r
  | _ => True
/-- The run of a caller from a state. It stops with false at a call that is not fair. -/
def run (dealt : σ → Bool) (host : (c : Call Γ) → σ → P (c.Reply × σ)) (last : Bytes × Sig → σ → P Bool) (w : Start) :
    Prog (Call Γ) Call.Reply (Bytes × Sig) → σ → P Bool
  | .ret o, s => last o s
  | .draw q k, s => .draw q fun b => run dealt host last w (k b) s
  | .ask c k, s => if Fair w (dealt s) c then host c s >>= fun y => run dealt host last w (k y.1) y.2 else pure false
variable (τ : Test) (Λ : Laws) (χ : PMF Pair) (B : Caller Γ)
/-- The core on the table. -/
def host (w : Start) (c : Call Γ) (s : State (model Γ τ)) : P (c.Reply × State (model Γ τ)) := (answer τ Λ w.a.2 w.s c s).via (base w.g)
abbrev strictRun (w : Start) := run (fun s : State (model Γ τ) => s.key.isSome) (host τ Λ w) (Core.Exact.last w) w
def strict : ℝ≥0∞ := mean (start χ) fun w => worth (strictRun τ Λ w (B w.a) ⟨none, [], []⟩) fun _ => none

/-- A plan of Ogive's simulator with the residue that opens. -/
abbrev Plan (Γ : Setting) (τ : Test) := Core.Plan (model Γ τ) × Option Γ.ρ.Circle
abbrev Plans (Γ : Setting) (τ : Test) := (Γ.Party → Pair) → Kind Γ → Known Γ → Γ.ρ.Wrap → PMF (Plan Γ τ)
variable {τ} in
/-- The state after a completion on the plan p. -/
def settled (A : Mat) (s : Core.Sim.State (model Γ τ)) (j : ℕ) (mu : Bytes) (k : Kind Γ) (x : Known Γ) (p : Core.Plan (model Γ τ)) : Core.Sim.State (model Γ τ) :=
  { s with
    attempts := s.attempts.set j (k, x, .placed p.z), placed := mu :: s.placed
    written := p.u.elim s.written fun u => Core.Sim.write s.written (inputs mu (Core.Sim.cellsAt (ρ := Γ.ρ) A p.w u)) p.o }
variable {τ} in
/-- The answers, where a completion draws a plan and writes its eight values. -/
def planAnswer (w : Start) (pl : Plans Γ τ) : (c : Call Γ) → Core.Sim.State (model Γ τ) → P (c.Reply × Core.Sim.State (model Γ τ))
  | .hash y, s => (·, s) <$> Core.Sim.read (base w.g) s y
  | .deal r, s => pure (if s.key.isSome then (none, s) else (some (image w.a.2 w.s), { s with key := some (r, image w.a.2 w.s) }))
  | .toss k, s => if s.key.isSome ∧ s.attempts.length < Γ.Qa then
      (fun x => (some x, { s with attempts := s.attempts ++ [(k, x, .tossed)] })) <$> sample (coins Γ) else pure (none, s)
  | .complete j off mu, s => match s.key, s.attempts[j]? with
    | some (r, _), some (k, x, .tossed) => if mu.length = 64 then
        (fun p => (some (p.1.v, p.1.pick, p.2), settled w.a.2 s j mu k x p.1)) <$> sample (pl r k x off) else pure (none, s)
    | _, _ => pure (none, s)
  | .release j, s => pure (match s.attempts[j]? with | some (_, _, .placed z) => z | _ => none, s)
variable {τ} in
abbrev planRun (w : Start) (pl : Plans Γ τ) := run (fun s : Core.Sim.State (model Γ τ) => s.key.isSome) (planAnswer w pl) (Core.Sim.last (base w.g) w.a) w
variable {τ} in
def planned (pl : Start → Plans Γ τ) : ℝ≥0∞ := mean (start χ) fun w => worth (planRun w (pl w) (B w.a) Core.Sim.start) fun _ => none
section
variable (A : Mat) (g : Table) (s : Pair)
def nonces (k : Kind Γ) : PMF (Fin 3 → Pair) := each 3 fun i => if i ∈ hiddenSet k.1 then Λ.nonce A else pure 0
/-- The response, if the residue passes. -/
def reply (v : Option Γ.ρ.Circle) (y : Fin 3 → Pair) (c : Rime.Challenge) : Option (Vec 5 ℤ) :=
  if ∃ u ∈ v, τ.Passes u then some ((∑ i, y i).1 + scale c s.1) else none
/-- The real attempt, on eight new values of the hash. -/
def realPlan : Plans Γ τ := fun r k x off => do
  let y ← nonces Λ A k
  let v := Core.valuesOf (M := model Γ τ) A k y; let w := (model Γ τ).sum A k x off v
  let o ← unif (Fin 8 → Out)
  let p := pickAt (ρ := Γ.ρ) .three g (vector (M := model Γ τ) A s r) (Core.Sim.cellsAt (ρ := Γ.ρ) A w 0) o
  let n ← p.elim (pure none) fun p => opens Λ A s r k x p.c y
  pure (⟨v, w, some 0, o, p, p.bind fun p => reply τ s n y p.c⟩, n)
/-- The ideal attempt: that of Ogive's core, and then the residue. -/
def idealPlan : Plans Γ τ := fun r k x off => do
  let p ← Core.idealPlan (M := model Γ τ) A g r (image A s) k x off
  pure (p, ← p.pick.elim (pure none) fun q => redraw τ A r k x q.c p.z.isSome)
end
theorem worth_false (T : Core.Cover) : worth (pure false) T = 0 := by show (PMF.pure false) true = 0; simp
theorem planned_ne_top {τ} (pl : Start → Plans Γ τ) : planned χ B pl ≠ ⊤ := mean_ne_top _ fun _ => PMF.coe_le_one _ _
theorem strict_ne_top : strict τ Λ χ B ≠ ⊤ := mean_ne_top _ fun _ => PMF.coe_le_one _ _
end Glaze.Committees
