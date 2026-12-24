import Moulin.Proof.Lines.Chain.Spec
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box MeasureTheory
open Shared.Gauss (Chal Key)
open Common (Game Layer Gains)
open Shared.Gauss.Numbers (RealPair gaussAt onCoset coin chance)
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
variable (C : Caps)

inductive Form | tested | moved
def ideal (m : Form) : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .publish, k => match k.runs.lookup 0, k.shown with
    | some { ω := some ω, .. }, none => do
      let A ← call (Ora.a (rhoOf ω)); let U ← sample (unif Quotient); let T := Common.image A k.s
      pure (some (((true, true), raised T U), { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) }))
    | _, _ => pure none
  | .use u, k => step C (.use u) k
  | x, k => if m = .moved then moves C none x k else step C x k
def passing (l : List KeyState) : List KeyState := l.map fun k => if Passes k.cls.row k.s then k else { k with live := none }
def single (m : Form) : Game Unit Call.Reply Output :=
  .on Ora.law (pure ((), [])) (answer (one C) (ideal C m)) fun o l => verdict o (passing l)

def mix {Y β : Type} [MeasurableSpace Y] [Inhabited β] (ν : Measure Y) (K : Y → PMF β) : PMF β :=
  if h : ∑' b, ∫⁻ y, K y b ∂ν = 1 then ⟨fun b => ∫⁻ y, K y b ∂ν, h ▸ ENNReal.summable.hasSum⟩ else pure default
def rest (d : ℕ × ℕ) (lift : ℕ) : ℝ := √(width d ^ 2 - gain lift ^ 2)
def blur (r : Row) (A : Mat) (μ : RealPair) (w : Vec 6 Fq) : PMF Pair := mix (γ (Fin 2816)) fun z =>
  onCoset A (gaussAt (rest r.d1 r.lift1) (rest r.d2 r.lift2)
    (μ + ((gain r.lift1 • fun k : Fin 1280 => z ⟨k, by omega⟩, gain r.lift2 • fun k : Fin 1536 => z ⟨1280 + k, by omega⟩) : RealPair))) w
inductive Mode | real | split | sim | set | first
def late (m : Mode) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) :
    (u : Use) → Attempts × Cover → Common.P (Option (u.Value × Attempts × Cover))
  | .commit no i msg aw sh, (t, set) => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (read set) pk msg; let w ← sample (unif (Vec 6 Fq)); let wt := digits w aw sh
        let o ← sample (unif (Fin 16 → Out)); let set := if m = .set then set.put (points r pk.A mu wt) o else set
        let p ← pickOffset r (read set) pk.A mu wt
        pure (some (w, { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus }, set))
      else pure none
    | _ => pure none
  | .release no i, (t, set) => match t.get no i with
    | some τ@{ stage := .gated _ w (some p) c gv, .. } => if p.c = c then do
        let acc ← sample (if m = .split then
          (unif Coin).map fun u => decide (Accepts r gv (gv - (logRatio r τ.x s c + u.gn))) else coin (rate r gv))
        let v : RealPair := if m = .split then (fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ)) else 0
        let Z ← sample (blur r pk.A (centre r τ + v) (w + scale c T))
        pure (some (if acc then some (modq Z.1) else none, t.put no i { τ with stage := .done }, set))
      else pure none
    | _ => pure none
  | u, x => simulate C r pk T u x
def code (m : Mode) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) (u : Use) (x : Attempts × Cover) :
    Common.P (Option (u.Value × Attempts × Cover)) := match m with
  | .real => Option.map (fun y => (y.1, y.2, x.2)) <$> use C (read x.2) r s pk u x.1
  | .first => simulate C r pk T u x
  | m => late C m s r pk T u x
def core (m : Mode) (good : Bool) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (Common.image A s)))
  (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2)
  fun o σ => (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → Good n.1 σ.2.A))) <$> ending o σ.2

def Picked (c : Chal) : Prop := (∃ o, c = sampleInBall o) ∧ Filter c

def Cells : Prop := ∀ r A mu aw sh y,
  chance (unif (Vec 6 Fq)) (fun w => ∃ j, points r A mu (digits w aw sh) j = y) ≤ .ofReal eCell

def Splits : Prop := ∀ C B, (signs C).chance B ≤ ∑ κ ∈ range C.keys, (signs (one C)).chance ((toOne C κ).run B)
def Tests : Prop := ∀ C B, (signs (one C)).chance B ≤ (single C .tested).chance B
def Moves : Prop := ∀ C B (a : ℝ), 1 < a → a ≤ 2 ^ 16 → (single C .tested).chance B ≤
  eTable + psibar a ^ ((1 + C.resharings) / a) * (single C .moved).chance B ^ (1 - 1 / a)
def Plants : Prop := ∀ C B, (single C .moved).chance B ≤ (core C .real false).chance ((toCore C).run B)
def Guards : Prop := Matrices → ∀ C B, (core C .real false).chance B ≤ (core C .real true).chance B + eMatrix
def Dithers : Prop := Fits → ∀ C B, (core C .real true).chance B ≤ dithered ^ (Kit.m * C.blocks) * (core C .split true).chance B
def Tilts : Prop := ∀ C L B, Premises L → let N : ℕ := L.charged C.blocks C.opens
  (core C .split true).chance B ≤
    (L.s0 ^ N * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * (core C .sim true).chance B ^ (((L.a : ℝ) - 1) / L.a) + N * L.eps
def Sets : Prop := ∀ C B (v : Gains), v.Bounds Ask.isOra B → let n := 34 * C.opens + 6
  Near ((core C .sim true).chance B) ((core C .set true).chance B) (v.freshX 1 n C.opens eCell) (v.freshE 1 n C.opens eCell)
def Swaps : Prop := Fits → ∀ C B, (core C .set true).chance B ≤ swapped ^ C.opens * (core C .first true).chance B
def Ends : Prop := ∀ C B, (core C .first true).chance B ≤
  mlwe ((toKey C).run B) + Shared.Gauss.selfTarget ((toSis C).run B) + eKey
end Moulin.Proof.Lines.Chain
