import Moulin.Proof.Chain.Plan
import MoulinMajority.Model.Reduction
open Common Moulin.Proof.Chain
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Finset Function Shared.Games Common MeasureTheory
open Shared.Gauss (Chal Key)
open Common (Game Layer Gains)
open Shared.Gauss.Numbers (RealPair gaussAt onCoset coin chance)
open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad
variable (C : Caps)

def ideal (m : Form) : (x : Step) → KeyState → X (Option (x.Value × KeyState))
  | .publish, k => match k.runs.lookup 0, k.shown with
    | some { ω := some ω, .. }, none => do
      let A ← call (Ora.a (rhoOf ω)); let U ← sample (unif Moulin.Proof.Quotient); let T := Common.image A k.s
      pure (some (((true, true), raised T U), { k with shown := some (U, raised T U), live := some (⟨rhoOf ω, A, high T⟩, T) }))
    | _, _ => pure none
  | .use u, k => step C (.use u) k
  | x, k => if m = .moved then keygenFree C none x k else step C x k
def single (m : Form) : Game Unit Call.Reply Output :=
  .on Ora.law (pure ((), [])) (answer (one C) (ideal C m)) fun o l => verdict o (passing l)

def late (m : Mode) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) :
    (u : Use) → Attempts × Cover → P (Option (u.Value × Attempts × Cover))
  | .commit no i msg Wq, (t, set) => match t.get no i with
    | some τ@{ stage := .made, .. } => if t.mus.length < C.opens then do
        let mu ← digest (Chain.read set) pk msg; let w ← sample (unif (Vec 6 Fq)); let wt := enc' 14 (w + Wq)
        let o ← sample (unif (Fin 16 → Out)); let set := if m = .set then set.put (points r pk.A mu wt) o else set
        let p ← pickOffset r (Chain.read set) pk.A mu wt
        pure (some (w, { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus }, set))
      else pure none
    | _ => pure none
  | .release no i, (t, set) => match t.get no i with
    | some τ@{ stage := .gated _ w (some p) c gv, .. } => if p.c = c then do
        let acc ← sample (if m = .split then
          (unif Coin).map fun u => decide (Accepts r gv (gv - (logRatio r τ.x s c + u.gn))) else coin (rate r gv))
        let v : RealPair := if m = .split then (fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ)) else 0
        let Z ← sample (blur r pk.A i (centre r τ + v) (w + scale c T))
        pure (some (if acc then some (modq Z.1) else none, t.put no i { τ with stage := .done }, set))
      else pure none
    | _ => pure none
  | u, x => simulate C r pk T u x
def code (m : Mode) (s : Pair) (r : Row) (pk : PK) (T : Vec 6 Fq) (u : Use) (x : Attempts × Cover) :
    P (Option (u.Value × Attempts × Cover)) := match m with
  | .real => Option.map (fun y => (y.1, y.2, x.2)) <$> use C (Chain.read x.2) r s pk u x.1
  | .first => simulate C r pk T u x
  | m => late C m s r pk T u x
def core (m : Mode) (good : Bool) : Game Mat Ask.Reply Claim := .on (fun _ : Bytes => unif Out)
  (do let A ← sample (unif Mat); let s ← sample keyLaw; pure (A, s, State.start A (Common.image A s)))
  (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C m σ.1) x σ.2)
  fun o σ => (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (good → Good n.1 σ.2.A))) <$> ending o σ.2

def Cells : Prop := ∀ r A mu Wq y,
  chance (unif (Vec 6 Fq)) (fun w => ∃ j, points r A mu (enc' 14 (w + Wq)) j = y) ≤ .ofReal eCell

def Splits : Prop := ∀ C B, (idealGame C).chance B ≤ ∑ κ ∈ range C.keys, (idealGame (one C)).chance ((oneKey C κ).run B)
def Tests : Prop := ∀ C B, (idealGame (one C)).chance B ≤ (single C .tested).chance B
def Moves : Prop := ∀ C B (a : ℝ), 1 < a → a ≤ 2 ^ 16 → (single C .tested).chance B ≤
  eTable + psibar a ^ ((1 + C.resharings) / a) * (single C .moved).chance B ^ (1 - 1 / a)
def Plants : Prop := ∀ C B, (single C .moved).chance B ≤ (core C .real false).chance ((keyFree C).run B)
def Guards : Prop := ∀ C B, (core C .real false).chance B ≤ (core C .real true).chance B + eMatrix
def Dithers : Prop := ∀ C B, (core C .real true).chance B ≤ dithered ^ (4 * C.blocks) * (core C .split true).chance B
def Tilts : Prop := ∀ C L B, TheoremG L → Mixes → let N : ℕ := min C.blocks C.opens
  (core C .split true).chance B ≤
    (L.s0 ^ N * L.σ ^ C.opens) ^ (1 / 512 : ℝ) * (core C .sim true).chance B ^ (511 / 512 : ℝ) + N * L.eps
def Sets : Prop := ∀ C B (v : Gains), v.Bounds Ask.isOra B → let n := 34 * C.opens + 6
  Near ((core C .sim true).chance B) ((core C .set true).chance B) (v.freshX 1 n C.opens eCell) (v.freshE 1 n C.opens eCell)
def Swaps : Prop := ∀ C B, (core C .set true).chance B ≤ swapped ^ C.opens * (core C .first true).chance B
def Ends : Prop := ∀ C B, (core C .first true).chance B ≤
  mlwe ((toMLWE C).run B) + Shared.Gauss.selfTarget ((toSelfTarget C).run B) + eKey
end MoulinMajority.Reduction
