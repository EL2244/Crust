import Graupel.Flat.Proof.Agree.Defs
import Graupel.Proof.UpJoinHost
import Graupel.Proof.UpSumBase
/-! # Flat Graupel, from pads to sums: both games at fixed tables -/
noncomputable section
namespace Graupel.Flat.Agree.Ground
open Classical Finset Function Common Common.Hop
open Graupel.Proof Graupel.Proof.Games Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Up (val_call avg_under host_on law_side yields_side val_route val_yields)
open scoped ENNReal
variable {E : Evaluator} {α δ : Type}

section
variable (F : Primitives E) (T : ℕ) (C : Finset Party) (g : (z : Cells) → z.Ans)
def padded := (Up.Pad.ideal (pads C)).fix fun e => e.elim
def leftBox := (padded C).under (middle F T C) g
def drawn := (once (V := PrfCall.Ans) (fun c => c.2.dist) false).fix fun c => g (.inl c)
def holding := (drawn g).under (holders F T C) fun z => g (.inr (.inl z))
def rightBox := (holding F T C g).under (toSums F C) fun z => g (.inr (.inr z))
end
abbrev Pinned := List Input × (Input → Party → Option Pads)
abbrev Left (E : Evaluator) := (Dealt × Notes E × Commit.Late seals) × Pinned
abbrev Summed := (Dealt × Box) × List PrfCall
abbrev Right := Late × Summed
/-- The code of the layer over the pads, and the code of the layer over the cells of noise. -/
abbrev Padding := Prog (Input × Party ⊕ Cells) (Two (fun _ => Pads) Cells.Ans)
abbrev Boxing := Prog (PrfCall ⊕ Top) (Two PrfCall.Ans Top.Ans)
abbrev upL (z : Top) : Padding z.Ans := call (Sum.inr (Sum.inr (Sum.inl z)))
abbrev lotL (x : Commit.Call seals) (u : Commit.Late seals) : Padding (x.Reply × Commit.Late seals) :=
  (Commit.lastHost seals x u).via fun z => call (Sum.inr (Sum.inr z))
abbrev drawL (c : PrfCall) : Padding c.Ans := call (Sum.inr (Sum.inl c))
abbrev padL (m : Masked) (c : Context) (S : Finset Party) (j : Party) : Padding m.Pad := m.read <$> call (Sum.inl (((m, c), S), j))
abbrev upH (z : Top) : Boxing z.Ans := call (Sum.inr z)
abbrev pull (c : PrfCall) : Boxing c.Ans := call (Sum.inl c)
variable (G : Ground E)
def HL : (x : Op E) → Left E → PMF (x.Reply × Left E) := (leftBox G.F G.T G.C G.g).host
def HR : (x : Op E) → Right → PMF (x.Reply × Right) := (rightBox G.F G.T G.C G.g).host
def PL : (y : Input × Party ⊕ Cells) → Pinned → PMF (Two (fun _ => Pads) Cells.Ans y × Pinned) := Up.beside G.g (padded G.C).host
def PR : (y : Sums.Call ⊕ Commit.Own seals) → Summed → PMF (Two Sums.Call.Reply (Commit.Own.Ans seals) y × Summed) :=
  Up.beside G.own (holding G.F G.T G.C G.g).host
def PH : (y : PrfCall ⊕ Top) → List PrfCall → PMF (Two PrfCall.Ans Top.Ans y × List PrfCall) := Up.beside G.top (drawn G.g).host
def left (w : World E) : Left E := ((G.d, ⟨w.log.listed, w.closed⟩, w.lots, fun _ => none), w.asked, w.memo)
def right (w : World E) : Right := (w.toLate, (G.d, w.t), w.read)
abbrev code : Sums.Code (Two PrfCall.Ans Top.Ans) (Vec 5 Fq) := summing E G.C G.d upH (added E G.C G.d pull)
/-- On each joint step the second game is worth at least as much as the first. -/
def Sim (w : World E) (x : Op E) : Prop := ∀ F F' : x.Reply × _ → ℝ≥0∞,
  (∀ r w', G.Step w x r w' → F (r, G.left w') ≤ F' (r, G.right w')) → avg (G.HL x (G.left w)) F ≤ avg (G.HR x (G.right w)) F'

theorem left_any (x : Op E) (d s m F) : avg (G.HL x ((d, s), m)) F =
    Hop.val G.PL (fun r t => F (r.1, (d, r.2), t)) (sending G.F G.C d lotL upL drawL padL x s) m := (avg_under ..).trans (val_map ..)
theorem left_op (x : Op E) (w F) : avg (G.HL x (G.left w)) F = Hop.val G.PL (fun r t => F (r.1, (G.d, r.2), t))
    (sending G.F G.C G.d lotL upL drawL padL x (⟨w.log.listed, w.closed⟩, w.lots, fun _ => none)) (w.asked, w.memo) := G.left_any ..
theorem right_op (x : Op E) (w F) : avg (G.HR x (G.right w)) F =
    Hop.val G.PR (fun r t => F (r.1, r.2, t)) (imitating G.F G.C x w.toLate) ((G.d, w.t), w.read) := avg_under ..
theorem sum_op (x : Sums.Call) (t l F) : Hop.val G.PR F (summed x) ((G.d, t), l) =
    Hop.val G.PH (fun r l => F r.1 ((G.d, r.2), l)) (G.code.serve E caps G.T G.C G.table x t) l :=
  (val_call G.PR (Sum.inl x) ..).trans ((avg_under ..).trans (val_map ..))

/-! ## Reads of tables -/
theorem fixed_inr {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z ⊕ Z') → Two V V' z) (p : Prog Z' V' α) :
    fixed g (p.via fun z => call (Sum.inr z)) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem val_lot (x u F s) : Hop.val G.PL F (lotL x u) s = avg (fixed (fun z => G.g (.inr z)) (Commit.lastHost seals x u)) fun b => F b s :=
  val_route (fun _ _ => law_side ..) ..
theorem val_own (p : Prog _ (Commit.Own.Ans seals) α) (F s) :
    Hop.val G.PR F (p.via fun z => call (Sum.inr z)) s = avg (fixed G.own p) fun b => F b s := val_route (fun _ _ => law_side ..) ..
theorem yields_upL (F : δ → _ → ℝ≥0∞) (s z) : Yields (Hop.val G.PL F · s) (upL z) (G.top z) := yields_side G.g _ _ F s
theorem yields_drawL (F : δ → _ → ℝ≥0∞) (s c) : Yields (Hop.val G.PL F · s) (drawL c) (G.draws c) := yields_side G.g _ _ F s
theorem yields_upH (F : δ → _ → ℝ≥0∞) (s z) : Yields (Hop.val G.PH F · s) (upH z) (G.top z) := yields_side G.top _ _ F s
theorem val_pull (c : PrfCall) (F l) : Hop.val G.PH F (pull c) l = F (G.draws c) (c :: l) :=
  (val_call G.PH (Sum.inl c) ..).trans ((congrArg (avg · _) (host_on (V := PrfCall.Ans) (fun c => c.2.dist) _ _ _ G.draws c l)).trans (avg_pure ..))
theorem val_pad (x : Input) (j) (h : j ∈ x.2 \ G.C) (F l m) : Hop.val G.PL F (call (Sum.inl (x, j))) (l, m) =
    avg (Up.Pad.next (pads G.C) m x j) fun v => F v (x :: l, update m x (update (m x) j (some v))) := by
  refine (val_call G.PL (Sum.inl (x, j)) ..).trans ((congrArg (avg · _) (host_on (fun e : Empty => e.elim) _ _ _ _ (x, j) (l, m))).trans ?_)
  refine (congrArg (fun p => avg (fixed _ p) _) (if_pos h)).trans ((congrArg (avg · _) (fixed_map ..)).trans ((Hyb.avg_map ..).trans ?_))
  exact (congrArg (avg · _) (PMF.bind_pure _)).trans (congrArg _ (funext fun v => by dsimp only; congr; exact Subsingleton.elim ..))
section
variable {Q X : Type} {R : Q → Type} {ev : Prog Q R δ → X} {up : (z : Top) → Prog Q R z.Ans} (h : ∀ z, Yields ev (up z) (G.top z))
include h
theorem yields_mats (τ id c r v) : Yields ev (matrices (fun z => up (.inner z)) τ id c r v) (G.mats τ id c r v) :=
  (Yields.each (w := (G.mats τ id c r v).1) fun _ => h _).bind ((h _).bind (.pure _))
theorem yields_mu (msg) : Yields ev (digest (fun y => up (.inner (.inl (.H y)))) G.table.pk msg) (G.mu msg) :=
  Sign.yields_digest (v := shakeAt G.top) (fun _ => h _) _ _
theorem yields_pick (μ w) : Yields ev (pick (fun y => up (.inner (.inl (.H y)))) G.table.A μ w) (pickAt G.top G.table μ w) :=
  (Yields.each (w := fun j => shakeAt G.top (rankedPoints G.table.A μ w j)) fun _ => h _).bind
    ((Yields.each fun _ => (h _).map _).bind (.pure _))
end
end Graupel.Flat.Agree.Ground
