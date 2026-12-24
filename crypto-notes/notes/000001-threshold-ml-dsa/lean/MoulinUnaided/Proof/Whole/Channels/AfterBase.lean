import Moulin.Proof.Layer.Prim.Law
import MoulinUnaided.Proof.Box.EndLeaves
import MoulinUnaided.Whole.Commit.Check
open Common.Hop Shared.Gauss Moulin
noncomputable section
namespace MoulinUnaided.Whole.CheckLayer
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys ComKey Value Bits com sigma fit gap)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_ret val_pure val_draw val_ask val_bind val_map val_sample avg_comm avg_add avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {α γ δ σ τ υ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → υ → PMF (R x × υ))

theorem val_mono {P : γ → Prop} {p : Prog Q R γ} (hp : Yields P p) {F F' : γ → υ → ℝ≥0∞} (h : ∀ a t, P a → F a t ≤ F' a t)
    (t : υ) : Hop.val g F p t ≤ Hop.val g F' p t := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]; exact h a t hp
  | draw q k ih => rw [val_draw, val_draw]; exact avg_mono _ fun b => ih b (hp b) t
  | ask x k ih => rw [val_ask, val_ask]; exact avg_mono _ fun r => ih r.1 (hp r.1) r.2
theorem val_same {P : γ → Prop} {p : Prog Q R γ} (hp : Yields P p) {F F' : γ → υ → ℝ≥0∞} (h : ∀ a t, P a → F a t = F' a t)
    (t : υ) : Hop.val g F p t = Hop.val g F' p t :=
  le_antisymm (val_mono g hp (fun a t e => (h a t e).le) t) (val_mono g hp (fun a t e => (h a t e).ge) t)
theorem val_add (F : γ → υ → ℝ≥0∞) (c : ℝ≥0∞) (p : Prog Q R γ) (t : υ) : Hop.val g (fun a t => F a t + c) p t = Hop.val g F p t + c := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => simp only [val_draw, ih, avg_add, avg_const]
  | ask x k ih => simp only [val_ask, ih, avg_add, avg_const]
theorem val_avg (μ : PMF δ) (F : δ → γ → υ → ℝ≥0∞) (p : Prog Q R γ) (t : υ) :
    avg μ (fun k => Hop.val g (F k) p t) = Hop.val g (fun a t => avg μ fun k => F k a t) p t := by
  induction p generalizing t with
  | ret a => simp only [val_ret]
  | draw q k ih => simp only [val_draw]; rw [avg_comm]; simp only [ih]
  | ask x k ih => simp only [val_ask]; rw [avg_comm]; simp only [ih]
def mean (srv : (x : Q') → σ → Prog Q R (R' x × σ)) (F : γ → σ → υ → ℝ≥0∞) (p : Prog Q' R' γ) (z : σ) (t : υ) : ℝ≥0∞ :=
  Hop.val g (fun r t => F r.1 r.2 t) (p.serve srv z) t
section
variable (srv : (x : Q') → σ → Prog Q R (R' x × σ)) (F : γ → σ → υ → ℝ≥0∞) (z : σ) (t : υ)
theorem mean_pure (a : γ) : mean g srv F (pure a) z t = F a z t := val_ret ..
theorem mean_ret (a : γ) : mean g srv F (.ret a) z t = F a z t := val_ret ..
theorem mean_draw (q : PMF δ) (k : δ → Prog Q' R' γ) : mean g srv F (.draw q k) z t = avg q fun b => mean g srv F (k b) z t :=
  val_draw ..
theorem mean_ask (x : Q') (k : R' x → Prog Q' R' γ) : mean g srv F (.ask x k) z t =
    Hop.val g (fun r t => mean g srv F (k r.1) r.2 t) (srv x z) t := Tool.Hyb.val_bind' ..
theorem mean_bind (p : Prog Q' R' δ) (k : δ → Prog Q' R' γ) :
    mean g srv F (p >>= k) z t = mean g srv (fun b z t => mean g srv F (k b) z t) p z t :=
  (congrArg (Hop.val g _ · t) (Law.serve_bind p k z)).trans (Tool.Hyb.val_bind' ..)
theorem mean_map (f : δ → γ) (p : Prog Q' R' δ) : mean g srv F (f <$> p) z t = mean g srv (fun b => F (f b)) p z t :=
  (mean_bind g srv F z t p _).trans (congrArg (mean g srv · p z t) (funext fun _ => funext fun _ => funext fun _ => val_ret ..))
theorem mean_call (x : Q') (F : R' x → σ → υ → ℝ≥0∞) :
    mean g srv F (call x) z t = Hop.val g (fun r t => F r.1 r.2 t) (srv x z) t :=
  (mean_ask g srv F z t x .ret).trans (congrArg (Hop.val g · _ t) (funext fun _ => funext fun _ => val_ret ..))
end

def Then.again : Then G → ℕ | .rho .. | .weights .. => 1 | _ => 0
def more : Stage G → ℕ
  | .made .. | .resharing .. => 2 | .entered .. => 1 | .sums _ _ k => 1 + Then.again k | .coms _ _ k | .opens _ _ k => Then.again k
  | _ => 0
def left (s : State G) (j : Party G) : ℕ :=
  2 * (G.R - s.made) + (G.B - s.batches) + 2 * (G.Rh - s.reshares) + ∑ r ∈ range s.runs.length, more (s.place r j).stage
def Waits : Stage G → Prop | .coms .. => True | _ => False
def Pend (s : State G) (r : ℕ) (j : Party G) : Prop := r < s.runs.length ∧ Waits (s.place r j).stage
def Before : Item G → Prop | .sums .. | .opened .. => True | _ => False
variable (h : Inner G τ R)
def Inner.due (w : τ) (r : ℕ) (j : Party G) : PMF Moulin.F := (h.noise w r j).map (held ((h.get w).place r j).stage + ·)
structure Inner.Still (but : ℕ × Party G → Prop) (w w' : τ) : Prop where
  pend : ∀ r j, ¬ but (r, j) → (Pend (h.get w') r j ↔ Pend (h.get w) r j)
  due : ∀ r j, ¬ but (r, j) → Pend (h.get w) r j → h.due w' r j = h.due w r j
  left : ∀ j, left (h.get w') j ≤ left (h.get w) j
def Calm : Join.Ask G → Prop | .up ⟨.net _ _ y, _⟩ => ¬ Before y ∧ ∀ l, y ≠ .coms l | _ => True
def Draws (μ : PMF Moulin.F) (f : Moulin.F → γ) (p : Prog Q R γ) : Prop :=
  (∃ σ, μ = .pure σ ∧ p = pure (f σ)) ∨ ∃ (ν : PMF Moulin.F) (e : Moulin.F → Moulin.F), μ = ν.map e ∧ p = (fun x => f (e x)) <$> sample ν
theorem Draws.val {μ f} {p : Prog Q R γ} (d : Draws μ f p) (F : γ → υ → ℝ≥0∞) (t : υ) : Hop.val g F p t = avg μ fun σ => F (f σ) t := by
  rcases d with ⟨σ, rfl, rfl⟩ | ⟨ν, e, rfl, rfl⟩
  · rw [val_pure, avg_pure]
  · rw [val_map, val_sample, avg_map]
theorem Draws.yields {μ f} {p : Prog Q R γ} (d : Draws μ f p) : Yields (fun o => ∃ σ, o = f σ) p := by
  rcases d with ⟨σ, rfl, rfl⟩ | ⟨ν, e, rfl, rfl⟩
  exacts [⟨_, rfl⟩, fun _ => ⟨_, rfl⟩]
structure Inner.Fits : Prop where
  get : ∀ w s, h.get (h.put w s) = s
  calm : ∀ x w, Calm x → Yields (fun o => h.Still (fun _ => False) w o.2) (h.answer x w)
  second : ∀ r j y w, Before y → Yields (fun o : (Option Msg × Option PadLayer.Long) × τ =>
    if o.1.1 = some .quiet then ¬ Pend (h.get w) r j ∧ Pend (h.get o.2) r j ∧ left (h.get o.2) j < left (h.get w) j ∧
      h.Still (· = (r, j)) w o.2 else h.Still (fun _ => False) w o.2) (h.answer (net r j y) w)
  third : ∀ r j l w, h.answer (net r j (.coms l)) w = pure ((none, none), w) ∨ Pend (h.get w) r j ∧ ∃ f : Moulin.F → τ,
    Draws (h.due w r j) (fun σ => ((some (.opening σ), none), f σ)) (h.answer (net r j (.coms l)) w) ∧
    (∀ σ σ', h.put (f σ) (retag (h.get (f σ)) σ') = f σ') ∧ ∀ σ, ¬ Pend (h.get (f σ)) r j ∧ h.Still (· = (r, j)) w (f σ)

abbrev Quads := LatticeCommit.Digits
variable (K : ComKeys (eng G))
def real (K : ComKey) (x : Quads) : PMF (Value × Bits) := (unif Bits).map fun b => (com K x b, b)
def loose (K : ComKey) (x : Quads) : PMF (Value × Bits) := (unif Value).bind fun u => (fit K x u).map (u, ·)
abbrev Made (G : Setup) := List (Finset (Party G)) × (ℕ → Party G → Value)
end MoulinUnaided.Whole.CheckLayer
