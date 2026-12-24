import Graupel.Adaptive.Keygen.Proof.ManyBack.Plan
import Graupel.Adaptive.Keygen.Proof.Many.Splits
/-! # Part (b) for many key generations: the steps of the split -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyBack.Part
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Net (Seat Base World static heard)
open Many (Falls Target renamed)
open Plays (Real)
open scoped ENNReal
variable (T N : ℕ) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ)

abbrev Lower := Prog (Bare T N F) (Bare.Ans T N D F)
def step (x : Net.Move T N F) : Lower T N D F (x.Ans T N D F) := call (Sum.inl x)
def code {α : Type} (p : Keygen.Code α) : Lower T N D F α := p.via fun
  | .inl z => step T N D F (.base (.move (.oracle z))) | .inr z => step T N D F (.base (.stream z))
/-- A flag, the fallen parties, the sessions, and what the falls showed of the chosen one. -/
abbrev Sheet := Prop × List Party × List (Net.Digest N × Option (Real T N D F)) × List (Many.Shown D (E := E))
/-- The layer sorting with no pads. It gives up if the chosen session refuses a fall, or if a second session is chosen. -/
def plain : (x : Many.Move T N F) → Sheet T N D F → Lower T N D F (x.Ans T N D F × Sheet T N D F) := fun x (bad, L, S, l) =>
  match x with
  | .ask z => (·, bad, L, S, l) <$> code T N D F (call z)
  | .fall i => if Falls T N L i then (fun z => (some (S.map fun u => u.2.elim z fun a => (Many.fell i a).1), bad ∨ z = none, L ++ [i],
      S.map fun u => (u.1, u.2.map fun a => (Many.fell i a).2), l ++ [z])) <$> step T N D F (.base (.fall i)) else pure (none, bad, L, S, l)
  | .within j y => (S[j]?.filter fun _ => ∀ i, y ≠ .fall i).elim (pure (none, bad, L, S, l)) fun u =>
      u.2.elim ((fun r => (some r, bad, L, S, l)) <$> step T N D F (.base y)) fun a =>
        (fun r => (some r.1, bad, L, S.set j (u.1, some r.2), l)) <$> code T N D F (Plays.real loads c y a)
  | .start j => (·, bad, L, S, l) <$> step T N D F (.start j)
  | .reply j i r held => (·, bad, L, S, l) <$> step T N D F (.reply j i r held)
  | .coin e d => (·, bad, L, S, l) <$> step T N D F (.coin e d)
  | .tape j => (·, bad, L, S, l) <$> step T N D F (.tape j)
  | .pass d => if d ∈ S.map (·.1) then pure (none, bad, L, S, l) else
      call (Sum.inr (S.length, d)) >>= (·.elim (pure (none, bad, L, S, l)) (·.elim
        ((fun _ => (some l, bad ∨ ∃ u ∈ S, u.2 = none, L, S ++ [(d, none)], l)) <$> step T N D F (.pass d)) fun x =>
        (fun r : _ × Real T N D F => (some r.1, bad, L, S ++ [(d, some r.2)], l)) <$> code T N D F (Many.opening T N loads D F c L x)))
def spoilt (f : Forgery types) : Forgery types := { f with sig := ⟨[], 0, fun _ => false⟩ }
/-- The adversary of Many under this layer. -/
def sorted (B : Prog (Many.Move T N F) (Many.Move.Ans T N D F) (ℕ × Forgery types)) : Lower T N D F (Forgery types) := do
  let r ← B.serve (plain T N loads D F c) (False, [], [], [])
  pure (if ¬ r.2.1 ∧ ∃ d, r.2.2.2.1[r.1.1]? = some (d, none) then r.1.2 else spoilt r.1.2)
variable (h : Seat N) (m : ℕ)
/-- The moves of the engine in Many.serving. -/
def engine (s : Crs (Base N)) (C : Finset Party) := Net.engine N n C (Many.toss T N F c h m)
  (fun j i w => if j = h ∧ i = m then Many.up T N F c h (static T N F c h (.start h (Net.task _)) >>= Many.watch T N F c h m [] w)
    else sample (Net.begin N s j i w))
  fun j i r x a w => if j = h ∧ i = m then Many.up T N F c h (static T N F c h (.reply 0 (heard h (renamed N h m r)) x.held 0) >>=
    Many.watch T N F c h m (r :: a.dg) w) else sample (Net.goes N j i r x a w)
/-- The layer serving, with the table samplers in the engine. -/
def tabled (s : Crs (Base N)) : (x : Bare T N F) → Prop × World N × Desk D →
    Many.Under T N F c h (x.Ans T N D F × Prop × World N × Desk D)
  | .inl (.start j), u => (fun r => (r.1, u.1, r.2, u.2.2)) <$> engine T N F c n h m s u.2.2.fallen (.inl j) u.2.1
  | .inl (.reply j i r y), u => (fun r => (r.1, u.1, r.2, u.2.2)) <$> engine T N F c n h m s u.2.2.fallen (.inr (j, i, r, y)) u.2.1
  | x, u => serving T N loads D F c n h m s x u

/-- Over any host for the bare moves, the pads may lie above the layer or be split by it. -/
def Refactors : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c (A : Adversary T N D F) s (τ : Type)
  (g : (x : Bare T N F) → τ → PMF (x.Ans T N D F × τ)) t (φ : Forgery types → τ → ℝ≥0∞), (∀ f u, φ f u ≤ 1) → (∀ f u, φ (spoilt f) u = 0) →
  mean (lawWith g (sorted T N loads D F c (padding T N D F A s)) t) (fun r => φ r.1 r.2) ≤
    mean (lawWith g (covering T N D F (focused T N loads D F c A) s) t) fun r => φ r.1 r.2
/-- Over any host, exact draws in all runs but run m of h cost this factor. -/
def Exact : Prop := ∀ T N loads D (E : Evaluator) (F : Primitives E) c n (h : Seat N) m s (τ α : Type)
  (g : (x : Net.Static T N F c h ⊕ Moulin.Engine.Echo × Net.Digest N) → τ →
    PMF (Two Moulin.Engine.Move.Reply (fun _ => Moulin.Engine.Coins (Base N)) x × τ))
  (X : Lower T N D F α) k t (G : α × (Prop × World N × Desk D) × τ → ℝ≥0∞),
  mean (lawWith (under g (tabled T N loads D F c n h m s)) X ((False, NetBack.empty N, k), t)) G ≤
    .ofReal (Real.exp (N * n * 2 ^ (-75.79 : ℝ))) *
      mean (lawWith (under g (serving T N loads D F c n h m s)) X ((False, NetBack.empty N, k), t)) G
end Graupel.Adaptive.Keygen.ManyBack.Part
