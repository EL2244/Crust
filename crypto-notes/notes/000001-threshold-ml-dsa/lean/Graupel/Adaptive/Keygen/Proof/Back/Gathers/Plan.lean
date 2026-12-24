import Graupel.Adaptive.Keygen.Proof.Back.Upper
/-! # The cells inside the run that makes no guess: the hosts and the two steps -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Draw Point Padded View Message Halves Public Stream lead)
open scoped ENNReal
variable (T N : ℕ) (h : Party) (loads : Table → Prop) (D : Tape) {E : Evaluator} (F : Primitives E)

abbrev Ans : Call T N F ⊕ Names → Type := Tamper.Named (Call.Ans T N D F) Names
variable {T N F} (U : Under T N F)
/-- The host below, with the table of the private streams. -/
abbrev Low := Tab Stream.Ans × U.σ
def low : (x : After.Call After.ideal F T N ⊕ Stream) → Low U → PMF (Two (After.Reply After.ideal F T N) Stream.Ans x × Low U) :=
  under U.answer (keeps Stream.dist)
variable (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded)
/-- The message of round ι, with o added in round 23. -/
def shifted (ι : ℕ) (m : Message) : Message := if ι = 23 then { m with padded := m.padded + o } else m
/-- The parties' own code, where h adds o to its message of round 23. -/
def offing : (x : Call T N F ⊕ Names) → Bool × Desk D → Below T N F (Ans T N D F x × Bool × Desk D)
  | .inl (.reply i r O u), k => (fun y => (y.1.map fun m => if i = h then shifted o (y.2.2.run.round h) m else m, y.2)) <$>
      acting T N loads D F P d b (.inl (.reply i r O u)) k
  | x, k => acting T N loads D F P d b x k
/-- The layer guess with its flag. -/
def flagged (z : Call T N F ⊕ Names) (k : Prop × Bool × Desk D) : Solo.Caller T N F (Ans T N D F z × Prop × Bool × Desk D) :=
  (fun r => (r.1, k.1 ∨ z = .inl (.fall h) ∧ #k.2.2.fallen + 1 < T, r.2)) <$> guessing T N h F loads D z k.2
/-- This layer over the true code of h. -/
def both (z : Call T N F ⊕ Names) (u : (Prop × Bool × Desk D) × Lone) : Below T N F (Ans T N D F z × (Prop × Bool × Desk D) × Lone) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (flagged h loads D z u.1).serve (alone T N h F P d.made b d.whole o (totalOf d)) u.2
/-- The first states, for the draws y and the points x. -/
def desk (y : Party → Draw × D.Ω) (x : Party → Party → Point) : Desk D := ⟨fun j => (y j).2, .start (fun j => (y j).1) x 0, ∅⟩
def bare (y : Party → Draw × D.Ω) (x : Party → Party → Point) : Desk D :=
  ⟨fun j => (y j).2, .start (update (fun j => (y j).1) h ⟨0, 0, 0, 0, 0, 0, 0⟩) (update x h 0) 0, ∅⟩
/-- The verdict in the cell of h. -/
def inCell (f : Forgery types) (C : Finset Party) (u : U.σ) : ℝ≥0∞ := ind (lead N C = h) * U.wins f u
/-- The pads over a host H for the calls of Game. -/
def padded {τ : Type} (fell : Party → Pads.Cover → Pads.Cover) (H : (x : Call T N F ⊕ Names) → τ → PMF (Ans T N D F x × τ)) :
    (x : Pads.Call T N F) → Pads.Cover × Tab (fun _ : Pads.Edge => Padded) × τ →
      PMF (x.Ans T N D F × Pads.Cover × Tab (fun _ : Pads.Edge => Padded) × τ) :=
  under (under H (keeps fun _ => unif Padded)) (Pads.answer T N D F fell)

/-- Until a fall of h is served, the layer over the code of h answers as the parties' own code does. -/
def Ties : Prop := ∀ T N h loads D (E : Evaluator) (F : Primitives E) (U : Under T N F) P d b o y x a z (l : Low U)
  (Q : Prog (Call T N F ⊕ Names) (Ans T N D F) (Forgery types)), T ≤ N → N ≤ 128 → h.val < T → o.2.2.2 = 0 → U.fallen l.2 = ∅ →
  mean (lawWith (under (low U) (both h loads D P d b o)) Q (((False, false, bare h D y x), false, .start a.1 z 0, ∅), l)) (fun r =>
      U.wins (if r.2.1.1.1 then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h r.2.1.1.2.2.fallen r.1) r.2.2.2) ≤
    mean (lawWith (under (low U) (offing h loads D P d b o)) Q ((false, desk D (update y h a) (update x h z)), l)) fun r =>
      inCell h U r.1 r.2.1.2.fallen r.2.2.2
/-- In the cell of h, the offset in the message of h may be carried by the pads. -/
def Carries : Prop := ∀ T N h loads D (E : Evaluator) (F : Primitives E) (U : Under T N F) P d b o y x (l : Low U)
  (A : Prog (Pads.Call T N F) (Pads.Call.Ans T N D F) (Forgery types)), T ≤ N → N ≤ 128 → h.val < T → o.2.2.2 = 0 → U.fallen l.2 = ∅ →
  mean (lawWith (padded D Pads.Cover.fell (under (low U) (offing h loads D P d b o))) A
      (.start 0, fun _ => none, (false, desk D y x), l)) (fun r => inCell h U r.1 r.2.2.2.1.2.fallen r.2.2.2.2.2) ≤
    mean (lawWith (padded D (carry N o) (under (low U) (acting T N loads D F P d b))) A
      (.start (carrier N o), fun _ => none, (false, desk D y x), l)) fun r => inCell h U r.1 r.2.2.2.1.2.fallen r.2.2.2.2.2
end Graupel.Adaptive.Keygen.Back.Gather
