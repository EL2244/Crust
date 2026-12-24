import Graupel.Adaptive.Keygen.Statement.Rounds
import Graupel.Adaptive.Keygen.Proof.Net.Tools
import Graupel.Keygen.Links.Proof.Both
/-! # All rounds on real messages: the plan

For each party h there is one game between the real one and the static one. All parties run their own code in it, h cannot fall,
and a win counts only if h is the least party that has not fallen. Its tosses are real at first, and then ideal for h. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Rounds
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (win)
open Graupel.Keygen.Links (both)
open Graupel.Keygen.Program (layout rules rest)
open Net (Seat rivals)
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n : ℕ) (h : Seat N)

abbrev host := Wire.cellHost J.late T N h.party loads F c
/-- The later rounds with h as the party that takes its rows from the engine. -/
def within : (x : Wire.Call J.late T N F ⊕ Below J) → Wire.Stage J.late T N F →
    Prog (Below J) (Below.Ans J) (Two (Wire.Call.Ans J.late T N F) (Below.Ans J) x × Wire.Stage J.late T N F)
  | .inl (.seat j x), v => if j = h.party then ((), ·) <$> cells J ((host T J loads F c h).enter (fun _ => x) v)
      else cells J ((host T J loads F c h).answer (.seat j x) v)
  | .inl x, v => cells J ((host T J loads F c h).answer x v)
  | .inr z, v => (·, v) <$> call z
def first : Wire.Stage J.late T N F := (false, Keygen.Links.Seat.blank, (⟨default, 0, fun _ => none⟩, fun _ => ∅),
  ⟨⟨Keygen.Whole.View.start.table, []⟩, blank T N, ()⟩, [])
/-- The game for h, with the tosses left open. -/
def near (A : Adversary T J F) : Prog (Below J) (Below.Ans J) Prop := do
  let s ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← ((A s).serve (tracked n (own T J F s)) (.start J, ∅)).serve (within T J loads F c h) (first T J F)
  cells J ((host T J loads F c h).last r.1.1 r.2)
/-- The random oracles of the later rounds and the tags. -/
abbrev ground := ro (laws (Wire.Cell.law J.late) fun _ : Tag J => unif Key)

/-- A win lies in the game of the least party that never falls. -/
def Lays : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c n (A : Adversary T J F), 1 ≤ T → T ≤ N → N ≤ 128 →
  .ofReal (forge T J loads F c n A) ≤ ∑ h : Seat N with h.val < T,
    win (both (ground J) (Tosses.host true)) (near T J loads F c n h A) (fun _ => none, .init _)
/-- The tosses become ideal. -/
def Hides : Prop := Always fun T _ J loads _ F c n A _ q _ m => ∀ h,
  win (both (ground J) (Tosses.host true)) (near T J loads F c n h A) (fun _ => none, .init _) ≤
    win (both (ground J) (tossed J h false)) (near T J loads F c n h A) (fun _ => none, .init _) + .ofReal (tosses q m)
/-- On ideal tosses the runs of h are those of the static game. -/
def Couples : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c n (A : Adversary T J F) h, T ≤ N → N ≤ 128 →
  win (both (ground J) (tossed J h false)) (near T J loads F c n h A) (fun _ => none, .init _) ≤ .ofReal
    ((((rest (after T J loads F c h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n h A))
end Graupel.Adaptive.Keygen.Rounds
