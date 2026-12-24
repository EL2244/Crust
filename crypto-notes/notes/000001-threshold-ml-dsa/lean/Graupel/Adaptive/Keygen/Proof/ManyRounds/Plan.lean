import Graupel.Adaptive.Keygen.Statement.ManyRounds
import Graupel.Adaptive.Keygen.Proof.Rounds.Plan
/-! # Many key generations on real messages: the plan

For each party h there is one game between the real one and the static one, as for one session. -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Common.Channels (win)
open Graupel.Keygen.Links (both)
open Graupel.Keygen.Program (layout rules rest)
open Net (Seat rivals)
open Rounds (Joint cells ground tossed tosses)
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ) (h : Seat N)

/-- The later rounds with h as the party that takes its rows from the engine. -/
def within : (x : Among T J F ⊕ Rounds.Below J) → Halls (N := N) (Stage T J F) →
    Prog (Rounds.Below J) (Rounds.Below.Ans J) (Two (Among.Ans T J F) (Rounds.Below.Ans J) x × Halls (N := N) (Stage T J F))
  | .inl (.seat s j x), v => if j = h.party then ((), ·) <$> cells J ((after T J loads F c Q h).enter (fun _ => x) (s, v.2))
      else cells J (halls T J loads F Q h.party (.seat s j x) v)
  | .inl x, v => cells J (halls T J loads F Q h.party x v)
  | .inr z, v => (·, v) <$> call z
/-- The game for h, with the tosses left open. -/
def near (A : Adversary T J F) : Prog (Rounds.Below J) (Rounds.Below.Ans J) Prop := do
  let s ← Moulin.Engine.draws Moulin.Engine.crs
  let r ← ((A s).serve (ownMoves T J F n s) (.start J)).serve (within T J loads F c Q h) (default, [], [])
  cells J ((after T J loads F c Q h).last r.1.1 r.2)

/-- A win lies in the game of the least party that never falls. -/
def Lays : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c n Q (A : Adversary T J F), 1 ≤ T → T ≤ N → N ≤ 128 →
  .ofReal (forge T J loads F c n Q A) ≤ ∑ h : Seat N with h.val < T,
    win (both (ground J) (Tosses.host true)) (near T J loads F c n Q h A) (fun _ => none, .init _)
/-- The tosses become ideal. -/
def Hides : Prop := Always fun T _ J loads _ F c n Q A _ q _ m => ∀ h,
  win (both (ground J) (Tosses.host true)) (near T J loads F c n Q h A) (fun _ => none, .init _) ≤
    win (both (ground J) (tossed J h false)) (near T J loads F c n Q h A) (fun _ => none, .init _) + .ofReal (tosses q m)
/-- On ideal tosses the runs of h are those of the static game. -/
def Couples : Prop := ∀ T N (J : Joint N) loads (E : Evaluator) (F : Primitives E) c n Q (A : Adversary T J F) h, T ≤ N → N ≤ 128 →
  win (both (ground J) (tossed J h false)) (near T J loads F c n Q h A) (fun _ => none, .init _) ≤ .ofReal
    ((((rest (after T J loads F c Q h) N N (rivals N h) 0).after layout).real (rules N N (rivals N h) 0 n)).chance (cell T J loads F c n Q h A))
/-- The adversary in one session keeps these counts. -/
def Within : Prop := Always fun T N J loads _ F c n Q A qH q M _ => ∀ h g, Wire.Counted J.late T N F (atRun T J loads F c Q h g
  (Keygen.Program.reduce (after T J loads F c Q h) N N (rivals N h) 0 n (cell T J loads F c n Q h A))) (qH + 16384 * M) (q + 128 * M) M
end Graupel.Adaptive.Keygen.ManyRounds
