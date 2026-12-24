import Graupel.Keygen.Joins.Statement.Wire
import Graupel.Keygen.Links.Proof.Plan
/-! # Rounds 23 to 32 before any later game: the plan of the proof -/
noncomputable section
namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open Common.Channels (win)
open scoped ENNReal
variable (Λ : Tools) (T N : ℕ) (C : Finset Party) (loads : Table → Prop) {α : Type} (F : After Λ.Hist α)

/-- The ideal engine and the parties, over the key store. -/
def upper : (x : Call Λ F ⊕ Names) → Bool × Floor Λ F → Steps Λ (Tamper.Named (Call.Ans Λ F) Names x × Bool × Floor Λ F)
  | .inl x, s => (fun r => (r.1, s.1, r.2)) <$> front Λ T N C loads F x s.2
  | .inr σ, s => if s.1 then pure ((), s) else (fun d : Whole.Drawn =>
      ((), true, fun i => { s.2.1 i with held := handed N C σ d.whole i, round := 22 }, s.2.2)) <$> sample Whole.Drawn.law
def closing (a : α) (s : Floor Λ F) : Steps Λ Prop := ((∃ i, (s.1 i).round = 32) ∧ ·) <$> onOracles Λ (F.last a s.2.2)
variable {Λ T N C loads F} in
def atop (A : Adversary Λ T N C loads F) : Steps Λ Prop := do
  let r ← (A ()).serve (upper Λ T N C loads F) (false, Seat.blank, fun _ => none, F.init)
  closing Λ F r.1 r.2.2
variable {Λ T N C loads F} in
/-- The simulator in the game on ideal channels, where both start on v. -/
def beyond (v : Early) (A : Adversary Λ T N C loads F) : Whole.Code Prop := do
  let H := Whole.Joins.host T N C loads F
  let r ← (Prod.fst <$> (A ()).serve (simulated T N C F) (false, Seat.blank, (Mid.init (Λ := Λ) v).t)).serve (H.ideal N C)
    (false, firstRun v, fun _ => none, none, F.init)
  H.last r.1 r.2.2

/-- The real game is the program over the real store. -/
def Opens : Prop := ∀ Λ T N C loads α (F : After Λ.Hist α) (A : Adversary Λ T N C loads F),
  (Env.random (wire Λ T N C loads F).ν).law ((wire Λ T N C loads F).game N C A) True = win (store Λ N C) (atop A) (.init Λ, fun _ => none)
/-- The program is fresh, and it makes few tests and calls of G. -/
def Tidy : Prop := Always fun Λ T N C _ _ _ A _ q M => T ≤ N → Fresh Λ N C (atop A) ∅ ∧ Law.Calls (isTest Λ) (atop A) (128 * M) ∧
  Law.Calls (isVow Λ) (atop A) (q + 256 * M)
/-- The last store gives no more than the simulator in the game on ideal channels. -/
def Simulates : Prop := ∀ Λ T N C loads α (F : After Λ.Hist α) v (A : Adversary Λ T N C loads F), T ≤ N → N ≤ 128 →
  lastStore N C v (atop A) ≤ win (ro dist) (beyond v A) fun _ => none
/-- The drawn values have the laws of that game. -/
def Starts : Prop := ∀ Λ T N C loads α (F : After Λ.Hist α) (A : Adversary Λ T N C loads F),
  mean (unif Early) (fun v => win (ro dist) (beyond v A) fun _ => none) = .ofReal (Whole.Joins.forge T N C loads F (simulate T N C F A))
end Graupel.Keygen.Links.Joins
