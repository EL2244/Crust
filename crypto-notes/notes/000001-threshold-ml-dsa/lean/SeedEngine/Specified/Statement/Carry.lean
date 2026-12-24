import SeedEngine.Specified.Statement.Whole
import SeedEngine.Specified.Statement.Layer

/-! # The engine as specified: from the ideal world of the whole claim to the plain ideal world

The ideal world `goal` runs the environment with the ideal step of the set-up as one environment that names keys (`beneath`). So the claims
of `Statement.Parties` and `Statement.Layer` apply to it. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open SeedEngine.Setting (Counts)
open Setup.Setting (Serves Gate)

/-- **The environment beneath keeps to the counts** of the given one. -/
def BeneathKeeps : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (F : P.Dg → S.short.Fn) (B α : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (A : Joint S P B RB α) (N : Counts) (p m : ℕ), Counted A N p m → Keeps (beneath T F opens Z A) N p m

/-- **So `goal` lies near the plain ideal world,** with this environment behind the layer. -/
def GoalPlain : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile), X.Shaped → ∀ (M : E.Program → E.Matching) (C : Finset E.Sets) (z : Sizes), Suffices X z.η →
  (∀ l, (S.reach l).keys ≤ z.most) → ∀ (I : Intake E) (F : P.Dg → S.short.Fn) (B : Type) (RB : B → Type)
  (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (A : Joint S P B RB Prop) (N : Counts) (p m : ℕ), Counted A N p m →
  |goal T X I F opens Z C M A - (behind X I C (Classical.arbitrary _) (Setting.ideal X M) (beneath T F opens Z A) True).toReal| ≤
    layerCost Y z N p m

/-- **This costs at most half the price** of `Realizes`. -/
def LayerPrice : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (X : E.Profile) (z : Sizes), 0 ≤ z.δ → ∀ (N : Counts) (p m : ℕ),
  2 * layerCost Y z N p m ≤ price Y X z N p m

/-- **The code between the levels hands each call of the engine on** and keeps nothing of it. So private values do not reach the set-up or its simulator. -/
def HandsOn : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (B : Type) (RB : B → Type) (c : E.Call) (t : Gate E P),
  gate (RB := RB) T (.inr (.run c)) t = .ask (.inr (.run c t.runs)) fun a => .ret (a, t)

end SeedEngine.Specified
