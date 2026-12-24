import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Adaptive.Whole.Proof.MirrorInv
/-! # After influenced keys: the real game with its checks, and the simulation from any related states -/
noncomputable section
namespace Graupel.Adaptive.After.Mirror
open Classical Finset Function Common Common.Threshold Graupel.Falls Graupel.Proof
open Common (Game)
open Common.Hop (val)
open Graupel.Falls.Mirror (Real World)
open Graupel.Tamper (above)
variable (S : Source) {E : Evaluator} (F : Primitives E) (T N : ℕ) (rel : Bool)

/-- The answers of the real game with its lists, where the record reads under the opening key of κ. -/
def host (κ : Keys) (x : Move (scheme F T N)) (s : Real F T N) : Prog Query Query.Ans (x.Reply × Real F T N) :=
  (fun r => (r.1, ⟨r.2.1, r.2.2, entries F T N Tamper.Release.Opens κ s.g x r.1 ++ s.entries,
    Falls.Mirror.drawn F T N s.g r.2.1 x ++ s.strings⟩)) <$> Falls.hosting F T N x (s.g, s.hashed)
/-- The game in three stages, lost at long errors, at a collision of the hash, at a repeated string, and if another
message has the same μ. -/
def checked : Game (Given E) (Reply S F T N) (Forgery types) :=
  staged (σ := Keys × Real F T N) Query.law (fun x s => Hop.lower ((fun r => (r.1, s.1, r.2)) <$> host F T N s.1 x s.2))
    (fun f s => Hop.lower (Falls.Mirror.last F T N rel f s.2)) false (fun _ => Hop.lower (opening F T N))
    (fun x s => Hop.lower ((fun r => (r.1, s.1, r.2)) <$> early F T N x s.2))
    (fun c s => (fun y => (y.1, withParts s.1 y, s.2)) <$> sample (S.draw c s.1))
    fun d s => pure (decide (Short (d.moved s.1)), d.moved s.1, ⟨changed F T N d s.1 s.2, [], [], []⟩)
/-- The three rare events. -/
def Outer : Prop := Always fun S _ F T N A q M => ∀ rel, let k : ℝ := q + 2 ^ 15 * (M + 2)
  forging S F T N rel A ≤ advCollision F T N A + 1 / 2 ^ 257 + k * (k - 1) / 2 / 2 ^ 512 + (checked S F T N rel).chance A
/-- The simulation at fixed tables, from related states and for any shares. -/
def Simulated : Prop := ∀ (E : Evaluator) (G : World E) s h m γ p, 1 ≤ G.T → G.T ≤ G.N → G.N ≤ 128 → G.Rel s h m γ →
  val (fun x s => fixed G.D.query (host G.F G.T G.N (above G.κ.1) x s))
      (fun f s => fixed G.D.query (Falls.Mirror.last G.F G.T G.N G.rel f s) true) p s ≤
    val (Falls.Mirror.right G.F G.T G.N G.rel G.D G.κ) (Falls.Mirror.rightEnd G.F G.T G.N G.rel G.D G.κ) p (h, m, γ)
/-- From fixed tables to the games. -/
def Lifted : Prop := Simulated → ∀ S (E : Evaluator) (F : Primitives E) (T N : ℕ) rel (A : Adversary S F T N), 1 ≤ T → T ≤ N → N ≤ 128 →
  (checked S F T N rel).chance A ≤ (real S F T N rel).chance ((front S F T N).run A)
set_option exponentiation.threshold 600 in
theorem mirrors_of (o : Outer) (s : Simulated) (l : Lifted) : Mirrors := fun S E F T N A q M a b c d rel => by
  have h := o S E F T N A q M a b c d rel
  have h' := l s S E F T N rel A a b c
  dsimp only at h ⊢
  linarith
end Graupel.Adaptive.After.Mirror
