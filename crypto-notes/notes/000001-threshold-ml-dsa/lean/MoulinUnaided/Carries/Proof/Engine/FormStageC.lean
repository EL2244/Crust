import Moulin.Proof.Engine.FormStageC
import MoulinUnaided.Carries.Proof.Engine.FormDef
import MoulinUnaided.Carries.Proof.Engine.FormEnds
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.productsC Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.carried Scene.term Scene.keeps Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs

def afterCC (a : Draws G) (m : Field G → O) (r : Got G × Scene G)
    (w : (Fin 3 → Fin 8 → ℤ) × (Fin 2 → O) × (Field G → O)) : Steps G (Kept G) :=
  ifGood m r fun R => do let c ← toss; let t ← midCC r.2 j (padOf r.1.held) a R; coreC j a m R t c w
theorem run_eq_afterC (a : Draws G) (m : Field G → O) (w : (Fin 3 → Fin 8 → ℤ) × (Fin 2 → O) × (Field G → O)) :
    Ops.runC D ⟨id, hintOn a.n, hintOn a.b, hintOn a.c⟩ j
      ⟨m, res D (a.sec j), shares D (a.sec j), a.loose, a.k, w.1, w.2.1, w.2.2⟩ =
    D.exchange j 1 { body.ring := m } >>= fun r => afterCC j a m r w := by
  unfold Ops.runC
  refine bind_congr_of (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ h1
  obtain rfl : D1 = after D 1 r1 := h1
  unfold afterCC ifGood
  dsimp only
  cases r1.rest with
  | none => rfl
  | some keys =>
    dsimp only [id]
    refine bind_congr fun _ => bind_congr fun c => ?_
    unfold midCC
    simp only [bind_assoc]
    refine bind_congr fun lf => bind_congr fun c1 => bind_congr_of (ends_fly _ j 2 _) ?_
    rintro ⟨r2, D2⟩ h2
    obtain rfl : D2 = after (after D 1 r1) 2 r2 := h2
    dsimp only
    refine bind_congr fun _ => bind_congr fun p0 => bind_congr fun p1 => bind_congr fun p2 => bind_congr fun hp =>
      bind_congr fun held => bind_congr_of (ends_productsC _ j _ _) ?_
    rintro ⟨r3, D3⟩ h3
    obtain rfl : D3 = after _ 3 r3 := h3
    dsimp only
    refine bind_congr_of (ends_middle _ j _ _ _ _) ?_
    rintro ⟨kept, s, t, L, V, c1', c2, lane⟩ h4
    cases h4
    simp only [pure_bind]
    rfl
end Moulin.Engine.Hiding
