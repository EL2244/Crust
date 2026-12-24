import Ml87.Glaze.Moulin.Proof.Engine.FormCalcQuiet
import Ml87.Glaze.Moulin.Proof.Engine.FormEnds
-- A copy of `Moulin.Proof.Engine.FormStageC`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.products Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.back Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs

def coreC (a : Draws G) (m : Field G → O) (R : Slot G → O) (t : Mid G) (c : Coins G)
    (w : (Fin 3 → Fin 8 → ℤ) × (Fin 2 → O) × (Field G → O)) : Steps G (Kept G) := do
  let D := t.D; let γ := challenge c.2.2; let x := a.sec j
  let hl := (← ints (hintOn a.n) 2 (.wide 51 0) 24 (crL D R)) - crL D R (res D x)
  let zb ← hintOn a.b 3 (.wide 3 0) 2 (fun _ => 1) fun b i => γ * nth b i
  let zc ← hintOn a.c 1 (.wide 3 0) 44 (fun _ => 16) (γ • ·)
  let zk ← a.k.times 0 γ
  let zl := γ • t.g + (← hintOn a.b 1 (.wide 15 881438214802) 2 (fun _ => 1) fun b => -γ • cross R b) + w.2.1
  closing D j c m (ko D R t.g) (claim w.2.2 (const D R m t.g t.ym (lanes D R (shares D x) hl w.1))) (answers j zb zc zk zl)
    (noises j zc zk zl) t.pr t.kept
def cubes : Steps G ((Fin 3 → Fin 8 → ℤ) × (Fin 2 → O) × (Field G → O)) := do
  let cuL ← .lift drawCu; let cu ← .lift drawCube
  guard (Accepts cuL cu)
  let u ← .lift flat
  pure (cuL, cu, u)
theorem cubes_bind {α : Type} (f : _ → Steps G α) : cubes >>= f = (do
    let cuL ← .lift drawCu; let cu ← .lift drawCube
    guard (Accepts cuL cu)
    let u ← .lift flat
    f (cuL, cu, u)) := by simp only [cubes, bind_assoc, pure_bind]
theorem quiet_cubes : Quiet (cubes (G := G)).run := quiet_bind (quiet_lift quiet_drawCu) fun _ =>
  quiet_bind (quiet_lift quiet_drawCube) fun _ => quiet_bind (quiet_guard _) fun _ =>
    quiet_bind (quiet_lift quiet_flat) fun _ => quiet_pure _
theorem lastC_eq (a : Draws G) (m : Field G → O) (R : Slot G → O) (t : Mid G) (c : Coins G) :
    lastC j a m R t c = cubes >>= coreC j a m R t c := by rw [cubes_bind]; rfl
def afterC (a : Draws G) (m : Field G → O) (r : Got G × Scene G)
    (w : (Fin 3 → Fin 8 → ℤ) × (Fin 2 → O) × (Field G → O)) : Steps G (Kept G) :=
  ifGood m r fun R => do let c ← toss; let t ← midC r.2 j (padOf r.1.held) a R; coreC j a m R t c w
theorem run_eq_after (a : Draws G) (m : Field G → O) (w : (Fin 3 → Fin 8 → ℤ) × (Fin 2 → O) × (Field G → O)) :
    Ops.run D ⟨id, hintOn a.n, hintOn a.b, hintOn a.c⟩ j
      ⟨m, res D (a.sec j), shares D (a.sec j), a.loose, a.k, w.1, w.2.1, w.2.2⟩ =
    D.exchange j 1 { body.ring := m } >>= fun r => afterC j a m r w := by
  unfold Ops.run
  refine bind_congr_of (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ h1
  obtain rfl : D1 = after D 1 r1 := h1
  unfold afterC ifGood
  dsimp only
  cases r1.rest with
  | none => rfl
  | some keys =>
    dsimp only [id]
    refine bind_congr fun _ => bind_congr fun c => ?_
    unfold midC
    simp only [bind_assoc]
    refine bind_congr fun lf => bind_congr fun c1 => bind_congr_of (ends_fly _ j 2 _) ?_
    rintro ⟨r2, D2⟩ h2
    obtain rfl : D2 = after (after D 1 r1) 2 r2 := h2
    dsimp only
    refine bind_congr fun _ => bind_congr fun p0 => bind_congr fun p1 => bind_congr fun p2 => bind_congr fun hp =>
      bind_congr fun held => bind_congr_of (ends_products _ j _ _) ?_
    rintro ⟨r3, D3⟩ h3
    obtain rfl : D3 = after _ 3 r3 := h3
    dsimp only
    refine bind_congr_of (ends_middle _ j _ _ _ _) ?_
    rintro ⟨kept, s, t, L, V, c1', c2, lane⟩ h4
    cases h4
    simp only [pure_bind]
    rfl
end Moulin.Engine.Hiding
