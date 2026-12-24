import Ml87.Glaze.Moulin.Proof.Engine.FormEnds
-- A copy of `Moulin.Proof.Engine.FormStageFormed`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] poly co onCo family elt hidden Hidden.hint Scene.exchange Scene.products Scene.middle Scene.finish
  Scene.rest Scene.weigh Scene.J Scene.dot Scene.proj Scene.values uncell cell near cut pos cen challenge moved tau Scene.map
  Scene.b Scene.first covers toss opening Scene.dealing Scene.back Scene.η Scene.ct Common.Coin.unif nth Form.on Scene.pairs

def fromHidden (n : Hidden fun _ : Fin 176 => 1) (b : Hidden fun _ : Fin 4 => 1) (c : Hidden fun _ : Fin 44 => 16)
    (y : Field G → O) (loose : Inputs) : Steps G (Kept G) := do
  let k ← covers
  let cuL : Fin 3 → Fin 8 → ℤ ← .lift (family fun _ => family fun _ => interval (G := G) (9 * 2 ^ 152))
  let cu : Fin 2 → O ← .lift (family fun _ => elt 1 (interval (G := G) (3 * 2 ^ 47)))
  guard (Accepts cuL cu)
  let u : Field G → O ← .lift flat
  let x := sec j n.known b.known c.known loose
  let res (i : Fin 176) := cen π0 (pos Q (D.s.a i * x.w .sk + x.nz i + y (.ct i)))
  Ops.run D ⟨id, hintFrom n, hintFrom b, hintFrom c⟩ j ⟨D.first x (padded u y), res,
    Sum.elim (fun v => cell (x.nz v.1 - res v.1) v.2) 0, loose, k, cuL, cu, u⟩
section
variable {D} {D' : Scene G} (h : Later D D')
include h
theorem dot_later : D'.dot = D.dot := by
  funext p x y; unfold Scene.dot Scene.pair; rw [h.2.2.1]
theorem cr_later : cr D' = cr D := by
  funext R n p; unfold cr Scene.pairs; rw [dot_later h, h.2.2.1]
theorem wp_later : wp D' = wp D := by
  funext R p; unfold wp; rw [dot_later h]
theorem big_later : big D' = big D := by
  have hc : D'.ct = D.ct := by funext k; unfold Scene.ct; rw [h.2.2.2 _ rfl]
  funext R lf p; unfold big Scene.J Scene.quad Scene.pair; rw [dot_later h, hc, h.1, h.2.2.1]
theorem values_later : D'.values = D.values := by
  funext σ R; unfold Scene.values Scene.pair; rw [h.2.2.1]
end
theorem formed_eq (y : Field G → O) (x : FirstDraws G) : D.formed y j x = (do
    let n ← hidden (fun _ : Fin 176 => 1) q (.wide 16 9062201101803) [0.0324, 0.0035, 0.0004]
    let b ← hidden (fun _ : Fin 4 => 1) 1 .small [0.0006, 0.0006, 0.0026, 0.0035]
    let c ← hidden (fun _ : Fin 44 => 16) 1 .small [0.0004, 0.0035]
    fromHidden D j n b c y x.loose) := by
  unfold Scene.formed fromHidden
  refine bind_congr fun n => bind_congr fun b => bind_congr fun c => bind_congr fun k => bind_congr fun cuL =>
    bind_congr fun cu => bind_both (guard_eq Iff.rfl) fun _ => ?_
  extract_lets part' noise' slot' x'
  refine bind_congr fun u => ?_
  extract_lets m
  unfold Ops.run
  refine bind_congr_of (ends_fly D j 1 _) ?_
  rintro ⟨r1, D1⟩ -
  dsimp only
  cases r1.rest with
  | none => rfl
  | some keys =>
    dsimp only [id]
    refine bind_congr fun _ => bind_congr fun c3 => bind_congr fun lf => bind_congr fun c1 => bind_congr ?_
    rintro ⟨r2, D2⟩
    refine bind_congr fun _ => bind_congr fun p0 => bind_congr fun p1 => bind_congr fun p2 => bind_congr fun hp =>
      bind_congr fun held => bind_congr_of (ends_products _ j _ _) ?_
    rintro ⟨r3, D3⟩ h3
    obtain rfl : D3 = after _ 3 r3 := h3
    refine bind_congr_of (ends_middle _ j _ _ _ _) ?_
    rintro ⟨kept, D4⟩ h4
    have h : Later { D2 with c1 := r2.coin.1 } D4 := by
      rw [show D4 = _ from h4]; exact ⟨rfl, rfl, rfl, fun f hf => if_neg (by omega)⟩
    unfold crL lanes const
    rw [cr_later h, wp_later h, big_later h, values_later h]
    dsimp only
    refine bind_congr fun hl => bind_congr fun zb => bind_congr fun zc => bind_congr fun zk => bind_congr fun zl => ?_
    rfl
end Moulin.Engine.Hiding
