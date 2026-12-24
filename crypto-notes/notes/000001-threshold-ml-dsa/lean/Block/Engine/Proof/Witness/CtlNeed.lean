import Block.Engine.Proof.Witness.CtlRun
import Block.Engine.Proof.Witness.Decl
import MoulinUnaided.Proof.EngineWitness.CtlNeed
open _root_.Common Moulin.Base MoulinBlock.Engine
noncomputable section
namespace MoulinBlock.Engine
export MoulinUnaided.Engine (Witness.Ctl.mean_diagonal Witness.Ctl.mean_plus Witness.Ctl.sum_one)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (D : Scene G)

def sixOf (p : PartyProg G ℤ) : PartyProg G (Fin 2 → Fin 1 → O) := family fun _ => family fun _ => elt 1 p
theorem quiet_sixOf {p : PartyProg G ℤ} (hp : Quiet p) : Quiet (sixOf p) := .family fun _ => .family fun _ => .elt _ hp
attribute [local irreducible] family elt Coin.unif secrets drawn MoulinBlock.Engine.interval draw Quiet in
theorem quiet_taped (j : Party G) {b : Bool} : Quiet (taped j b) := by
  unfold taped
  refine .bind (.drawn j) fun _ => .bind (quiet_sixOf (.draw _)) fun _ => .bind (.unif _) fun _ => ?_
  refine .bind (.family fun _ => .elt _ (.draw _)) fun _ => .bind (.secrets _ _) fun ⟨_, _⟩ => ?_
  refine .bind (quiet_sixOf (.cube _)) fun _ => ?_
  exact .bind (quiet_sixOf (.draw _)) fun _ => .pure _
theorem half_le {a b l : ℝ≥0∞} (h : a + b = 1) (hb : b ≤ 4099 / 10000000 + l) (hl : l ≤ 1 / 8) : 1 / 2 + l ≤ a := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_self_add)
  have hb' : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  have hl' : l ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hl
  have h1 := congrArg ENNReal.toReal h
  have h2 := ENNReal.toReal_mono (by finiteness) hb
  have h3 := ENNReal.toReal_mono (by finiteness) hl
  rw [ENNReal.toReal_add ha hb'] at h1
  rw [ENNReal.toReal_add (by finiteness) hl'] at h2
  refine (ENNReal.toReal_le_toReal (by finiteness) ha).1 ?_
  rw [ENNReal.toReal_add (by finiteness) hl']
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h1 h2 h3 ⊢
  linarith
theorem tiny_le {a b l : ℝ≥0∞} (h : a + b = 1) (hb : b ≤ 4099 / 10000000 + l) (hl : l ≤ 1 / 2 ^ 40) :
    1 / 2 ^ 33 + l ≤ 1 / 2 ^ 32 * a := by
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_self_add)
  have hb' : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ le_add_self)
  have hl' : l ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hl
  have h1 := congrArg ENNReal.toReal h
  have h2 := ENNReal.toReal_mono (by finiteness) hb
  have h3 := ENNReal.toReal_mono (by finiteness) hl
  rw [ENNReal.toReal_add ha hb'] at h1
  rw [ENNReal.toReal_add (by finiteness) hl'] at h2
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  rw [ENNReal.toReal_add (by finiteness) hl']
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_pow] at h1 h2 h3 ⊢
  linarith
def plus (c : Coins G) : Coins G := (c.1, c.2.1, c.2.2.1, fun _ => false)
variable {X j D} {n : Test} (hR : RangedOf) (hOk : D.Ok j) (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new)
  (hlane : ∀ τ c cu gm, (X.s6 j { τ with x.cu := cu, x.gm := gm } c D).lane = (X.s6 j τ c D).lane) {A : Coins G → Prop}
  (hfine : ∀ τ c, τ.Ranged j → A c → τ.Goes (X.s6 j τ c D) j (challenge c.2.2) → X.Fine j τ c D {n} ∧
    let kept := X.kept j τ c D; let y := X.log j τ D
    ∃ r ∈ y.2.2, D.Reads j y.1 y.2.1 r ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept)
include hR hl hj hfine in
theorem Plot.ge : mean (lawD false (taped j D.L.block)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if A c then (if τ.Goes (X.s6 j τ c D) j (challenge c.2.2) then 1 else 0) else 0) ≤
      unsound D j (copy {n} D j) (X.hub j) (X.start D) := by
  unfold unsound copy
  rw [flows_logged, Moulin.Base.mean_map, liftM_eq, run_lift_bind, flows_quiet_bind _ (quiet_taped j), Moulin.Base.mean_bind]
  refine Moulin.Base.mean_mono _ fun τ hτ => ?_
  rw [liftM_eq, run_lift_bind, flows_quiet_bind _ (Quiet.unif _), Moulin.Base.mean_bind, lawD_unif, ← mean_diagonal]
  refine Moulin.Base.mean_mono _ fun c _ => ?_
  split_ifs with ha hc
  · obtain ⟨fine, ev⟩ := hfine τ (picked c) (hR G j _ τ hτ) ha hc
    obtain ⟨u, hu⟩ := X.plays j τ D hl hj {n} c (hR G j _ τ hτ).pad fine
    rw [hu, Moulin.Base.mean_pure, if_pos ⟨_, rfl, _, rfl, ev⟩]
  all_goals exact zero_le
include hR hOk hl hj hlane hfine
theorem Plot.needs (hA : ∀ c, A c) (hlong : long false D.s ≤ 1 / 8) :
    1 / 2 + long false D.s ≤ unsound D j (copy {n} D j) (X.hub j) (X.start D) := by
  refine (half_le (sum_one _ _ _) (declinesOn j hOk.2.2.1 (sc := fun τ c => X.s6 j τ c D)
    (fun τ c => ⟨rfl, rfl, rfl, rfl, fun cu gm => hlane τ c cu gm⟩) (·.2.2)) hlong).trans ?_
  simpa only [hA, if_true] using Plot.ge hR hl hj hfine
theorem Plot.needs_plus (hA : A = fun c => c.2.2.2 = fun _ => false) (hlong : long false D.s ≤ 1 / 2 ^ 40) :
    1 / 2 ^ 33 + long false D.s ≤ unsound D j (copy {n} D j) (X.hub j) (X.start D) := by
  subst hA
  refine (tiny_le (sum_one _ _ _) (declinesOn j hOk.2.2.1 (sc := fun τ c => X.s6 j τ (plus c) D)
    (fun τ c => ⟨rfl, rfl, rfl, rfl, fun cu gm => hlane τ _ cu gm⟩) fun c => (plus c).2.2) hlong).trans
    (le_trans (le_of_eq ?_) (Plot.ge hR hl hj hfine))
  rw [← Moulin.Base.mean_mul]
  exact Moulin.Base.mean_congr _ fun τ _ => (mean_plus (fun _ => propDecidable _) fun c : Coins G =>
    if τ.Goes (X.s6 j τ c D) j (challenge c.2.2) then 1 else 0).symm
end MoulinBlock.Engine.Witness.Ctl
