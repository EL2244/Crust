import MoulinUnaided.Proof.EngineWitness.CtlRun
import MoulinUnaided.Proof.EngineWitness.Decl
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} (X : Plot G) (j : Party G) (D : Scene G)

theorem mean_diagonal {A B C : Type} [Fintype (A × B × C)] [Fintype (Fin 3 → A × B × C)] [Nonempty (A × B × C)]
    (g : A × B × C → ℝ≥0∞) : mean (PMF.uniformOfFintype (Fin 3 → A × B × C)) (fun c => g ((c 0).1, (c 1).2.1, (c 2).2.2)) =
      mean (PMF.uniformOfFintype (A × B × C)) g := by
  let e : (Fin 3 → A × B × C) ≃ (Fin 3 → A × B × C) :=
    { toFun := fun c => ![((c 0).1, (c 1).2.1, (c 2).2.2), ((c 1).1, (c 0).2.1, (c 1).2.2), ((c 2).1, (c 2).2.1, (c 0).2.2)]
      invFun := fun c => ![((c 0).1, (c 1).2.1, (c 2).2.2), ((c 1).1, (c 0).2.1, (c 1).2.2), ((c 2).1, (c 2).2.1, (c 0).2.2)]
      left_inv := fun c => by funext i; fin_cases i <;> rfl
      right_inv := fun c => by funext i; fin_cases i <;> rfl }
  refine (mean_flat_perm e fun c => g (c 0)).trans ?_
  let e' : (Fin 3 → A × B × C) ≃ (A × B × C) × (Fin 2 → A × B × C) := (Fin.consEquiv fun _ => A × B × C).symm
  refine (mean_flat_equiv e' fun c => g c.1).trans ?_
  rw [mean_flat_prod]; simp only [Moulin.Base.mean_const]
def sixOf (p : PartyProg G ℤ) : PartyProg G (Fin 2 → Fin 1 → O) := family fun _ => family fun _ => elt 1 p
theorem quiet_sixOf {p : PartyProg G ℤ} (hp : Quiet p) : Quiet (sixOf p) := .family fun _ => .family fun _ => .elt _ hp
attribute [local irreducible] family elt Coin.unif secrets drawn Moulin.Engine.interval draw Quiet in
theorem quiet_taped (j : Party G) : Quiet (taped j) := by
  unfold taped
  refine .bind (.drawn j) fun _ => .bind (quiet_sixOf (.draw _)) fun _ => .bind (.unif _) fun _ => ?_
  refine .bind (.family fun _ => .elt _ (.draw _)) fun _ => .bind (.secrets _ _) fun ⟨_, _⟩ => ?_
  refine .bind (quiet_sixOf (.cube _)) fun _ => ?_
  exact .bind (quiet_sixOf (.draw _)) fun _ => .pure _
theorem half_le {a b l : ℝ≥0∞} (h : a + b = 1) (hb : b ≤ 1963 / 10000000 + l) (hl : l ≤ 1 / 8) : 1 / 2 + l ≤ a := by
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
theorem tiny_le {a b l : ℝ≥0∞} (h : a + b = 1) (hb : b ≤ 1963 / 10000000 + l) (hl : l ≤ 1 / 2 ^ 40) :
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
theorem mean_plus {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty A] [Nonempty B] [Nonempty C]
    {_ : Fintype (A × B × C × (Fin 32 → Bool))} (d : ∀ x : Fin 32 → Bool, Decidable (x = fun _ => false))
    (g : A × B × C × (Fin 32 → Bool) → ℝ≥0∞) :
    mean (PMF.uniformOfFintype (A × B × C × (Fin 32 → Bool))) (fun c => if c.2.2.2 = fun _ => false then g c else 0) =
      1 / 2 ^ 32 * mean (PMF.uniformOfFintype (A × B × C × (Fin 32 → Bool))) fun c => g (c.1, c.2.1, c.2.2.1, fun _ => false) := by
  let e : (A × B × C) × (Fin 32 → Bool) ≃ A × B × C × (Fin 32 → Bool) :=
    ⟨fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2), fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2), fun _ => rfl, fun _ => rfl⟩
  rw [← mean_flat_equiv e, ← mean_flat_equiv e, mean_flat_prod (α := A × B × C), mean_flat_prod (α := A × B × C), ← Moulin.Base.mean_mul]
  refine Moulin.Base.mean_congr _ fun x _ => ?_
  simp only [e, Equiv.coe_fn_mk, Moulin.Base.mean_const]
  rw [mean, tsum_eq_single (fun _ => false) fun b hb => by rw [if_neg hb, mul_zero], if_pos rfl, PMF.uniformOfFintype_apply]
  simp
  norm_num
variable {X j D} {n : Test} (hR : RangedOf) (hOk : D.Ok j) (hl : ∀ i ∈ D.t.old, j ≤ i) (hj : j ∉ D.t.new)
  (hlane : ∀ τ c cu gm, (X.s6 j { τ with x.cu := cu, x.gm := gm } c D).lane = (X.s6 j τ c D).lane) {A : Coins G → Prop}
  (hfine : ∀ τ c, τ.Ranged j → A c → τ.Goes (X.s6 j τ c D) j (challenge c.2.2) → X.Fine j τ c D {n} ∧
    let kept := X.kept j τ c D; let y := X.log j τ D
    ∃ r ∈ y.2.2, D.Reads j y.1 y.2.1 r ∧ ¬ D.Sound y.1 y.2.1 y.2.2 kept)
include hR hl hj hfine in
theorem Plot.ge : mean (lawD false (taped j)) (fun τ => mean (PMF.uniformOfFintype (Coins G)) fun c =>
    if A c then (if τ.Goes (X.s6 j τ c D) j (challenge c.2.2) then 1 else 0) else 0) ≤
      unsound D j (copy {n} D j) (X.hub j) (X.start D) := by
  unfold unsound copy
  rw [flows_logged, Moulin.Base.mean_map, liftM_eq, run_lift_bind, flows_quiet_bind _ (quiet_taped j), Moulin.Base.mean_bind]
  refine Moulin.Base.mean_mono _ fun τ hτ => ?_
  rw [liftM_eq, run_lift_bind, flows_quiet_bind _ (Quiet.unif _), Moulin.Base.mean_bind, lawD_unif, ← mean_diagonal]
  refine Moulin.Base.mean_mono _ fun c _ => ?_
  split_ifs with ha hc
  · obtain ⟨fine, ev⟩ := hfine τ (picked c) (hR G j τ hτ) ha hc
    obtain ⟨u, hu⟩ := X.plays j τ D hl hj {n} c (hR G j τ hτ).pad fine
    rw [hu, Moulin.Base.mean_pure, if_pos ⟨_, rfl, _, rfl, ev⟩]
  all_goals exact zero_le
theorem sum_one {α β : Type} (p : PMF α) (p' : PMF β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    mean p (fun a => mean p' fun b => if P a b then 1 else 0) + mean p (fun a => mean p' fun b => if P a b then 0 else 1) = 1 := by
  rw [← Moulin.Base.mean_add]
  refine (Moulin.Base.mean_congr _ fun τ _ => ?_).trans (Moulin.Base.mean_const _ 1)
  rw [← Moulin.Base.mean_add]
  refine (Moulin.Base.mean_congr _ fun c _ => ?_).trans (Moulin.Base.mean_const _ 1)
  split_ifs <;> simp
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
end MoulinUnaided.Engine.Witness.Ctl
