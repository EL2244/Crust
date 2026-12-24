import Moulin.Proof.Engine.RedrawMate
import MoulinUnaided.Carries.Proof.Engine.FormMidAid
import MoulinUnaided.Carries.Proof.Engine.RedrawMateCalc
import MoulinUnaided.Carries.Proof.Engine.RedrawRear
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {ρ : Rules G} {s : Crs G} {u u' : Secrets}

variable {t : Task G} {j : Party G}

variable {Δ : Points G} {δ : Dealt} {N : Option (Kept G) → Prop} {W : Option (Kept G) → Option (Kept G) → Prop}
theorem mates_memberC (ht : (ρ.lay t).Fits t) (hj : (honest t.old).head? ≠ some j) (x : FirstDraws G) :
    Mates ρ u u' t j ((scene ρ s t).partyC j x) ((scene ρ s t).partyC j x) := by
  refine mates_of ?_
  rw [if_neg hj]
  simp only [Scene.partyC, Scene.frontC, bind_assoc]
  refine tw_fly _ _ _ (alike_self fun _ => rfl) fun r1 _ _ => ?_
  dsimp only
  refine tw_same (quiet_run_lift (.family fun _ => .family fun _ => .elt _ (.draw _))) fun ga => ?_
  refine tw_same quiet_toss fun c1 => tw_fly _ _ _ (alike_self fun _ => rfl) fun r2 g hg => ?_
  obtain rfl := hg rfl
  dsimp only
  refine tw_same (quiet_run_guard _) fun _ => tw_same (quiet_run_lift (.unif _)) fun held => ?_
  refine tw_same (quiet_run_lift (.family fun _ => .elt _ (.draw _))) fun pm => tw_productsC _ _ _ _ fun r3 g3 => ?_
  dsimp only
  conv => arg 6; rw [← add_zero (Sum.elim _ _ : Var → Fq)]
  refine tw_middle _ j ht _ 0 _ _ _ r3 g3 (fun out h seen c hb => ?_) fun z hz b hb κ hκ hA => ?_
  · simp only [pure_bind]
    refine tw_same (quiet_run_lift (.secrets _ _)) fun y => tw_back _ _ _ _ _ _ ⟨?_, fun κ hκ => ?_⟩
    · simp only [Option.map, move, if_neg hj]
    · cases hκ
      exact ⟨fun hn => by_contra fun h0 => hb (.inr ⟨hn, h0⟩), fun h => absurd h hj⟩
  · cases hκ
    have : b = z.1 := by
      simp only [pure_bind] at hb
      rcases hb with hb | hb <;> exact Gives.bind _ (fun y => gives_back _ _ _ _ _ _) b hb
    subst this
    rcases hz with ⟨y, -, h0⟩ | ⟨hn, h0⟩
    exacts [h0 (on_zero _), h0 (hA.1 hn)]

theorem keeps_shift (D : Scene G) (L : Layout G) (hε : ∀ p c, D.L.Shown D.t p c → L.exact u.1 (.inr (p, c)) = L.exact u'.1 (.inr (p, c)))
    (a : Spot → Fq) (b : Fin 192 → Cell → Fq) (r : Got G) (g : Dealt) :
    (Sum.elim ((Sum.elim (fun v => u'.1 v - a v) 0 : Var → Fq) ∘ .inl)
      (D.keeps j (fun p c => L.exact u'.1 (.inr (p, c)) - b p c) { r with given := g }) : Var → Fq) =
      Sum.elim ((Sum.elim (fun v => u.1 v - a v) 0 : Var → Fq) ∘ .inl) (D.keeps j (fun p c => L.exact u.1 (.inr (p, c)) - b p c) r) +
        (L.exact u'.1 - L.exact u.1) := by
  funext v
  rw [Pi.add_apply, Pi.sub_apply]
  cases v with
  | inl v => iterate 2 rw [Sum.elim_inl, Function.comp_apply, Sum.elim_inl, exact_inl']
             ring
  | inr z =>
    rw [Sum.elim_inr, Sum.elim_inr, Scene.keeps, Scene.keeps]
    split_ifs with h
    · rw [hε _ _ h, sub_self, add_zero]
    · rw [show D.carried j { r with given := g } z = D.carried j r z from rfl]; ring
theorem tw_secondC (ht : (ρ.lay t).Fits t) (hj : (honest t.old).head? = some j) (hs : Static ρ u u' t) {D : Scene G} (h1 : D.t = t)
    (h2 : D.L = ρ.lay t) {pad : O} (a m res R) : Tw (shift ρ u u' t) (shift ρ u u' t (some j)) (Fails ρ u u' t j)
      (fun o o' => o' = o.map (move ρ u u' t j) ∧ ∀ κ ∈ o, Agrees ρ u u' t j κ)
      (secondC D j a m res R pad (Sum.elim (fun v => u.1 v - cell (R (.ph v.1)) v.2) 0) u.2)
      (secondC D j a m res R pad (Sum.elim (fun v => u'.1 v - cell (R (.ph v.1)) v.2) 0) u'.2) := by
  subst h1
  have hε (p c) (hp : D.L.Shown D.t p c) : D.L.exact u.1 (.inr (p, c)) = D.L.exact u'.1 (.inr (p, c)) := by
    rw [h2] at hp ⊢; exact hs.1 p c hp
  unfold secondC
  simp only [values_veil]
  refine tw_same quiet_toss fun c3 => tw_same (quiet_hint' _ _ _ _ _) fun lf => tw_same quiet_toss fun c1 => ?_
  refine tw_fly _ _ _ ?_ fun r2 g hg => ?_
  · unfold Alike
    rw [if_pos rfl, fresh_shift (u := u) (u' := u'), seals_shift rfl h2]
  obtain rfl := hg rfl
  refine tw_same (quiet_run_guard _) fun _ => ?_
  iterate 3 refine tw_same (quiet_hintℤ' _ _ _ _) fun _ => ?_
  refine tw_same (quiet_hint' _ _ _ _ _) fun hp => tw_same (quiet_run_lift (.unif _)) fun held => ?_
  dsimp only [took]
  have hm (D' : Scene G) (e1 : D'.L = D.L) (e2 : D'.t = D.t) (X pr) (b : Fin 192 → Cell → Fq) :
      D'.productsC j (X, fun p c => D.L.exact u'.1 (.inr (p, c)) - b p c) pr =
        D'.productsC j (X, fun p c => D.L.exact u.1 (.inr (p, c)) - b p c) pr :=
    products_congrC D' j (fun _ _ => rfl) (fun p c hp => congrArg (· - b p c) (hε p c (e1 ▸ e2 ▸ hp)).symm) pr
  rw [hm _ ?a ?b]
  case a => rfl
  case b => rfl
  refine tw_productsC _ _ _ _ fun r3 g3 => ?_
  dsimp only
  rw [keeps_shift (u := u) (u' := u') _ _ ?e]
  case e => exact hε
  refine tw_middle _ j (by exact h2 ▸ ht) _ _ _ _ _ r3 g3 (fun out h seen c hb => ?_) fun z hz b hb κ hκ hA => ?_
  · have h0 : ∀ y ∈ seen, y.1.on (D.L.exact u'.1 - D.L.exact u.1) = 0 := fun y hy => by_contra fun h => hb (.inl ⟨y, hy, h⟩)
    dsimp only
    refine tw_closing _ _ _ _ _ _ _ _ _ _ _ _ (funext fun l => lane_shift D.L _ (lane_on _ (fun p c hp => ?_) h0 l))
      ⟨?_, fun κ hκ => ?_⟩
    · rw [Pi.sub_apply, hε p c hp, sub_self]
    · rw [Option.map_some, move, if_pos hj, if_pos hj, ← h2]
    · cases hκ
      refine ⟨fun hn => by_contra fun h0 => hb (.inr ⟨hn, h0⟩), fun _ => ⟨hs, fun y hy => ?_⟩⟩
      rw [← h2]
      exact (sub_eq_zero.1 ((on_sub _ _ _).symm.trans (h0 y hy))).symm
  · cases hκ
    have : b = z.1 := by rcases hb with hb | hb <;> exact gives_closing _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hb
    subst this
    rcases hz with ⟨y, hy, h0⟩ | ⟨hn, h0⟩
    · exact h0 ((on_sub _ _ _).trans (sub_eq_zero.2 (h2 ▸ ((hA.2 hj).2 y hy).symm)))
    · exact h0 (hA.1 hn)
attribute [local irreducible] Quiet lists in
theorem mates_veilC (ht : (ρ.lay t).Fits t) (hj : (honest t.old).head? = some j) (hs : Static ρ u u' t) (x : FirstDraws G) :
    Mates ρ u u' t j (veilC u (scene ρ s t) j x) (veilC u' (scene ρ s t) j x) := by
  refine mates_of ?_
  rw [if_pos hj]
  unfold veilC rearC
  refine tw_same (quiet_run_lift .flat) fun y => ?_
  refine tw_same (quiet_lists' (G := G)) fun a => ?_
  refine tw_fly _ _ _ (alike_self fun h => by cases h) fun r1 _ _ => ?_
  dsimp only
  cases r1.rest with
  | none => exact tw_failure
  | some keys =>
    refine tw_same (quiet_run_guard _) fun _ => ?_
    exact tw_secondC ht hj hs (by rfl) (by rfl) _ _ _ _
end Moulin.Engine.Redraw
