import Gyre.Party.Proof.SeedStage
import Gyre.Party.Proof.SeedTools
import Gyre.Links.Proof.SplitLate
/-! # Lazily: the table read lazily, and its values at new places drawn afresh -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Function
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
open scoped ENNReal
variable {p : Setup} (κ : Fixed) (g : Table) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (wide : Bool) (ids links : Fin p.N → Seed)

def placed (x : Move) (u : Lazy p) (v : Seed) (d : Draw p) : Set Pt := {z | ∃ j, z ∈ place κ g wide ids links x u.st u.gh v d j}
def stepAt (t : Pt → Seed32) (x : Move) (u : Lazy p) (w : Seed × Draw p) : Except Abort Bytes × Lazy p :=
  let d := taken κ g wide ids links t x u.st u.gh w.1 w.2
  let y := apply κ g H E Ends wide ids x u.st d
  (y.1, ⟨y.2, ghost u.st y.2 u.gh d, keep u.τ t (placed κ g wide ids links x u w.1 d), u.m + 1, u.dead⟩)
def hashAt (t : Pt → Seed32) (x : Label × Input) (u : Lazy p) : x.1.Out × Lazy p := (merge g t x, { u with τ := touch u.τ t x })
def freshStep (x : Move) (u : Lazy p) (w : Seed × Draw p) : Except Abort Bytes × Lazy p :=
  let q := place κ g wide ids links x u.st u.gh w.1 w.2
  let y := apply κ g H E Ends wide ids x u.st w.2
  (y.1, ⟨y.2, ghost u.st y.2 u.gh w.2, laid q w.2 u.τ, u.m + 1, u.dead ∨ ¬ Fresh u.τ q⟩)
/-- The lazy table. -/
def mlazy := both (σ := Lazy p) (hashStep g) fun x u =>
  (unif (Pt → Seed32)).bind fun s => (unif (Seed × Draw p)).map (stepAt κ g H E Ends wide ids links (fill u.τ s) x u)
/-- Fresh draws at new places. -/
def zero := both (σ := Lazy p) (hashStep g) fun x u =>
  (unif (Seed × Draw p)).map (freshStep κ g H E Ends wide ids links x u)
theorem staged (x : Move) (u : Lazy p) (v : Seed) :
    Staged (place κ g wide ids links x u.st u.gh v) fun t e => taken κ g wide ids links t x u.st u.gh v e := by
  simpa only [← taken_eq] using stages_staged (place_stages κ g wide ids links x u.st u.gh v)
def outAt (x : Move) (u : Lazy p) (v : Seed) (d : Draw p) (t : Pt → Seed32) : Except Abort Bytes × Lazy p :=
  ((apply κ g H E Ends wide ids x u.st d).1, ⟨(apply κ g H E Ends wide ids x u.st d).2,
    ghost u.st (apply κ g H E Ends wide ids x u.st d).2 u.gh d, keep u.τ t (placed κ g wide ids links x u v d), u.m + 1, u.dead⟩)
theorem out_swap (x : Move) (u : Lazy p) (v : Seed) (e : Draw p) (s : Pt → Seed32) (F : Fresh' u.τ (place κ g wide ids links x u.st u.gh v e)) :
    outAt κ g H E Ends wide ids links x u v (taken κ g wide ids links (fillT u.τ (swapF (place κ g wide ids links x u.st u.gh v) (e, s)).2) x u.st u.gh v
      (swapF (place κ g wide ids links x u.st u.gh v) (e, s)).1) (fillT u.τ (swapF (place κ g wide ids links x u.st u.gh v) (e, s)).2) =
    freshStep κ g H E Ends wide ids links x u (v, e) := by
  have st := swap_taken (τ := u.τ) (x := (e, s)) (staged κ g wide ids links x u v) F
  simp only at st; rw [st]
  unfold outAt freshStep
  refine Prod.ext rfl ?_
  show (⟨_, _, keep u.τ _ _, u.m + 1, u.dead⟩ : Lazy p) = ⟨_, _, laid _ e u.τ, u.m + 1, u.dead ∨ ¬ Fresh u.τ _⟩
  congr 1
  · funext z; unfold keep laid placed; dsimp only
    split
    · rename_i h; have h' : ∃ j, z ∈ place κ g wide ids links x u.st u.gh v e j := h
      rw [dif_pos h']; obtain ⟨j, hj⟩ := h'
      simp only [fillT, F.1 j z hj, Option.getD_none, sw_at F hj, choose_of F hj]
    · rename_i h; have h' : ¬ ∃ j, z ∈ place κ g wide ids links x u.st u.gh v e j := h
      rw [dif_neg h']
  · exact propext ⟨.inl, fun h => h.elim id fun n => absurd F n⟩
theorem map_prod {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → γ) :
    (unif (α × β)).map f = (unif α).bind fun a => (unif β).map fun b => f (a, b) := by
  rw [unif_prod, PMF.map_bind]; simp only [PMF.map_comp]; rfl
theorem step_couple (x : Move) (u : Lazy p) : Coupled (fun r r' => r = r' ∨ r'.2.dead) 1 0
    ((unif (Pt → Seed32)).bind fun s => (unif (Seed × Draw p)).map (stepAt κ g H E Ends wide ids links (fill u.τ s) x u))
    ((unif (Seed × Draw p)).map (freshStep κ g H E Ends wide ids links x u)) := by
  have e1 : ((unif (Pt → Seed32)).bind fun s => (unif (Seed × Draw p)).map (stepAt κ g H E Ends wide ids links (fill u.τ s) x u)) =
      (unif Seed).bind fun v => (unif (Draw p × (Pt → Seed32))).map fun y => stepAt κ g H E Ends wide ids links (fill u.τ y.2) x u (v, y.1) := by
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_map, mean_unif_prod]
    rw [mean_comm]; exact mean_congr _ fun v _ => by rw [mean_comm]
  rw [e1, map_prod]
  have cb := (Coupled.refl (unif Seed)).bind (k₂ := 1) (ε₂ := 0) (Rel₂ := fun (r r' : Except Abort Bytes × Lazy p) => r = r' ∨ r'.2.dead)
    (f := fun v => (unif (Draw p × (Pt → Seed32))).map fun y => stepAt κ g H E Ends wide ids links (fill u.τ y.2) x u (v, y.1))
    (f' := fun v => (unif (Draw p)).map fun e => freshStep κ g H E Ends wide ids links x u (v, e)) fun v v' e => ?_
  · simpa using cb
  subst e
  have hc := couple_swap (τ := u.τ) (staged κ g wide ids links x u v) (outAt κ g H E Ends wide ids links x u v)
    (fun e => freshStep κ g H E Ends wide ids links x u (v, e)) (fun r => r.2.dead) Eq (fun e h => .inr h) fun e s F => out_swap κ g H E Ends wide ids links x u v e s F
  exact hc.mono (fun a b h => h.imp id id) le_rfl le_rfl
end Gyre.Party.Seeds
