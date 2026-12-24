import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.HintLine
import Ml87.Glaze.Moulin.Proof.Engine.HintRing
import Ml87.Glaze.Moulin.Proof.Engine.HintSmooth
-- A copy of `Moulin.Proof.Engine.HintLaw`, cut to what is used here, with no constant changed.
open Common Common.Subgaussian Shared.Circuit Moulin.Base
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open Matrix
open _root_.Common (gauss each)
variable {G : Setup} {α β σ ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ}

theorem flows_bind (e : Bool) (h : Network G σ) (p : PartyProg G α) (f : α → PartyProg G β) (s : σ) :
    flows e h (p >>= f) s = (flows e h p s).bind fun r => flows e h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => simp only [ret_bind, flows, PMF.pure_bind]
  | coin n k ih => simp only [coin_bind, flows, PMF.bind_bind, ih]
  | ask x k ih => cases x <;> simp only [ask_bind, flows, PMF.bind_bind, ih]
def Gives (p : PartyProg G α) (P : PMF α) : Prop := ∀ (σ : Type) (h : Network G σ) (s : σ), flows true h p s = P.map (·, s)
theorem Gives.pure (a : α) : Gives (G := G) (Pure.pure a) (.pure a) := fun _ _ _ => by
  simp only [Shared.Circuit.pure_def, flows, PMF.pure_map]
theorem Gives.bind {p : PartyProg G α} {P : PMF α} {f : α → PartyProg G β} {Q : α → PMF β} (hp : Gives p P)
    (hf : ∀ a, Gives (f a) (Q a)) : Gives (p >>= f) (P.bind Q) := fun σ h s => by
  rw [flows_bind, hp σ h s, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun a => hf a σ h s)
theorem Gives.map {p : PartyProg G α} {P : PMF α} (hp : Gives p P) (f : α → β) : Gives (f <$> p) (P.map f) :=
  hp.bind fun a => .pure (f a)
theorem pi_cons {n : ℕ} (P : Fin (n + 1) → PMF α) :
    Subgaussian.pi P = (P 0).bind fun a => (Subgaussian.pi fun i : Fin n => P i.succ).bind fun v => .pure (Fin.cons a v) := by
  ext y
  rw [pi_apply, Fin.prod_univ_succ, PMF.bind_apply, tsum_eq_single (y 0), PMF.bind_apply,
    tsum_eq_single (Fin.tail y), PMF.pure_apply, if_pos (Fin.cons_self_tail y).symm, mul_one, pi_apply]
  · rfl
  · intro v hv
    rw [PMF.pure_apply, if_neg, mul_zero]
    intro e; exact hv (by rw [e]; simp)
  · intro a ha
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    intro v
    rw [PMF.pure_apply, if_neg, mul_zero]
    rintro rfl; exact ha (by simp)
theorem Gives.each : ∀ {n : ℕ} {p : Fin n → PartyProg G α} {P : Fin n → PMF α}, (∀ i, Gives (p i) (P i)) →
    Gives (Common.each n p) (Subgaussian.pi P)
  | 0, _, P, _ => by
    have : Subgaussian.pi P = .pure Fin.elim0 := by
      ext y; rw [pi_apply, Subsingleton.elim y Fin.elim0]; simp
    rw [this]; exact .pure _
  | n + 1, _, P, hp => by
    rw [pi_cons]
    exact (hp 0).bind fun a => (Gives.each fun i => hp i.succ).bind fun v => .pure _
theorem Gives.family {p : ι → PartyProg G α} {P : ι → PMF α} (hp : ∀ i, Gives (p i) (P i)) : Gives (Engine.family p) (Subgaussian.pi P) := by
  have h := (Gives.each fun i => hp ((Fintype.equivFin ι).symm i)).map (· ∘ Fintype.equivFin ι)
  have e : (Subgaussian.pi fun i => P ((Fintype.equivFin ι).symm i)).map (· ∘ Fintype.equivFin ι) = Subgaussian.pi P := by
    ext y
    refine (map_equiv_apply _ ((Fintype.equivFin ι).symm.arrowCongr (Equiv.refl α)) y).trans ?_
    rw [pi_apply, pi_apply]
    exact Equiv.prod_comp (Fintype.equivFin ι).symm fun i => P i (y i)
  rw [← e]; exact h
theorem gives_draw (l : Dist) : Gives (draw (G := G) l) (gauss l.aim.1 l.aim.2) := fun _ _ _ => rfl
theorem gives_below (a : ℕ) : Gives (G := G) (below a) (upto a) := fun _ _ s => by
  rw [upto, PMF.map_comp]; rfl
theorem gives_grid (s : ℝ) : Gives (grid (G := G) s) (fine s) := (gives_draw (.around (2 ^ 160 * s) 0)).map _
theorem gives_list (d : ι → ℕ) (l : Dist) : Gives (family fun i => elt (d i) (draw (G := G) l))
    ((Subgaussian.pi fun _ : Coord d => gauss l.aim.1 l.aim.2).map build) := by
  have h := Gives.family (G := G) fun i =>
    (Gives.each (n := 16384 / d i) fun _ => gives_draw l).map fun v => poly (d i) (nth v)
  rw [pi_map, pi_sigma (n := fun i => Fin (16384 / d i)) fun _ _ => gauss l.aim.1 l.aim.2, PMF.map_comp] at h
  exact h
theorem gives_hint (h : Hidden d) (j : ℕ) (l : Dist) (d' : κ → ℕ) (f : (ι → O) → κ → O) :
    Gives (h.hint (G := G) j l d' f).run
      (((rounding (rows d d' f) (root d d' f l.aim.1 (h.a ^ 2 / h.μ.getD j 0)) (h.χ j)).map build).map some) := by
  rw [rounding, PMF.map_bind]
  exact ((Gives.family fun _ => gives_grid 1).bind fun u =>
    (Gives.family fun r => gives_draw (.around 2.5 _)).map build).map some
def reals {n : ℕ} (x : Coord d → ℤ) (y : Fin n → Coord d → ℝ) (j : ℕ) (k : Coord d) : ℝ := x k + nth y j k
theorem worth_lift {p : PartyProg G α} {P : PMF α} (hp : Gives p P) (f : α → Steps G β) (h : Network G σ) (s : σ)
    (g : β → σ → ℝ≥0∞) : worth true h (OptionT.lift p >>= f) s g = mean P fun a => worth true h (f a) s g := by
  have e : (OptionT.lift p >>= f).run = p >>= fun a => (f a).run := by
    change (p >>= fun a => pure (some a)) >>= _ = _
    rw [bind_assoc]; rfl
  rw [worth, e, flows_bind, hp, Base.mean_bind, Base.mean_map]; rfl
theorem worth_hidden (a : ℕ) (l : Dist) (μ : List ℝ) (q : Hidden d → (ι → O) → Steps G α)
    (hq : ∀ H k, q { H with known := k } = q H) (h : Network G σ) (s : σ) (g : α → σ → ℝ≥0∞) :
    let v := ((a / l.aim.1) ^ 2 + μ.sum)⁻¹
    worth true h (do
      let H ← hidden d a l μ; let x : ι → O ← family fun i => hard (G := G) (d i); q H (H.known + (a : ℤ) • x)) s g =
    mean (Subgaussian.pi fun _ : Coord d => gauss l.aim.1 l.aim.2) fun x =>
      mean (Subgaussian.pi fun j : Fin μ.length => Subgaussian.pi fun _ : Coord d => fine (a / √μ[j])) fun y =>
        mean (Subgaussian.pi fun k => split a v (v * ∑ j : Fin μ.length, μ[j] * reals x y j k)) fun z =>
          worth true h (q ⟨a, μ, 0, reals x y⟩ (build z)) s g := by
  intro v
  refine (worth_lift ((Gives.family fun _ : Coord d => gives_draw l).bind fun x =>
    (Gives.family fun j : Fin μ.length => Gives.family fun _ : Coord d => gives_grid (a / √μ[j])).bind fun y =>
      (Gives.family fun _ : Coord d => gives_below a).bind fun c =>
        (Gives.family fun k : Coord d => gives_draw (.around √(v - 3.2 ^ 2)
          ((v * ∑ j : Fin μ.length, μ[j] * reals x y j k - c k) / a))).bind fun w =>
            .pure (⟨a, μ, build (c + a • w), reals x y⟩ : Hidden d)) _ h s g).trans ?_
  simp only [Base.mean_bind, Base.mean_pure, split, pi_bind, pi_map, Base.mean_map]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => congrArg _ (funext fun c =>
    congrArg _ (funext fun w => ?_))))
  refine (worth_lift (gives_list d (.around 3.2 0)) _ h s g).trans ?_
  rw [Base.mean_map]
  refine congrArg _ (funext fun e => ?_)
  rw [← build_smul, ← build_add, ← hq ⟨a, μ, 0, reals x y⟩ (build (c + a • w))]
  rfl
end Moulin.Engine.Hint
