import Glaze.Game.Proof.Pool.SplitLaw
/-! # The middle cell

The middle cell draws each link when it is first asked for, as a uniform value. Its triples read no share of `E`. Both settings of the coins
have it as a late form. -/
noncomputable section
namespace Glaze.Game.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- What the middle cell keeps from the deal on. A link is kept beside its challenge. -/
structure Hid (Γ : Setting) where
  (lot : Lot Γ) (key : Ext) (macs : Party Γ.ρ → Macs) (real : Option (Party Γ.ρ → Score)) (links : Party Γ.ρ → Option (Four × Four))
/-- A triple from the challenge, the link, the key and the shares that read neither `E` nor `μ`. -/
def linked (lam ℓ : Four) (Δ : Ext) (g : Macs) : Triple := (ℓ, fun j => g.2.2 j + lam j • g.2.1 + ℓ j • Δ, g.1)
theorem triple_build (lam : Four) (Δ : Ext) (e : Score) (μ : Four) (g : Macs) :
    triple lam (build Δ e μ g) = linked lam (fun j => μ j + lam j * e) Δ g := by
  refine Prod.ext rfl (Prod.ext (funext fun j => ?_) (add_zero _))
  show g.2.2 j + μ j • Δ + lam j • (g.2.1 + e • Δ) = g.2.2 j + lam j • g.2.1 + (μ j + lam j * e) • Δ
  module
def middle (o : (B32 × ℕ) × Act Γ) (y : Option (Hid Γ)) : PMF ((Score × Triple) × Option (Hid Γ)) := match o.2 with
  | .touch .. => .pure (0, y)
  | .deal d => if y = none ∧ d.last ∈ d.set \ C then (Common.unif Ext).bind fun Δ => (Common.unif (Party Γ.ρ → Macs)).map fun f =>
      (0, some ⟨d, Δ, mend (d.set \ C) d.last (d.target C Δ) f, none, fun _ => none⟩) else .pure (0, y)
  | .share i => y.elim (.pure (0, y)) fun e => if i ∈ e.lot.set \ C then
      (e.real.elim (sharing e.lot.set) .pure).map fun r => ((e.lot.moved C r i, 0), some { e with real := some r }) else .pure (0, y)
  | .link i lam => y.elim (.pure (0, y)) fun e => if i ∈ e.lot.set \ C ∧ ((e.links i).map (·.1)).getD lam = lam then
      ((e.links i).elim (Common.unif Four) fun z => .pure z.2).map fun ℓ =>
        ((0, linked lam ℓ e.key (e.macs i)), some { e with links := update e.links i (some (lam, ℓ)) }) else .pure (0, y)
/-- The masks that the links fix. -/
def Hid.masks (e : Hid Γ) (r : Party Γ.ρ → Score) (j : Party Γ.ρ) : Option Four :=
  (e.links j).map fun z k => z.2 k - z.1 k * e.lot.moved C r j
def Hid.fill (split : Bool) (e : Hid Γ) (r : Party Γ.ρ → Score) (μ : Party Γ.ρ → Four) : Mem Γ × Pads Γ :=
  (⟨some (e.lot, e.lot.built C e.key r μ e.macs), if split then e.real else none, fun j => (e.links j).map (·.1)⟩, 0)
/-- The cell with all pads, given the middle cell. -/
def filling (split : Bool) (y : Option (Hid Γ)) : PMF (Mem Γ × Pads Γ) :=
  y.elim ((Common.unif (Pads Γ)).map ({}, ·)) fun e => (if split then sharing e.lot.set else e.real.elim (sharing e.lot.set) .pure).bind
    fun r => (Shares.complete (e.masks C r)).map (e.fill C split r)
theorem fill_link (split : Bool) (e : Hid Γ) (r : Party Γ.ρ → Score) {i : Party Γ.ρ} (hi : i ∈ e.lot.set \ C) (lam ℓ : Four) :
    let e' : Hid Γ := { e with links := update e.links i (some (lam, ℓ)) }
    ((Shares.complete (e'.masks C r)).map fun μ => (((0 : Score), triple lam (e.lot.built C e.key r μ e.macs i)), e'.fill C split r μ)) =
      (Shares.complete (e'.masks C r)).map fun μ => ((0, linked lam ℓ e.key (e.macs i)), e'.fill C split r μ) := by
  intro e'
  simp only [Shares.complete, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun m => ?_)
  simp only [comp_apply, Lot.built, if_pos hi, triple_build, Hid.masks, e', update_self, Option.map_some, Option.getD_some, sub_add_cancel]
theorem masks_link (e : Hid Γ) (r : Party Γ.ρ → Score) {i : Party Γ.ρ} {lam : Four} (h : ((e.links i).map (·.1)).getD lam = lam) :
    Shares.complete (e.masks C r) = ((e.links i).elim (Common.unif Four) fun z => .pure z.2).bind fun ℓ =>
      Shares.complete (Hid.masks C { e with links := update e.links i (some (lam, ℓ)) } r) := by
  rcases c : e.links i with _ | z
  · rw [Shares.complete_new (c := i) (by simp [Hid.masks, c]), Option.elim_none,
      ← unif_map_equiv (Equiv.subRight fun k => lam k * e.lot.moved C r i), PMF.bind_map]
    conv_rhs => rw [unif_map_equiv]
    refine congrArg _ (funext fun ℓ => congrArg Shares.complete (funext fun j => ?_))
    by_cases a : j = i
    · subst a; simp only [Hid.masks, update_self]; rfl
    · simp only [Hid.masks, update_of_ne a]
  · obtain rfl : z.1 = lam := by simpa [c] using h
    rw [Option.elim_some, PMF.pure_bind, ← c, update_eq_self]
theorem refines_link (split : Bool) (ℓ : B32 × ℕ) (e : Hid Γ) (i : Party Γ.ρ) (lam : Four) :
    (filling C split (some e)).bind (whole C split (ℓ, .link i lam)) =
      (middle C (ℓ, .link i lam) (some e)).bind fun a => (filling C split a.2).map (a.1, ·) := by
  by_cases b : i ∈ e.lot.set \ C ∧ ((e.links i).map (·.1)).getD lam = lam
  · simp only [filling, middle, Option.elim_some, if_pos b, PMF.bind_bind, PMF.bind_map, comp_def, PMF.map_bind, PMF.map_comp,
      ← fill_link C split e _ b.1]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun r => ?_)
    rw [masks_link C e r b.2, PMF.bind_bind]
    refine congrArg _ (funext fun v => congrArg _ (funext fun μ => ?_))
    have : (fun j => (update e.links i (some (lam, v)) j).map (·.1)) = update (fun j => (e.links j).map (·.1)) i (some lam) :=
      comp_update (Option.map Prod.fst) ..
    simp only [whole, Hid.fill, Option.elim_some, comp_apply, this]
    exact if_pos b
  · simp only [filling, middle, Option.elim_some, if_neg b, PMF.bind_bind, PMF.bind_map, comp_def, whole, Hid.fill, PMF.pure_bind,
      PMF.map_bind, PMF.map_comp]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => if_neg b))
theorem refines_middle (split : Bool) : Refines (filling C split) (whole C split) (middle C) := by
  rintro ⟨ℓ, ⟨a, b⟩ | d | i | ⟨i, lam⟩⟩ y
  · exact (PMF.pure_bind (0, y) fun a : (Score × Triple) × Option (Hid Γ) => (filling C split a.2).map (a.1, ·)).symm
  · rcases y with _ | e
    · by_cases hd : d.last ∈ d.set \ C
      · have := congrArg (PMF.map fun c => (((0 : Score × Triple), (⟨some (d, c), none, fun _ => none⟩ : Mem Γ), (0 : Pads Γ)))) (parts_law hd)
        simp only [Lot.law, PMF.map_bind, PMF.map_comp, comp_def] at this
        simp only [filling, middle, whole, Option.elim, PMF.bind_map, comp_def, hd, and_self, if_true, this, PMF.bind_bind, ite_self,
          PMF.map_bind, PMF.map_comp, Shares.complete, Hid.masks, Hid.fill, Option.map_none, Option.getD_none]
      · simp only [filling, middle, whole, Option.elim, PMF.bind_map, comp_def, hd, and_false, if_false, PMF.pure_bind, PMF.map_comp]
        rfl
    · simp only [filling, middle, whole, Option.elim, PMF.bind_map, comp_def, reduceCtorEq, false_and, if_false, PMF.pure_bind, PMF.map_comp,
        PMF.bind_bind, PMF.map_bind, Hid.fill]
      rfl
  · rcases y with _ | e
    · simp only [filling, middle, whole, Option.elim, PMF.bind_map, comp_def, PMF.pure_bind, PMF.map_comp]
      rfl
    · by_cases b : i ∈ e.lot.set \ C
      · cases split <;> simp only [filling, middle, Option.elim_some, if_pos b, PMF.bind_bind, PMF.bind_map, comp_def, whole, Hid.fill,
          PMF.pure_bind, PMF.map_bind, PMF.map_comp, if_true, if_false, Bool.false_eq_true]
        · simp only [Lot.built, if_pos b]; rfl
        · rw [PMF.bind_comm (e.real.elim _ _)]; exact congrArg _ (funext fun _ => PMF.bind_comm ..)
      · simp only [filling, middle, Option.elim_some, if_neg b, PMF.bind_bind, PMF.bind_map, comp_def, whole, Hid.fill, PMF.pure_bind,
          PMF.map_bind, PMF.map_comp]
        rfl
  · rcases y with _ | e
    · simp only [filling, middle, whole, Option.elim, PMF.bind_map, comp_def, PMF.pure_bind, PMF.map_comp]
      rfl
    · exact refines_link C split ℓ e i lam
/-- **Both settings of a cell give the distribution of the middle cell.** -/
theorem drawn_same {Q α : Type} {R : Q → Type} (split : Bool) (p : Prog (((B32 × ℕ) × Act Γ) ⊕ Q) (Two (fun _ => Score × Triple) R) α) :
    (Prod.fst <$> p.serve (Cells.onCells Prod.fst (drawn C split)) fun _ => ({}, fun _ => none)).Same
      (Prod.fst <$> p.serve (Cells.onCells Prod.fst (middle C)) fun _ => none) := by
  refine (refines_drawn C split).meet (refines_middle C split) ?_ p
  simp only [Shares.complete, PMF.map_comp, filling, Option.elim]; rfl
end Glaze.Game.Hybrid.Apart
