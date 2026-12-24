import Ml87.Glaze.Game.Proof.Pool.SplitTools
import Ml87.Glaze.Groups.Proof.Pool.Defs
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SplitCell` for keys on small groups.
/-! # The coins of one quartet, and the mask of one tie -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Glaze.Game.Hybrid.Apart
open Finset hiding image
variable {Γ : Setting}

/-- The link on the columns `lam`, as an additive map. -/
def linking (lam : Columns) : Quartet →+ Four :=
  .mk' (fun c => linkOf lam c.1 c.2) fun a b => by
    simp only [linkOf, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, sum_add_distrib]; abel
/-- What a quartet is dealt on: the honest members, the part of the coins that they do not hold, and the line. -/
structure Lot (Γ : Setting) where (crew : Finset (Party Γ.ρ)) (due : Four) (line : Line)
def Lot.sharing (d : Lot Γ) (q : Fin 4) : PMF (Party Γ.ρ → Score) := do
  let E ← d.line.coin
  given (Common.unif _) fun u => ∑ l ∈ d.crew, u l = E.1 - d.due q
def Lot.shares (d : Lot Γ) (last : Party Γ.ρ) (named : Party Γ.ρ → Four) (E : Four) : Party Γ.ρ → Four :=
  update named last (E - d.due - ∑ l ∈ d.crew.erase last, named l)
inductive Act (Γ : Setting)
  | touch (a b : Party Γ.ρ) | link (H : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (lam : Columns)
  | deal (d : Lot Γ) (last : Party Γ.ρ) (named : Party Γ.ρ → Four) (lam : Columns) | share (i : Party Γ.ρ) (q : Fin 4)
structure Mem (Γ : Setting) where
  (lams : List Columns := []) (dealt : Option (Lot Γ × (Party Γ.ρ → Four)) := none) (real : Fin 4 → Option (Party Γ.ρ → Score) := fun _ => none)
abbrev Pads (Γ : Setting) := Party Γ.ρ × Party Γ.ρ → Quartet
abbrev OnPads (Γ : Setting) := Prog (Party Γ.ρ × Party Γ.ρ) fun _ => Quartet
def portion (H : Finset (Party Γ.ρ)) (i : Party Γ.ρ) : OnPads Γ Quartet :=
  signed H i <$> forMembers (H.erase i) 0 fun l => call (min i l, max i l)
/-- One call on a cell, as a program that reads pads. -/
def act (split : Bool) : Act Γ → Mem Γ → OnPads Γ (Four × Mem Γ)
  | .touch a b, e => (fun _ => (0, e)) <$> call (min a b, max a b)
  | .link H i lam, e => if e.dealt = none then (fun c => (linking lam c, { e with lams := lam :: e.lams })) <$> portion H i else pure (0, e)
  | .deal d last named lam, e => if e.dealt = none ∧ last ∈ d.crew ∧ ∀ x ∈ e.lams, x = lam then
      (fun x => (0, { e with lams := [], dealt := some (d, d.shares last named x.1) })) <$> sample d.line.quartet else pure (0, e)
  | .share i q, e => e.dealt.elim (pure (0, e)) fun z => if i ∈ z.1.crew then
      if split then (fun r => (fun _ => r i, { e with real := update e.real q (some r) })) <$> sample ((e.real q).elim (z.1.sharing q) .pure)
      else (fun c => (fun _ => (z.2 i + c.1) q, e)) <$> portion z.1.crew i else pure (0, e)
abbrev Drawn (Γ : Setting) := Mem Γ × (Party Γ.ρ × Party Γ.ρ → Option Quartet)
/-- The cell that draws each pad at its first read. -/
def drawn (split : Bool) (o : (Sid × ℕ) × Act Γ) (x : Drawn Γ) : PMF (Four × Drawn Γ) :=
  (lawWith (ro fun _ => Common.unif Quartet) (act split o.2 x.1) x.2).map fun r => (r.1.1, r.1.2, r.2)

/-! ## All pads at once -/
def padded (H : Finset (Party Γ.ρ)) (m : Pads Γ) (i : Party Γ.ρ) : Quartet := signed H i fun l => m (min i l, max i l)
def parts (H : Finset (Party Γ.ρ)) (u : Party Γ.ρ → Four) (m : Pads Γ) (i : Party Γ.ρ) : Four := if i ∈ H then u i + (padded H m i).1 else 0
/-- The cell that holds all pads, and from the deal on the padded shares. -/
def whole (split : Bool) (o : (Sid × ℕ) × Act Γ) (x : Mem Γ × Pads Γ) : PMF (Four × Mem Γ × Pads Γ) := match o.2 with
  | .touch .. => .pure (0, x)
  | .link H i lam => if x.1.dealt = none then .pure (linking lam (padded H x.2 i), { x.1 with lams := lam :: x.1.lams }, x.2) else .pure (0, x)
  | .deal d last named lam => if x.1.dealt = none ∧ last ∈ d.crew ∧ ∀ y ∈ x.1.lams, y = lam then
      d.line.quartet.map fun v => (0, { x.1 with lams := [], dealt := some (d, parts d.crew (d.shares last named v.1) x.2) }, 0) else .pure (0, x)
  | .share i q => x.1.dealt.elim (.pure (0, x)) fun z => if i ∈ z.1.crew then
      if split then ((x.1.real q).elim (z.1.sharing q) .pure).map fun r => (fun _ => r i, { x.1 with real := update x.1.real q (some r) }, x.2)
      else .pure (fun _ => z.2 i q, x) else .pure (0, x)
def collapse (e : Mem Γ) (m : Pads Γ) : Mem Γ × Pads Γ :=
  e.dealt.elim (e, m) fun z => ({ e with dealt := some (z.1, parts z.1.crew z.2 m) }, 0)
theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ k, fixed g (f k) = .pure (v k)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each_succ, fixed_bind, h, ih fun k => h k.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_portion (H : Finset (Party Γ.ρ)) (m : Pads Γ) (i : Party Γ.ρ) :
    fixed (V := fun _ => Quartet) m (portion H i) = .pure (padded H m i) := by
  rw [portion, fixed_map, forMembers, fixed_each (v := fun l => if l ∈ H.erase i then m (min i l, max i l) else 0) _ fun l => by
    split_ifs <;> rfl, PMF.pure_map, padded]
  exact congrArg PMF.pure (sum_congr rfl fun l hl => by simp only [if_pos hl])
theorem whole_collapse (split : Bool) (o : (Sid × ℕ) × Act Γ) (e : Mem Γ) (m : Pads Γ) :
    whole split o (collapse e m) = (fixed (V := fun _ => Quartet) m (act split o.2 e)).map fun a => (a.1, collapse a.2 m) := by
  obtain ⟨ℓ, o⟩ := o
  obtain ⟨lams, _ | z, real⟩ := e <;> cases o <;>
    simp only [whole, act, collapse, Option.elim, fixed_map, fixed_call, fixed_pure, PMF.pure_map, true_and, false_and, reduceCtorEq, if_false,
      if_true, fixed_portion]
  all_goals split_ifs with a
  all_goals simp only [fixed_map, fixed_sample, fixed_pure, PMF.pure_map, PMF.map_comp, comp_def, fixed_portion, parts, if_pos a]
theorem refines_drawn (split : Bool) :
    Refines (fun x : Drawn Γ => (Shares.complete x.2).map (collapse x.1)) (whole split) (drawn split) := fun o x => by
  have := congrArg (PMF.map fun a : (Four × Mem Γ) × Pads Γ => (a.1.1, collapse a.1.2 a.2)) (Shares.complete_run (act split o.2 x.1) x.2)
  simp only [PMF.map_bind, PMF.map_comp, comp_def] at this
  simp only [drawn, PMF.bind_map, comp_def, whole_collapse, PMF.map_comp]
  exact this

/-! ## Masks of ties -/
/-- The cell of a mask, which is `none` once the tie is sent. The call `none` draws the mask. -/
def masked (split : Bool) (o : Name Γ × Option Four) (x : Option (Option Four)) : PMF (Four × Option (Option Four)) :=
  x.elim (.pure (0, x)) fun t => (t.elim (Common.unif Four) .pure).map fun v =>
    o.2.elim (0, some (some v)) fun shift => (v + if split then 0 else shift, none)
/-- The cell that draws the tie itself. -/
def unmasked (o : Name Γ × Option Four) (y : Option Bool) : PMF (Four × Option Bool) :=
  y.elim (.pure (0, y)) fun _ => o.2.elim (.pure (0, some true)) fun _ => (Common.unif Four).map (·, none)
theorem masked_same {Q α : Type} {R : Q → Type} (split : Bool) (p : Prog ((Name Γ × Option Four) ⊕ Q) (Two (fun _ => Four) R) α) :
    (Prod.fst <$> p.serve (Cells.onCells Prod.fst (masked split)) fun _ => some none).Same
      (Prod.fst <$> p.serve (Cells.onCells Prod.fst unmasked) fun _ => some false) := by
  refine Cells.same (K := fun _ y => y.elim (.pure none) fun b => if b then (Common.unif Four).map (some ∘ some) else .pure (some none))
    (Inv := fun _ _ => True) (fun _ => rfl) (fun _ => trivial) (fun _ _ _ _ _ => trivial) ?_ p
  have shift (c : Four) : ((Common.unif Four).map fun v => (v + c, (none : Option (Option Four)))) = (Common.unif Four).map (·, none) := by
    conv_rhs => rw [← unif_map_equiv (Equiv.addRight c), PMF.map_comp]
    rfl
  rintro ⟨h, _ | c⟩ (_ | _ | _) - <;>
    simp only [masked, unmasked, Option.elim, PMF.pure_bind, PMF.pure_map, PMF.bind_map, comp_def, PMF.map_comp, if_true, if_false,
      Bool.false_eq_true, shift]
  exacts [PMF.bind_pure_comp .., (PMF.bind_pure_comp ..).symm, (PMF.bind_pure_comp ..).trans ((shift _).trans (PMF.bind_pure_comp ..).symm)]
end Glaze.Game.Joined.Hybrid.Apart
