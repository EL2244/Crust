import Ml87.Glaze.Game.Proof.Pool.SplitTools
import Ml87.Glaze.Centred.Game.Proof.Pool.Defs
-- A copy of `Glaze.Centred.Game.Proof.Pool.SplitCell` at the constants of ML-DSA-87.
/-! # The coin of one attempt -/
noncomputable section
namespace Glaze.Game.Hybrid.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- What an attempt is dealt on. -/
structure Lot (Γ : Setting) where (set : Finset (Party Γ.ρ)) (last : Party Γ.ρ) (named : Party Γ.ρ → Coin) (order : Order Γ)
def Lot.shares (d : Lot Γ) (x : Coin) : Party Γ.ρ → Coin := update d.named d.last (x - ∑ l ∈ d.set, d.named l)
/-- The shares of the check, moved to fit the named shares. -/
def Lot.moved (d : Lot Γ) (r : Party Γ.ρ → Score) (i : Party Γ.ρ) : Score :=
  r i - if (d.set \ C).min = i then (d.named d.last).1 + ∑ l ∈ d.set ∩ C, ((d.named l).1 - r l) else 0
inductive Act (Γ : Setting) | touch (a b : Party Γ.ρ) | deal (d : Lot Γ) | share (i : Party Γ.ρ) | link (i : Party Γ.ρ) (lam : Four)
structure Mem (Γ : Setting) where
  (dealt : Option (Lot Γ × (Party Γ.ρ → Coin)) := none) (real : Option (Party Γ.ρ → Score) := none)
  (lam : Party Γ.ρ → Option Four := fun _ => none)
abbrev Pads (Γ : Setting) := Party Γ.ρ × Party Γ.ρ → Coin
abbrev OnPads (Γ : Setting) := Prog (Party Γ.ρ × Party Γ.ρ) fun _ => Coin
def portion (d : Lot Γ) (u : Party Γ.ρ → Coin) (i : Party Γ.ρ) : OnPads Γ Coin :=
  (fun r => u i + signed (d.set \ C) i r) <$> forMembers ((d.set \ C).erase i) 0 fun l => call (min i l, max i l)
/-- One call on a cell, as a program that reads pads. -/
def act (split : Bool) : Act Γ → Mem Γ → OnPads Γ ((Score × Triple) × Mem Γ)
  | .touch a b, e => (fun _ => (0, e)) <$> call (min a b, max a b)
  | .deal d, e => if e.dealt = none ∧ d.last ∈ d.set \ C then
      (fun x => (0, { e with dealt := some (d, d.shares x) })) <$> sample (Γ.row d.order.row).values else pure (0, e)
  | .share i, e => e.dealt.elim (pure (0, e)) fun z => if i ∈ z.1.set \ C then
      if split then (fun r => ((z.1.moved C r i, 0), { e with real := some r })) <$> sample (e.real.elim (sharing z.1.set z.1.order.row) .pure)
      else (fun c => ((c.1, 0), e)) <$> portion C z.1 z.2 i else pure (0, e)
  | .link i lam, e => e.dealt.elim (pure (0, e)) fun z => if i ∈ z.1.set \ C ∧ (e.lam i).getD lam = lam then
      (fun c => ((0, triple lam c), { e with lam := update e.lam i (some lam) })) <$> portion C z.1 z.2 i else pure (0, e)
abbrev Drawn (Γ : Setting) := Mem Γ × (Party Γ.ρ × Party Γ.ρ → Option Coin)
/-- The cell that draws each pad at its first read. -/
def drawn (split : Bool) (o : (B32 × ℕ) × Act Γ) (x : Drawn Γ) : PMF ((Score × Triple) × Drawn Γ) :=
  (lawWith (ro fun _ => Common.unif Coin) (act C split o.2 x.1) x.2).map fun r => (r.1.1, r.1.2, r.2)

/-! ## All pads at once -/
def parts (d : Lot Γ) (u : Party Γ.ρ → Coin) (m : Pads Γ) (i : Party Γ.ρ) : Coin :=
  if i ∈ d.set \ C then u i + signed (d.set \ C) i fun l => m (min i l, max i l) else 0
/-- The cell that holds all pads, and from the deal on the padded shares. -/
def whole (split : Bool) (o : (B32 × ℕ) × Act Γ) (x : Mem Γ × Pads Γ) : PMF ((Score × Triple) × Mem Γ × Pads Γ) := match o.2 with
  | .touch .. => .pure (0, x)
  | .deal d => if x.1.dealt = none ∧ d.last ∈ d.set \ C then
      (Γ.row d.order.row).values.map fun v => (0, { x.1 with dealt := some (d, parts C d (d.shares v) x.2) }, 0) else .pure (0, x)
  | .share i => x.1.dealt.elim (.pure (0, x)) fun z => if i ∈ z.1.set \ C then
      if split then (x.1.real.elim (sharing z.1.set z.1.order.row) .pure).map fun r => ((z.1.moved C r i, 0), { x.1 with real := some r }, x.2)
      else .pure (((z.2 i).1, 0), x) else .pure (0, x)
  | .link i lam => x.1.dealt.elim (.pure (0, x)) fun z => if i ∈ z.1.set \ C ∧ (x.1.lam i).getD lam = lam then
      .pure ((0, triple lam (z.2 i)), { x.1 with lam := update x.1.lam i (some lam) }, x.2) else .pure (0, x)
def collapse (e : Mem Γ) (m : Pads Γ) : Mem Γ × Pads Γ :=
  e.dealt.elim (e, m) fun z => ({ e with dealt := some (z.1, parts C z.1 z.2 m) }, 0)
theorem fixed_each {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α}
    (h : ∀ k, fixed g (f k) = .pure (v k)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim ..)
  | succ n ih =>
    simp only [each_succ, fixed_bind, h, ih fun k => h k.succ, PMF.pure_bind, fixed_pure]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
theorem fixed_portion (d : Lot Γ) (u : Party Γ.ρ → Coin) (m : Pads Γ) {i : Party Γ.ρ} (hi : i ∈ d.set \ C) :
    fixed (V := fun _ => Coin) m (portion C d u i) = .pure (parts C d u m i) := by
  rw [portion, fixed_map, forMembers, fixed_each (v := fun l => if l ∈ (d.set \ C).erase i then m (min i l, max i l) else 0) _ fun l => by
    split_ifs <;> rfl, PMF.pure_map, parts, if_pos hi]
  exact congrArg (fun z => PMF.pure (u i + z)) (sum_congr rfl fun l hl => by simp only [if_pos hl])
theorem whole_collapse (split : Bool) (o : (B32 × ℕ) × Act Γ) (e : Mem Γ) (m : Pads Γ) :
    whole C split o (collapse C e m) = (fixed (V := fun _ => Coin) m (act C split o.2 e)).map fun a => (a.1, collapse C a.2 m) := by
  obtain ⟨ℓ, o⟩ := o
  obtain ⟨_ | z, real, lam⟩ := e <;> cases o <;>
    simp only [whole, act, collapse, Option.elim, fixed_map, fixed_call, fixed_pure, PMF.pure_map, true_and, false_and, reduceCtorEq, if_false]
  all_goals split_ifs with a
  all_goals simp only [fixed_map, fixed_sample, fixed_pure, PMF.pure_map, PMF.map_comp, comp_def]
  · rw [fixed_portion C _ _ m a, PMF.pure_map]
  · rw [fixed_portion C _ _ m a.1, PMF.pure_map]; exact if_pos a
  · exact if_neg a
theorem refines_drawn (split : Bool) :
    Refines (fun x : Drawn Γ => (Shares.complete x.2).map (collapse C x.1)) (whole C split) (drawn C split) := fun o x => by
  have := congrArg (PMF.map fun a : ((Score × Triple) × Mem Γ) × Pads Γ => (a.1.1, collapse C a.1.2 a.2))
    (Shares.complete_run (act C split o.2 x.1) x.2)
  simp only [PMF.map_bind, PMF.map_comp, comp_def] at this
  simp only [drawn, PMF.bind_map, comp_def, whole_collapse, PMF.map_comp]
  exact this
end Glaze.Game.Hybrid.Apart
