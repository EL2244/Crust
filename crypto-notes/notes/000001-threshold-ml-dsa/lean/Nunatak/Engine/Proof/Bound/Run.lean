import Nunatak.Engine.Proof.Bound.Budget
import Common.Tools.OracleTable
/-! # Games of a plain world beside random oracles, as runs with a table

In a world with fixed functions in place of FIPS 204's hash and ExpandA, a program calls nothing of the world, and the
oracles that it answers aside are a table drawn as it is read. So its chance is a mean over one run of a host that keeps the
table. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common
open scoped ENNReal

variable {Z α β : Type} {V : Z → Type}

/-- The host of a plain world beside random oracles: no call of the world, and the table of the oracles. -/
def rh (ν : (z : Z) → PMF (V z)) : (y : Empty ⊕ Z) → Tab V → PMF (Two (fun _ : Empty => Unit) V y × Tab V)
  | .inl e, _ => e.elim
  | .inr z, T => ro ν z T

theorem under_keeps (ν : (z : Z) → PMF (V z)) (y : Empty ⊕ Z) (T : Tab V) (u : Env.closed.σ) :
    (under Env.closed.answer (keeps ν) y (T, u)).map (fun r => (r.1, r.2.1)) = rh ν y T := by
  rcases y with e | z
  · exact e.elim
  · cases h : T z with
    | some v =>
      simp only [under, keeps, h, rh, ro_some ν h, lawWith_pure, PMF.pure_map]
    | none =>
      simp only [under, keeps, h, rh, ro_none ν h]
      rw [lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]
      rfl

/-- A mean over a program with its oracles answered aside, in the closed environment, is a mean over the run with the table. -/
theorem mean_closed_aside (ν : (z : Z) → PMF (V z)) (q : Prog (Empty ⊕ Z) (Two (fun _ : Empty => Unit) V) α)
    (φ : α → ℝ≥0∞) : mean (Env.closed.law (aside ν q)) φ = mean (lawWith (rh ν) q fun _ => none) fun r => φ r.1 := by
  unfold aside
  have key := lawWith_abs (h := under Env.closed.answer (keeps ν)) (h' := rh ν) (fun u : Tab V × Env.closed.σ => u.1)
    (fun y u => under_keeps ν y u.1 u.2) q ((fun _ => none), PUnit.unit)
  rw [Env.mean_law]
  simp only [mean_lawWith_map, mean_lawWith_serve]
  show mean (PMF.pure PUnit.unit) _ = _
  refine (mean_pure _ _).trans ?_
  calc _ = mean ((lawWith (under Env.closed.answer (keeps ν)) q ((fun _ => none), PUnit.unit)).map
          fun r => (r.1, r.2.1)) (fun r => φ r.1) := (mean_map _ _ _).symm
    _ = _ := by rw [key]

/-- A program that calls nothing leaves the table as it was. -/
theorem lawWith_via_empty {Q' : Type} {R' : Q' → Type} {σ : Type} (h : (x : Q') → σ → PMF (R' x × σ))
    (R : Empty → Type) (k : (e : Empty) → Prog Q' R' (R e)) (p : Prog Empty R α) (s : σ) :
    lawWith h (p.via k) s = (fixed (fun e => e.elim) p).map (·, s) := by
  induction p with
  | ret a => simp [Prog.via, lawWith, fixed, PMF.pure_map]
  | draw l f ih => simp only [Prog.via, lawWith, fixed, ih, PMF.map_bind]
  | ask e f => exact e.elim

end Nunatak.Engine.Bound
