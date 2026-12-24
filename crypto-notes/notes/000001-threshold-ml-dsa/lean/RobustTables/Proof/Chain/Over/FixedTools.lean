import RobustTables.Proof.Chain.Over.Plan
import RobustTables.Proof.Batches.Over.Normal

/-! # The true tools and the oracles of the run as one host -/
noncomputable section
namespace RobustTables.Chain.Onto
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Over (nonceX)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Over
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
namespace Flat
open Common.Prog Batch.Over.Norm
variable {Q ρ α : Type} {A : Q → Type}

/-- The state of the tallies, and the table of the oracles of the run. -/
abbrev Tools (R : Y.firm.Course) (C : Finset p.Party) := ((R.tallying C).commits.State × Unit) × Tab (Course.Extra.Val (Y := R) (C := C))
def firstTools (R : Y.firm.Course) (C : Finset p.Party) : Tools R C := ((.start _, ()), fun _ => none)
variable (ws : (R.words C).Table) (ts : (R.tallying C).Table)
/-- The true tools, with the oracles of the run drawn as they are read. -/
def trueSide : Side R C (Tools R C)
  | .inl z, s => (ro Course.Extra.law z s.2).map fun r => (r.1, s.1, r.2)
  | .inr (.inl c), s => .pure (RobustTools.Wording.real ws c, s)
  | .inr (.inr x), s => (lawWith (fun z => ro (Course.Extra.law (Y := R) (C := C)) (.inr z))
      (RobustTools.Tallying.steps (fun x _ => .pure (RobustTools.Tallying.real ts x, ())) (fun _ _ _ _ _ => True) False x s.1) s.2).map
      fun r => (r.1.1, r.1.2, r.2)
/-- The same as code over further calls. -/
def base : (x : (Q ⊕ R.Extra C) ⊕ R.Tool C) → Tools R C → Prog Q A (Two (Two A Course.Extra.Val) Tool.Reply x × Tools R C)
  | .inl (.inl z), t => (·, t) <$> call z
  | .inl (.inr z), t => (fun r => (r.1, t.1, r.2)) <$> keeps (V := A) Course.Extra.law (.inr z) t.2
  | .inr x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (trueTools ws ts x t.1).serve (keeps (V := A) Course.Extra.law) t.2
theorem tooled_eq (x : R.Over C Q A α) : tooled (trueTools ws ts) (.start _, ()) x = Prod.fst <$> x.serve (base ws ts) (firstTools R C) := by
  rw [tooled, aside, serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  congr 2
  funext c u
  rcases c with (z | z) | z
  · rfl
  · simp only [base, serve_map, serve_call, Functor.map_map]
  · rfl
variable (H : (x : Q) → ρ → PMF (A x × ρ))
theorem keeps_law {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) (e : ρ) :
    lawWith H (keeps (V := A) ν (.inr z) T) e = (ro ν z T).map (·, e) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h]
    simp only [keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [ro_some ν h]
    simp only [keeps, h, lawWith_pure, PMF.pure_map]
theorem base_law (z) (t : Tools R C) (e : ρ) :
    lawWith H (base ws ts z t) e = (beside H (trueSide ws ts) z (e, t)).map fun r => ((r.1, r.2.2), r.2.1) := by
  rcases z with (z | z) | c | x
  · simp only [base, beside, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · simp only [base, beside, trueSide, lawWith_map, PMF.map_comp]
    rw [keeps_law H Course.Extra.law z t.2 e, PMF.map_comp]; rfl
  · simp only [base, beside, trueSide, trueTools, serve_pure, lawWith_map, lawWith_pure, PMF.pure_map]
  · simp only [base, beside, trueSide, trueTools, serve_via, own, serve_call, lawWith_map, PMF.map_comp]
    rw [lawWith_still (k' := fun z => ro (Course.Extra.law (Y := R) (C := C)) (.inr z)) fun z T => keeps_law H _ _ T e, PMF.map_comp]; rfl
theorem base_fixed (o : (x : Q) → A x) (z) (t : Tools R C) : fixed o (base ws ts z t) = sided o (trueSide ws ts) z t := by
  rw [fixed_eq_lawWith]
  refine (congrArg (PMF.map Prod.fst) (base_law ws ts (ρ := Unit) (fun x _ => .pure (o x, ())) z t ())).trans ((PMF.map_comp ..).trans ?_)
  rcases z with (z | z) | z
  · exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · exact (PMF.map_comp ..).trans (PMF.map_id _)
  · exact (PMF.map_comp ..).trans (PMF.map_id _)
theorem mean_tooled (x : R.Over C Q A α) (e : ρ) (φ : α × ρ → ℝ≥0∞) : mean (lawWith H (tooled (trueTools ws ts) (.start _, ()) x) e) φ =
    mean (lawWith (beside H (trueSide ws ts)) x (e, firstTools R C)) fun r => φ (r.1, r.2.1) := by
  have a := lawWith_abs (h := beside H (trueSide ws ts)) (h' := Common.under H (base ws ts)) (fun s => (s.2, s.1))
    (fun z s => by rw [Common.under, base_law, PMF.map_comp]; rfl) x (e, firstTools R C)
  rw [tooled_eq, mean_lawWith_map, mean_lawWith_serve, ← a, mean_map]
theorem tooled_aside {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (c : Prog (((Q ⊕ R.Extra C) ⊕ R.Tool C) ⊕ Z) (Two (Two (Two A Course.Extra.Val) Tool.Reply) V) α) :
    tooled (trueTools ws ts) (.start _, ()) (aside ν c) = aside ν (Prod.fst <$> c.serve (plus (base ws ts)) (firstTools R C)) := by
  rw [tooled_eq, serve_aside, aside_map]
omit [Fintype F.R.Slot] [Fintype F.R.R₁] in
theorem mean_or (o : Ora Y) (key : Key) (won : Prop) (B : Book p) (y) :
    mean (fixed (V := fun _ => Out) o.H (forged key B y)) (fun a => ind (a ∨ won)) = final o key won B y := by
  unfold final
  split_ifs with h
  · simp only [h, or_true, ind_pos, mean_const]
  · simp only [h, or_false]; exact mean_ind_true _
end Flat

end RobustTables.Chain.Onto
