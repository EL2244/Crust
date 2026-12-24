import RobustTables.Proof.Joined.Whole.Plan
import RobustTables.Proof.Both.Tables

/-! # Pair keys are drawn first, and pads lie in cells -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open MoulinCores.Wire.Locks (Reads)
open RobustTables.Sworn.Cells (Place fixed_every)
open RobustTables.Both.Cells (lazy_first)
namespace Cells

/-! ## Cells -/
variable (E J) in
abbrev Kind := Oracle E J ⊕ Label p
abbrev Kind.Val : Kind E J → Type := Two Oracle.Val fun l => l.Msg F.R
variable (E J) in
abbrev Cell := Kind E J × Place p
abbrev Cell.Val (c : Cell E J) : Type := Kind.Val c.1
variable (E J) in
abbrev OnCells := Prog (Cell E J) Cell.Val
/-- The places of the two tables of pads among all oracles. -/
abbrev atPads (l : Label p) : Oracle E J := .inl (.inl (.inr (.inl (.inl (.inl (.inr (.pads l)))))))
abbrev atKnown (l : Label p) : Oracle E J := .inl (.inl (.inr (.inl (.inl (.inr (.inl (.known l)))))))
def kindLaw (ν : Shares → PMF Pair) : (k : Kind E J) → PMF k.Val
  | .inl z => laws E J ν z
  | .inr (.commit _) | .inr (.list _) | .inr (.step _) => unif _
def drawnCells {α : Type} (ν : Shares → PMF Pair) (c : OnCells E J α) : PMF α := lazy (fun c : Cell E J => kindLaw ν c.1) c fun _ => none
def old (z : Oracle E J) : OnCells E J (Oracle.Val z) := call (R := Cell.Val) (.inl z, none)
def cell (l : Label p) (e : Sym2 p.Party) (b : Bool) : OnCells E J (l.Msg F.R) := call (R := Cell.Val) (.inr l, some (e, b))
/-- The oracles of the real game under the pair keys t. -/
def realReader (t : PairKeys Y.firm) : (z : Oracle E J) → OnCells E J (Oracle.Val z)
  | .inr (.inl (.pad l e k)) => if k = t e then cell l e false else old (.inr (.inl (.pad l e k)))
  | z => old z
/-- One cell for each pair. -/
def row (l : Label p) (b : Sym2 p.Party → Bool) : OnCells E J (Sym2 p.Party → l.Msg F.R) := Ahead.every fun e => cell l e (b e)
/-- The oracles of the simulation. -/
def simReader : (z : Oracle E J) → OnCells E J (Oracle.Val z)
  | .inl (.inl (.inr (.inl (.inl (.inl (.inr (.pads l))))))) => row l fun e => decide (Meets C e)
  | .inl (.inl (.inr (.inl (.inl (.inr (.inl (.known l))))))) => row l fun e => decide (¬ Meets C e)
  | z => old z
theorem old_law (ν : Shares → PMF Pair) (z : Oracle E J) : drawnCells ν (old z) = laws E J ν z :=
  (lazy_ask_none _ (T := fun _ => none) rfl).trans (PMF.bind_pure _)
theorem cell_law (ν : Shares → PMF Pair) (l : Label p) (e b) : drawnCells (E := E) (J := J) ν (cell l e b) = kindLaw (E := E) (J := J) ν (.inr l) :=
  (lazy_ask_none _ (T := fun _ => none) rfl).trans (PMF.bind_pure _)
theorem real_cases (t : PairKeys Y.firm) (z : Oracle E J) : realReader t z = old z ∨
    ∃ l e, ∃ h : z = .inr (.inl (.pad l e (t e))), realReader t z = h ▸ cell l e false := by
  rcases z with z | (_ | _ | _ | _ | ⟨l, e, k⟩) | _
  on_goal 6 =>
    by_cases c : k = t e
    · subst c; exact .inr ⟨l, e, rfl, if_pos rfl⟩
    · exact .inl (if_neg c)
  all_goals exact .inl rfl
theorem real_expand {α : Type} (ν : Shares → PMF Pair) (t : PairKeys Y.firm) (D : Code E J α) : drawnCells ν (D.via (realReader t)) = drawn ν D := by
  refine Ahead.expand _ _ _ _ _ _ _ (realReader t) (fun z c => c = (.inl z, none) ∨ ∃ l e, z = .inr (.inl (.pad l e (t e))) ∧ c = (.inr l, some (e, false))) D
    ?_ (fun z => ?_) (fun z => ?_) fun z => ?_
  · rintro z z' c (rfl | ⟨l, e, rfl, rfl⟩) (h | ⟨l', e', rfl, h⟩) <;> cases h <;> rfl
  all_goals rcases real_cases t z with h | ⟨l, e, rfl, h⟩ <;> rw [h]
  · exact ⟨.inl rfl, fun _ => trivial⟩
  · exact ⟨.inr ⟨l, e, rfl, rfl⟩, fun _ => trivial⟩
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact old_law ν z
  · exact (cell_law ν l e false).trans (by cases l <;> rfl)
theorem sim_cases (z : Oracle E J) : simReader z = old z ∨ (∃ l, z = atPads l) ∨ ∃ l, z = atKnown l := by
  rcases z with ((_ | ((((_ | _ | l | _ | _) | (_ | _ | _ | l) | _) | _) | _)) | _) | _
  on_goal 4 => exact .inr (.inl ⟨l, rfl⟩)
  on_goal 9 => exact .inr (.inr ⟨l, rfl⟩)
  all_goals exact .inl rfl
theorem every_law (ν : Shares → PMF Pair) (l : Label p) (b : Sym2 p.Party → Bool) :
    drawnCells (E := E) (J := J) ν (row l b) = Table.law (.pads l) := by
  have inj : Injective fun e : Sym2 p.Party => (some (e, b e) : Place p) := fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1
  cases l <;> exact Ahead.Flattening.lazy_every (μ := kindLaw (E := E) (J := J) ν) (.inr _) rfl _ inj
theorem row_reads {A : Cell E J → Prop} (l : Label p) (b : Sym2 p.Party → Bool) (h : ∀ e, A (.inr l, some (e, b e))) : Reads A (row l b) :=
  Ahead.Flattening.reads_every (f := fun e => cell l e (b e)) fun e => ⟨h e, fun _ => trivial⟩
theorem row_plain (l : Label p) (b : Sym2 p.Party → Bool) : NoDraw (row (E := E) (J := J) l b) :=
  Ahead.Flattening.noDraw_every (f := fun e => cell l e (b e)) fun _ _ => trivial
theorem sim_expand {α : Type} (ν : Shares → PMF Pair) (D : Code E J α) : drawnCells ν (D.via simReader) = drawn ν D := by
  refine Ahead.expand _ _ _ _ _ _ _ simReader (fun z c => c = (.inl z, none) ∨ ∃ l e, z = atPads l ∧ c = (.inr l, some (e, decide (Meets C e))) ∨
    z = atKnown l ∧ c = (.inr l, some (e, decide (¬ Meets C e)))) D ?_ (fun z => ?_) (fun z => ?_) fun z => ?_
  · rintro z z' c (rfl | ⟨l, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) (h | ⟨l', e', ⟨rfl, h⟩ | ⟨rfl, h⟩⟩) <;>
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq, and_false, and_true] at h
    · exact h
    · rw [h.1]
    · obtain ⟨-, rfl, h⟩ := h; simp at h
    · obtain ⟨-, rfl, h⟩ := h; simp at h
    · rw [h.1]
  all_goals rcases sim_cases z with h | ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [h]; exact ⟨.inl rfl, fun _ => trivial⟩
  · exact row_reads l _ fun e => .inr ⟨l, e, .inl ⟨rfl, rfl⟩⟩
  · exact row_reads l _ fun e => .inr ⟨l, e, .inr ⟨rfl, rfl⟩⟩
  · rw [h]; exact fun _ => trivial
  · exact row_plain l fun e => decide (Meets C e)
  · exact row_plain l fun e => decide (¬ Meets C e)
  · rw [h]; exact old_law ν z
  · exact every_law ν l fun e => decide (Meets C e)
  · refine (every_law ν l fun e => decide (¬ Meets C e)).trans ?_
    cases l <;> rfl

/-! ## Fixed cells -/
variable (κ : (c : Cell E J) → c.Val) (t : PairKeys Y.firm)
def realFns : Fns E J
  | .inr (.inr _) => t
  | .inr (.inl (.pad l e k)) => if k = t e then κ (.inr l, some (e, false)) else κ (.inl (.inr (.inl (.pad l e k))), none)
  | z => κ (.inl z, none)
def simFns : Fns E J
  | .inr (.inr _) => t
  | .inl (.inl (.inr (.inl (.inl (.inl (.inr (.pads l))))))) => fun e => κ (.inr l, some (e, decide (Meets C e)))
  | .inl (.inl (.inr (.inl (.inl (.inr (.inl (.known l))))))) => fun e => κ (.inr l, some (e, decide (¬ Meets C e)))
  | z => κ (.inl z, none)
theorem fixed_row (l : Label p) (b : Sym2 p.Party → Bool) : fixed κ (row l b >>= pure) = .pure fun e => κ (.inr l, some (e, b e)) := by
  rw [bind_pure]
  exact fixed_every κ (f := fun e => cell l e (b e)) fun _ => rfl
theorem fixed_real {α : Type} (D : Code E J α) : fixed κ ((D.via (plant t)).via (realReader t)) = fixed (realFns κ t) D := by
  rw [via_via]
  refine fixed_via _ _ _ (fun z => ?_) D
  rcases z with z | (_ | _ | _ | _ | ⟨l, e, k⟩) | _
  on_goal 6 =>
    show fixed κ (realReader t (.inr (.inl (.pad l e k))) >>= pure) = _
    simp only [bind_pure, realReader, realFns]
    split_ifs <;> rfl
  all_goals rfl
theorem fixed_feigned {α : Type} (D : Code E J α) : fixed κ ((D.via (plant t)).via simReader) = fixed (simFns κ t) D := by
  rw [via_via]
  refine fixed_via _ _ _ (fun z => ?_) D
  rcases z with ((_ | ((((_ | _ | l | _ | _) | (_ | _ | _ | l) | _) | _) | _)) | _) | _ | _
  on_goal 4 => exact fixed_row κ l fun e => decide (Meets C e)
  on_goal 9 => exact fixed_row κ l fun e => decide (¬ Meets C e)
  all_goals rfl
theorem linked : Linked (realFns κ t) (simFns κ t) := by
  refine ⟨rfl, fun z h => ?_, rfl, rfl, rfl, fun z h => ?_, fun l e k => ?_⟩
  · rcases z with ((_ | _ | l | _ | _) | (_ | _ | _ | l) | _) | _
    on_goal 3 => exact (h ⟨l, .inl rfl⟩).elim
    on_goal 8 => exact (h ⟨l, .inr rfl⟩).elim
    all_goals rfl
  · cases z with
    | pad l e k => exact (h l e k rfl).elim
    | _ => rfl
  · refine if_congr Iff.rfl ?_ rfl
    show _ = if Meets C e then κ (.inr l, some (e, decide (¬ Meets C e))) else κ (.inr l, some (e, decide (Meets C e)))
    split_ifs with h
    · rw [decide_eq_false (not_not.2 h)]
    · rw [decide_eq_false h]
instance (c : Cell E J) : Countable c.Val := by
  obtain ⟨((((((_ | _ | _ | _) | _) | ((((_ | (⟨_ | _⟩ | ⟨_ | _ | _⟩ | _ | _)) | z) | (_ | _ | _ | _ | _) | _) | _)) | (_ | _) | _) |
    (_ | _ | _ | _ | ⟨_ | _ | _⟩) | _) | (_ | _ | _)), _⟩ := c
  all_goals infer_instance
end Cells
open Cells

theorem early_eq (ν : Shares → PMF Pair) {α : Type} (D : Code E J α) : drawn ν D = (unif (PairKeys Y.firm)).bind fun t => drawn ν (D.via (plant t)) := by
  refine lazy_first (laws E J ν) (.inr (.inr ())) plant (fun _ => rfl) (fun t z h => ?_) D
  rcases z with z | z | ⟨⟩
  exacts [rfl, rfl, (h rfl).elim]
theorem early : Early := fun _ _ _ _ _ _ _ _ _ _ _ _ ν _ D => early_eq ν D
theorem tables : Tables := fun p F Y C C' E J _ _ Z ε _ ν α β D D' φ φ' h => by
  rw [early_eq ν D, mean_bind]
  refine mean_mono _ fun t _ => ?_
  rw [← real_expand ν t, ← sim_expand]
  refine After.lazy_le _ _ _ _ _ fun κ => ?_
  rw [fixed_real, fixed_feigned]
  exact h _ _ (linked κ t)

end RobustTables.Whole.Knit.Hop
