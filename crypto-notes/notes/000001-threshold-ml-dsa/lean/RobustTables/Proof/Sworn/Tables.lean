import RobustTables.Proof.Sworn.Plan
import RobustTables.Proof.Ahead.Flat
import RobustTables.Proof.After.Tables

/-! # Pair keys are drawn first, and pads lie in cells

The pad under the true key of a pair has a cell of its own. The real game reads it as a value of the oracle for pads, and the game below reads it as an entry of
its tables of pads. -/
noncomputable section
namespace RobustTables.Sworn
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open MoulinCores.Wire.Locks (Reads)
namespace Cells

section Plant
variable {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z₀ : Z)
/-- A drawn value may stand in the code. -/
theorem lazy_plant (t : V z₀) (e : (z : Z) → Prog Z V (V z)) (h₀ : e z₀ = pure t) (h : ∀ z, z ≠ z₀ → e z = call z) (D : Prog Z V α) (T T' : Tab V)
    (a : T z₀ = some t) (b : ∀ z, z ≠ z₀ → T z = T' z) : lazy ν D T = lazy ν (D.via e) T' := by
  induction D generalizing T T' with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext fun x => ih x T T' a b)
  | ask z k ih =>
    by_cases c : z = z₀
    · subst c
      rw [Prog.via, h₀, lazy, a]
      exact ih t T T' a b
    · rw [Prog.via, h z c]
      show _ = lazy ν (.ask z fun v => (k v).via e) T'
      rw [lazy, lazy, ← b z c]
      cases T z with
      | some v => exact ih v T T' a b
      | none =>
        refine congrArg (ν z).bind (funext fun v => ih v _ _ ((update_of_ne (Ne.symm c) ..).trans a) fun y hy => ?_)
        by_cases d : y = z
        · subst d; rw [update_self, update_self]
        · rw [update_of_ne d, update_of_ne d, b y hy]
theorem lazy_early (D : Prog Z V α) : lazy ν D (fun _ => none) = (ν z₀).bind fun v => lazy ν D (update (fun _ => none) z₀ (some v)) := by
  refine ext_mean fun φ => ?_
  simp only [lazy_eq_lawWith, mean_map, mean_bind]
  exact ro_early ν z₀ D _ rfl fun _ _ _ => rfl
end Plant

/-! ## Cells -/
variable (Y C) in
abbrev Kind := Y.Oracle C ⊕ Label p
abbrev Kind.Val : Kind Y C → Type := Two Oracle.Val fun l => l.Msg X.R
abbrev Place (p : Profile) := Option (Sym2 p.Party × Bool)
variable (Y C) in
abbrev Cell := Kind Y C × Place p
abbrev Cell.Val (c : Cell Y C) : Type := Kind.Val c.1
variable (Y C) in
abbrev OnCells := Prog (Cell Y C) Cell.Val
def kindLaw (ν : Laws) : (k : Kind Y C) → PMF k.Val
  | .inl z => laws Y C ν z
  | .inr (.commit _) | .inr (.list _) | .inr (.step _) => unif _
def drawnCells {α : Type} (ν : Laws) (c : OnCells Y C α) : PMF α := lazy (fun c : Cell Y C => kindLaw ν c.1) c fun _ => none
def old (z : Y.Oracle C) : OnCells Y C (Oracle.Val z) := call (R := Cell.Val) (.inl z, none)
def cell (l : Label p) (e : Sym2 p.Party) (b : Bool) : OnCells Y C (l.Msg X.R) := call (R := Cell.Val) (.inr l, some (e, b))
/-- The oracles of the real game under the pair keys `t`. -/
def realReader (t : PairKeys X) : (z : Y.Oracle C) → OnCells Y C (Oracle.Val z)
  | .inr (.inl (.pad l e k)) => if k = t e then cell l e false else old (.inr (.inl (.pad l e k)))
  | z => old z
/-- One cell for each pair. -/
def row (l : Label p) (b : Sym2 p.Party → Bool) : OnCells Y C (Sym2 p.Party → l.Msg X.R) := Ahead.every fun e => cell l e (b e)
/-- The oracles of the simulation. -/
def simReader : (z : Y.Oracle C) → OnCells Y C (Oracle.Val z)
  | .inl (.inl (.inl (.inr (.pads l)))) => row l fun e => decide (Meets C e)
  | .inl (.inl (.inr (.inl (.known l)))) => row l fun e => decide (¬ Meets C e)
  | z => old z
theorem old_law (ν : Laws) (z : Y.Oracle C) : drawnCells ν (old z) = laws Y C ν z :=
  (lazy_ask_none _ (T := fun _ => none) rfl).trans (PMF.bind_pure _)
theorem cell_law (ν : Laws) (l : Label p) (e b) : drawnCells (Y := Y) (C := C) ν (cell l e b) = kindLaw (Y := Y) (C := C) ν (.inr l) :=
  (lazy_ask_none _ (T := fun _ => none) rfl).trans (PMF.bind_pure _)
theorem real_cases (t : PairKeys X) (z : Y.Oracle C) : realReader t z = old z ∨
    ∃ l e, ∃ h : z = .inr (.inl (.pad l e (t e))), realReader t z = h ▸ cell l e false := by
  rcases z with z | (_ | _ | _ | _ | ⟨l, e, k⟩) | _
  on_goal 6 =>
    by_cases c : k = t e
    · subst c; exact .inr ⟨l, e, rfl, if_pos rfl⟩
    · exact .inl (if_neg c)
  all_goals exact .inl rfl
theorem real_expand {α : Type} (ν : Laws) (t : PairKeys X) (D : Y.Code C α) : drawnCells ν (D.via (realReader t)) = drawn ν D := by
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
theorem sim_cases (z : Y.Oracle C) : simReader z = old z ∨ (∃ l, z = .inl (.inl (.inl (.inr (.pads l))))) ∨ ∃ l, z = .inl (.inl (.inr (.inl (.known l)))) := by
  rcases z with (((_ | _ | l | _ | _) | (_ | _ | _ | l) | _) | _) | _
  on_goal 3 => exact .inr (.inl ⟨l, rfl⟩)
  on_goal 8 => exact .inr (.inr ⟨l, rfl⟩)
  all_goals exact .inl rfl
theorem every_law (ν : Laws) (l : Label p) (b : Sym2 p.Party → Bool) :
    drawnCells (Y := Y) (C := C) ν (row l b) = Table.law (.pads l) := by
  have inj : Injective fun e : Sym2 p.Party => (some (e, b e) : Place p) := fun _ _ h => (Prod.mk.inj (Option.some.inj h)).1
  cases l <;> exact Ahead.Flattening.lazy_every (μ := kindLaw (Y := Y) (C := C) ν) (.inr _) rfl _ inj
theorem row_reads {A : Cell Y C → Prop} (l : Label p) (b : Sym2 p.Party → Bool) (h : ∀ e, A (.inr l, some (e, b e))) : Reads A (row l b) :=
  Ahead.Flattening.reads_every (f := fun e => cell l e (b e)) fun e => ⟨h e, fun _ => trivial⟩
theorem row_plain (l : Label p) (b : Sym2 p.Party → Bool) : NoDraw (row (Y := Y) (C := C) l b) :=
  Ahead.Flattening.noDraw_every (f := fun e => cell l e (b e)) fun _ _ => trivial
theorem sim_expand {α : Type} (ν : Laws) (D : Y.Code C α) : drawnCells ν (D.via simReader) = drawn ν D := by
  refine Ahead.expand _ _ _ _ _ _ _ simReader (fun z c => c = (.inl z, none) ∨ ∃ l e, z = .inl (.inl (.inl (.inr (.pads l)))) ∧ c = (.inr l, some (e, decide (Meets C e))) ∨
    z = .inl (.inl (.inr (.inl (.known l)))) ∧ c = (.inr l, some (e, decide (¬ Meets C e)))) D ?_ (fun z => ?_) (fun z => ?_) fun z => ?_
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
variable (κ : (c : Cell Y C) → c.Val) (t : PairKeys X)
def realFns : Fns Y C
  | .inr (.inr _) => t
  | .inr (.inl (.pad l e k)) => if k = t e then κ (.inr l, some (e, false)) else κ (.inl (.inr (.inl (.pad l e k))), none)
  | z => κ (.inl z, none)
def simFns : Fns Y C
  | .inr (.inr _) => t
  | .inl (.inl (.inl (.inr (.pads l)))) => fun e => κ (.inr l, some (e, decide (Meets C e)))
  | .inl (.inl (.inr (.inl (.known l)))) => fun e => κ (.inr l, some (e, decide (¬ Meets C e)))
  | z => κ (.inl z, none)
theorem fixed_every {Z O β : Type} {V : Z → Type} (g : (z : Z) → V z) [Fintype O] {f : O → Prog Z V β} {v : O → β} (h : ∀ o, fixed g (f o) = .pure (v o)) :
    fixed g (Ahead.every f) = .pure v := by
  rw [Ahead.every, fixed_map, Pairs.fixed_each fun i => h _, PMF.pure_map]
  exact congrArg PMF.pure (funext fun o => by simp)
theorem fixed_row (l : Label p) (b : Sym2 p.Party → Bool) : fixed κ (row l b >>= pure) = .pure fun e => κ (.inr l, some (e, b e)) := by
  rw [bind_pure]
  exact fixed_every κ (f := fun e => cell l e (b e)) fun _ => rfl
theorem fixed_real {α : Type} (D : Y.Code C α) : fixed κ ((D.via (plant t)).via (realReader t)) = fixed (realFns κ t) D := by
  rw [via_via]
  refine fixed_via _ _ _ (fun z => ?_) D
  rcases z with z | (_ | _ | _ | _ | ⟨l, e, k⟩) | _
  on_goal 6 =>
    show fixed κ (realReader t (.inr (.inl (.pad l e k))) >>= pure) = _
    simp only [bind_pure, realReader, realFns]
    split_ifs <;> rfl
  all_goals rfl
theorem fixed_feigned {α : Type} (D : Y.Code C α) : fixed κ ((D.via (plant t)).via simReader) = fixed (simFns κ t) D := by
  rw [via_via]
  refine fixed_via _ _ _ (fun z => ?_) D
  rcases z with (((_ | _ | l | _ | _) | (_ | _ | _ | l) | _) | _) | _ | _
  on_goal 3 => exact fixed_row κ l fun e => decide (Meets C e)
  on_goal 8 => exact fixed_row κ l fun e => decide (¬ Meets C e)
  all_goals rfl
theorem linked : Linked (realFns κ t) (simFns κ t) := by
  refine ⟨fun z h => ?_, rfl, fun z h => ?_, fun l e k => ?_⟩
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
instance (l : Label p) : Countable (l.Msg X.R) := by cases l <;> infer_instance
instance (c : Cell Y C) : Countable c.Val := by
  obtain ⟨(((((_ | z) | z) | (_ | _ | _ | _ | _) | _) | (_ | _ | _ | _ | _) | _) | l), _⟩ := c
  all_goals infer_instance
end Cells
open Cells

theorem early : Early := fun p X Y C ν α D => by
  rw [drawn, lazy_early _ (.inr (.inr ()))]
  refine congrArg _ (funext fun t => lazy_plant _ (.inr (.inr ())) t (plant t) rfl (fun z h => ?_) D _ _ (update_self ..) fun z h => update_of_ne h ..)
  rcases z with z | z | ⟨⟩
  exacts [rfl, rfl, (h rfl).elim]
theorem tables : Tables := fun p X Y C ν α β D D' φ φ' h => by
  rw [early p X Y C ν α D, mean_bind]
  refine mean_mono _ fun t _ => ?_
  rw [← real_expand ν t, ← sim_expand]
  refine After.lazy_le _ _ _ _ _ fun κ => ?_
  rw [fixed_real, fixed_feigned]
  exact h _ _ (linked κ t)

end RobustTables.Sworn
