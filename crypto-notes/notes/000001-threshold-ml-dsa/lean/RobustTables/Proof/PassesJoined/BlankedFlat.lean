import RobustTables.Proof.PassesJoined.BlankedHop
import RobustTables.Proof.Joined.Game.Feigned

/-! # The run on blank values as code over all oracles -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Blanking
open RobustTables.Ahead.Nesting (pass aside_serve aside_map)
open RobustTables.Sworn.Flat (lazy_aside aside_seq)
set_option linter.unusedSectionVars false
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) {α : Type}

/-- Code of a run makes no call beside those of its oracles and tools. -/
def embed {Z : Type} {A : Z → Type} : (x : (Empty ⊕ J.R.Extra C) ⊕ J.R.Tool C) →
    J.R.Over C Z A (Two (Two (fun _ : Empty => Unit) Course.Extra.Val) Course.Tool.Reply x)
  | .inl (.inl z) => z.elim | .inl (.inr z) => Course.extra z | .inr x => Course.tool x
theorem running_via {Z : Type} {A : Z → Type} (F v T) (x : J.R.Turn C) :
    (Course.running (Q := Empty) (A := fun _ => Unit) U F v T x).via embed = Course.running (Q := Z) (A := A) U F v T x := by
  have e (z : J.R.Extra C) : (Course.extra (Q := Empty) (A := fun _ => Unit) z).via (embed (Z := Z) (A := A)) = Course.extra z := rfl
  have t (z : J.R.Tool C) : (Course.tool (Q := Empty) (A := fun _ => Unit) z).via (embed (Z := Z) (A := A)) = Course.tool z := rfl
  cases x with
  | ask z => simp only [Course.running]; split <;> rfl
  | fix k => rfl
  | offer b o => simp only [Course.running]; split <;> rfl
  | start j b x =>
    simp only [Course.running, Course.onBatch]
    split
    · split_ifs <;> rfl
    · rfl
  | reply j b y =>
    simp only [Course.running, Course.onBatch]
    split
    · split_ifs
      · split
        · split_ifs
          · rw [via_bind, e]
            refine congrArg (_ >>= ·) (funext fun a => ?_)
            split_ifs <;> rfl
          · rfl
        · rfl
      · rfl
    · rfl
  | root j b ρ =>
    simp only [Course.running, Course.onBatch]
    split
    · split_ifs
      · split <;> rfl
      · rfl
    · rfl
  | list j b E =>
    simp only [Course.running, Course.onBatch]
    split
    · split_ifs
      · split <;> rfl
      · rfl
    · rfl
theorem stepping_via (F e T S) (x : J.R.Turn C) : (stepping U w F e T S x).via (own (V := Course.Extra.Val)) =
    (Course.running (Q := Course.Oracle X) (A := Course.Oracle.Val) U F (blanked e) T x).serve (Knitting.tools w) S := by
  rw [← running_via, serve_via, stepping, via_via, via_serve]
  congr 1
  funext z s
  rcases z with (z | z) | z | z
  · exact z.elim
  · rfl
  · rfl
  · show _ = Course.trueTools w.1 w.2 (.inr z) s >>= fun r => pure (r.1, r.2)
    simp only [Course.trueTools, via_via, Prod.mk.eta, bind_pure]
    rfl
theorem untrailed (c : Prog (J.R.Extra C) Course.Extra.Val α) (T : Trail J) : Prod.fst <$> c.serve trailing T = c := by
  induction c using Prog.induction_do generalizing T with
  | hp a => rfl
  | hs γ l k ih => simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x k ih =>
    rw [serve_seq, serve_call, _root_.map_bind]
    simp only [ih]
    rcases x with z | z <;> simp only [trailing, bind_map_left]
/-- One call of the game on blank values, with no record. -/
def bareBelow (x : J.R.Calls C) (s : J.Inside C) : J.R.Below C (Course.Oracle X) Course.Oracle.Val (x.Reply × J.Inside C) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (blankHost U Q key x s.1).serve (Knitting.tools w) s.2
theorem below_bare (x : J.R.Calls C) (s : Low J C) : (fun r => (r.1, r.2.1)) <$> below U w Q key x s = bareBelow U w Q key x s.1 := by
  obtain ⟨⟨⟨s, T, br⟩, S⟩, L⟩ := s
  rcases x with z | x | x
  · rfl
  · have e : Course.shownMoved J.R (fun x s => (lift (lift (Firm.move C U.1 Q key x s)) : J.R.Over C (Course.Oracle X) Course.Oracle.Val _)) x s =
        lift (lift (Course.shownMoved J.R (Firm.move C U.1 Q key) x s)) := by
      rcases Shown.moved_cases J.R x with ⟨j, b, K, rfl⟩ | ⟨y, f, -, h⟩
      · rfl
      · rw [h, h]; simp only [lift, via_map]
    simp only [below, bareBelow, blankHost]
    rw [e, serve_map, Knitting.serve_lift]
    simp only [Functor.map_map]
  · simp only [below, bareBelow, blankHost]
    rw [serve_seq, ← stepping_via, ← untrailed (stepping U w s.1 (opened s) T S x) L, via_map, untrailed, Functor.map_map, _root_.map_bind, bind_map_left, ← bind_pure_comp]
    refine congrArg (_ >>= ·) (funext ?_)
    rintro ⟨⟨⟨r, T', _ | y⟩, S'⟩, L'⟩ <;> rfl
theorem tooled_eq (c : Prog (J.Inner C) Inner.Val α) : blankOn U Q key (aside Extra.law c) w.1 w.2 =
    aside Course.Extra.law (aside Extra.law ((fun r => (r.1, r.2.1.1)) <$> c.serve (playing U w Q key) (first J C))) := by
  have e := serve_abs (h := playing U w Q key) (h' := pass (V := Extra.Val) (bareBelow U w Q key)) Prod.fst (fun z s => by
    rcases z with x | z
    · show _ = lift _
      rw [← below_bare, playing, lift, lift, via_map]
    · simp only [playing, Ahead.Nesting.pass, Functor.map_map]; rfl) c (first J C)
  have e' : (fun r => (r.1, r.2.1.1)) <$> c.serve (playing U w Q key) (first J C) =
      (fun r => (r.1, r.2.1)) <$> c.serve (pass (V := Extra.Val) (bareBelow U w Q key)) (Knitting.first J C) := by
    rw [show Knitting.first J C = (first J C).1 from rfl, ← e, Functor.map_map]
  rw [e', blankOn, Course.tooled, serve_serve_pair, Functor.map_map, aside_map Extra.law, ← aside_serve]
  congr 3
  funext x s
  unfold bareBelow
  congr 2
  funext z u
  rcases z with z | z <;> rfl
variable (J C) in
/-- The laws of the cells of the holders. -/
def cells (ν : Laws) (z : Course.Oracle X) : PMF (Course.Oracle.Val z) := Knitting.laws J C ν (.inl (.inl z))
theorem lazy_closed (ν : Laws) (c : X.Whole α) : lazy ν.1 (closed ν.2 c) (fun _ => none) = lazy (cells J C ν) c fun _ => none := by
  rw [closed, lazy_aside, lazy_aside, lazy_aside]
  congr 1
  funext z
  rcases z with ((z | z) | z) | z <;> rfl
theorem flat (ν : Laws) (A : J.Player C α) (test : X.Look α) : Knitting.drawn ν (Prod.fst <$> simRun U w Q key A test) =
    lazy (cells J C ν) (do let r ← blankOn U Q key (aside Extra.law (Knitting.core U A)) w.1 w.2; test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2) fun _ => none := by
  rw [tooled_eq, aside_seq, aside_seq, lazy_aside, lazy_aside, Knitting.drawn]
  congr 1
  · funext z
    rcases z with (z | z) | z <;> rfl
  · conv_rhs => rw [← Knitting.Flat.unnoted (Knitting.core U A) []]
    simp only [simRun, serve_map, bind_map_left, _root_.map_bind, Functor.map_map, id_map']
end Blanking

end RobustTables.Passes.Onward
