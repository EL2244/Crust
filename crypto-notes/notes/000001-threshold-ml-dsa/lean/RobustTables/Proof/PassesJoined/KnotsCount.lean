import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Game.Counts

/-! # The number of calls on chains of runs -/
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
open MoulinCores (Costs costs_iff)
open RobustTables.Sworn.Counting (costs_foldlM costs_lift)
open RobustTables.Knitting.Counting (Priced atop costs_port costs_play costs_own costs_deed costs_recorded costs_lowered weighed)
namespace Knotting
variable (U : Sets p.Party p.f) (w : Hid J C)

/-- The steps of a run that may call a chain. -/
def links : J.R.Turn C → ℕ | .ask _ | .start .. | .reply .. => 1 | _ => 0
/-- The same, among the calls of the simulator. -/
def linked : J.Inner C → ℕ | .inl (.inr (.inr x)) => links x | _ => 0
theorem links_le (x : J.R.Turn C) : links x ≤ 1 := by cases x <;> simp [links]
theorem priced (B : J.Board) : Priced (falsePorts (J := J) (C := C) B) linked 1 0 0 0 1 where
  early z := costs_play _ (Nat.zero_le _)
  late z := costs_play _ (Nat.zero_le _)
  extra z := by
    cases z with
    | pad l y k => exact (costs_own (n := 0) _ le_rfl).bind (fun _ => Costs.ite (costs_play _ (Nat.zero_le 1)).map (costs_own _ (Nat.zero_le 1))) (zero_add _).le
    | _ => exact costs_own _ (Nat.zero_le _)
  keys := costs_own _ le_rfl
  name j y := costs_own _ le_rfl
  sketch j y := costs_own _ le_rfl
  summary z := costs_own _ le_rfl
  world src runs side := (costs_own (n := 0) _ le_rfl).bind (fun _ => (costs_foldlM (fun _ y => (costs_play (n := 0) _ le_rfl).map) _ _).map) (zero_add _).le
  told j y := by
    cases y with
    | inl y => exact costs_play _ le_rfl
    | inr y => exact costs_play _ le_rfl
  holds j n l := costs_play _ le_rfl
  chain z := costs_play _ le_rfl
/-- A try calls a chain once at most, and another move twice. -/
theorem costs_core {α : Type} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) : Costs linked (Knitting.core U A) (h' + 2 * m) := by
  refine (Costs.sample _ 0).bind (fun k => Costs.bind (a := 1 * h' + 2 * m) (b := 0) (costs_lowered (fun r g y => costs_own _ le_rfl) (Costs.serve ?_ (weighed hA 1 2) _) _ _)
    (fun _ => trivial) le_rfl) (by omega)
  have rest (x : J.Deed C) (s : J.Board × Set Item × Prop) (O) : Costs (atop J C linked 0) ((fun r => (r.1, s, r.2)) <$> deed U (falsePorts s.1) s.1 O True x)
      (if x.Tries then 1 else 2) := ((costs_deed (priced s.1) U s.1 O 0 True x).le (by split_ifs <;> omega)).map
  rintro (z | x) ⟨s, O⟩
  · exact (costs_port (x := call _) ⟨le_rfl, fun _ => trivial⟩).map
  · cases x with
    | move x =>
      refine (costs_port ?_).map
      rcases x with x | x
      · cases x with
        | name y m k => exact (costs_play _ (Nat.zero_le _)).map.map
        | _ => exact Costs.ite trivial (costs_play _ (Nat.zero_le _)).map.map
      · refine (costs_play (.inr x) (links_le x)).map.bind (fun r => (costs_recorded (priced s.1) s.1 x r.1).bind (b := 0) (fun _ => trivial) le_rfl) ?_
        show _ ≤ if Course.Calls.Tries (.inr (.inr x) : J.R.Calls C) then 1 else 2
        split_ifs <;> omega
    | _ => exact rest _ s O

/-- The calls on chains among the oracles of runs. -/
def chained : J.R.Extra C → ℕ | .inl _ => 1 | .inr _ => 0
theorem costs_stepping (F e T S) (x : J.R.Turn C) : Costs chained (stepping U w F e T S x) (links x) := by
  let c : (Empty ⊕ J.R.Extra C) ⊕ J.R.Tool C → ℕ := Sum.elim (Sum.elim (fun _ => 0) chained) fun _ => 0
  refine Costs.via (c := Sum.elim (fun _ => 0) chained) ?_ (Costs.serve (c := c) ?_ ?_ _)
  · rintro (z | z)
    · exact z.elim
    · exact Costs.call le_rfl
  · rintro (z | z | z) s
    · exact (Costs.call le_rfl).map
    · trivial
    · refine Costs.via (c := fun _ => 0) (fun _ => ?_) (Costs.zero ..)
      exact ⟨le_rfl, fun _ => trivial⟩
  have ex (z : J.R.Extra C) : Costs c (Course.extra (Q := Empty) (A := fun _ => Unit) z) 1 := ⟨by cases z <;> simp [c, chained], fun _ => trivial⟩
  have tl (z : J.R.Tool C) : Costs c (Course.tool (Q := Empty) (A := fun _ => Unit) z) 0 := ⟨le_rfl, fun _ => trivial⟩
  have onb {β : Type} (j b) (a : β) (f : J.R.Ground → J.R.Over C Empty (fun _ => Unit) β) (n) (h : ∀ G, Costs c (f G) n) :
      Costs c (Course.onBatch F (blanked e) T j b (pure a) f) n := by
    unfold Course.onBatch
    split
    · exact Costs.ite (h _) trivial
    · trivial
  cases x with
  | ask z =>
    rw [Course.running]
    exact Costs.map (Costs.ite (Costs.pure _ _) (ex z).map)
  | fix k => trivial
  | offer b o => rw [Course.running]; exact Costs.ite (Costs.sample _ _).map (Costs.pure _ _)
  | start j b x =>
    rw [Course.running]
    exact onb _ _ _ _ _ fun G => Costs.ite ((ex _).bind (b := 0) (fun _ => (tl _).bind (b := 0) (fun _ => Costs.pure _ _) le_rfl) le_rfl) (Costs.pure _ _)
  | reply j b y =>
    rw [Course.running]
    refine onb _ _ _ _ _ fun G => ?_
    split
    · exact Costs.ite ((ex _).bind (b := 0) (fun _ => Costs.ite (Costs.pure _ _) (Costs.ite ((tl _).bind (b := 0) (fun _ => Costs.pure _ _) le_rfl)
        ((tl _).bind (b := 0) (fun _ => Costs.pure _ _) le_rfl))) le_rfl) (Costs.pure _ _)
    · trivial
  | root j b ρ =>
    rw [Course.running]
    refine onb _ _ _ _ _ fun G => ?_
    split
    exacts [(tl _).map, trivial]
  | list j b E =>
    rw [Course.running]
    refine onb _ _ _ _ _ fun G => ?_
    split
    exacts [(tl _).map, trivial]
end Knotting

end RobustTables.Passes.Onward
