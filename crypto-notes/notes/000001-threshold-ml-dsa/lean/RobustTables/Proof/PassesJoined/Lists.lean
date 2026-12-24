import RobustTables.Proof.PassesJoined.Orders
import RobustTools.Proof.Commits

/-! # An honest preparer takes the list of the clerk -/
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
open RobustTools (Committing)
open RobustTools.Proof (Commit.test_yes Commit.fixed_seq Commit.fixed_leaves Commit.put_seat)
set_option linter.unusedSectionVars false
namespace Listing'
variable {U : Sets p.Party p.f} {w : Hid J C}
/-- The test of a list under its own root is the test of its sum. -/
theorem fixed_fits (h : (J.R.tallying C).commits.Hash → J.R.Dg) (κ : J.R.Dg) (S : Finset p.Party) (g : J.R.Dg) (E : p.Party → J.R.Shown C) :
    fixed h (Committing.fits (S := (J.R.tallying C).commits) κ ⟨S, univ, g⟩ (h (.root κ fun l => if l ∈ S then some (h (.commit κ l (E l).1 (E l).2)) else none)) E) =
      .pure (∑ l ∈ S, (E l).1 () = 0) := by
  show fixed h (Committing.leaves κ E _ >>= _) = _
  rw [Commit.fixed_seq, Commit.fixed_leaves, PMF.pure_bind]
  simp only [Finset.mem_toList]
  exact congrArg PMF.pure (propext ⟨fun e => e.2 () (mem_univ _), fun e => ⟨rfl, fun _ _ => e⟩⟩)
theorem turned_list {c : Links J C} {s : J.Inside C} {j n} {v : J.R.Sight} {E : p.Party → J.R.Shown C} {G x} (ground : G ∈ groundOf s n) (ready : s.1.1.1.stage j n = .ready)
    (runs : s.1.2.1.runs j n = some (v, .committed)) (seat : s.2.1.seat v.last j = some x)
    (root : x.root = some (c (.inr (.root v.last fun l => if l ∈ X.crew n then some (c (.inr (.commit v.last l (E l).1 (E l).2))) else none)))) (fresh : ¬ x.listed ∧ ¬ x.gone)
    (own : E j = (x.m, x.salt)) (frame : x.frame = ⟨X.crew n, univ, v.name⟩) : let t := ∑ l ∈ X.crew n, (E l).1 () = 0
    turned U w c s (.list j n E) = .pure ((some t, s.1.2.1.put j n v .over, if t then some (j, n, v) else none), s.2.1.put v.last j { x with listed := True }, ()) := by
  intro t
  obtain ⟨k, hk, hG⟩ := Option.bind_eq_some_iff.1 ground
  obtain ⟨o, ho, -⟩ := Option.map_eq_some_iff.1 hG
  rw [turned, stepping, fixed_via c _ (fun | .inl z => z.elim | .inr z => c z) (by rintro (z | z); exacts [z.elim, rfl])]
  simp only [Course.running, Course.onBatch, hk, ho, if_pos ready, runs]
  rw [serve_map, Course.tool, RobustTables.own, fixed_map]
  erw [serve_call]
  simp only [Course.trueTools]
  rw [fixed_via _ _ (fun z => c (.inr z)) (fun _ => rfl)]
  simp only [Tallying.steps]
  rw [fixed_map, Commit.test_yes seat root fresh, fixed_map, ← own, @update_eq_self _ _ (_) j E, frame, fixed_fits (fun z => c (.inr z))]
  simp only [PMF.pure_map, false_implies, and_true, reduceCtorEq, if_false, Option.some.injEq, eq_iff_iff, iff_true]
  rfl
end Listing'
open Listing'

theorem lists_of (onTurn : OnTurn) : Lists := fun p X J _ _ _ C U w Q ε key g fine ok n K y j D u u' r up hj ready runs first fresh ⟨x, seat, root, a, b, own, frame⟩ h => by
  obtain ⟨-, -, -, -, -, v, hv, -, e, -, records⟩ := onTurn p X J C U w Q ε key g fine ok u u' _ r up h
  obtain ⟨G, ground, -⟩ := up.runs.seats j n _ runs
  have : v.1 ∈ (turned U w (mid g).links u.inside (.list j n y.list)).support := by
    rw [← trailed_fst U w u.low]; exact (PMF.mem_support_map_iff ..).2 ⟨v, hv, rfl⟩
  rw [turned_list ground ready runs seat root ⟨a, b⟩ own frame, PMF.mem_support_pure_iff] at this
  rw [this] at e
  have track : u'.track = u.track.put j n y.view .over := by
    rw [Sim.track, show u'.up.2.2.2.2.1 = _ from e]; dsimp only; split_ifs <;> rfl
  have state : u'.state = if ∑ l ∈ X.crew n, (y.list l).1 () = 0 then (u.state.1.note ∅ (.pass j n K), u.state.2) else u.state := by
    rw [Sim.state, show u'.up.2.2.2.2.1 = _ from e, ← first]; dsimp only; split_ifs <;> rfl
  refine ⟨fun m hm => ?_, records, fun l hl => ⟨?_, ?_⟩, state⟩
  · have ne : m ≠ n := fun c => hm (c ▸ Set.mem_insert _ _)
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := fresh m hm
    rw [track, state]
    refine ⟨?_, ?_, a₃, a₄, fun l => ?_⟩
    · split_ifs
      · simp only [Front.note]; split_ifs <;> exact a₁
      · exact a₁
    · split_ifs
      · simp only [Front.note]; split_ifs
        exacts [(update_of_ne ne ..).trans a₂, a₂]
      · exact a₂
    · show update u.track.runs j _ l m = none
      by_cases c : l = j
      · rw [c, update_self, update_of_ne ne]; exact a₅ j
      · rw [update_of_ne c]; exact a₅ l
  · rw [track]; exact congrFun (update_of_ne hl ..) n
  · rw [Sim.seats, show u'.up.2.2.2.2.1 = _ from e]
    show update u.seats.1.seat y.view.last _ y.view.last l = _
    rw [update_self]; convert update_of_ne hl _ _

end RobustTables.Passes.Onward
