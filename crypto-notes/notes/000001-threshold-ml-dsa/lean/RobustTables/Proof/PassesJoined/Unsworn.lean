import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Joined.Game

/-! # Accounts, signatures and pair keys go out, for a test that calls oracles -/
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
open RobustTables.Sworn (run_until law_byFun ind_four IsPad)
open RobustTables.Sworn.Unmask (lift_serve beside_mean)
open RobustTables.Sworn.Flat (lazy_aside aside_seq)
set_option linter.unusedSectionVars false
namespace Unswearing
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) {α : Type} (A : J.Player C α) (test : X.Look α)

/-! ## The games as code -/
/-- The real game with logged signatures and simulated accounts. A foul counts as a win. -/
def realRun : J.Code C Prop := do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← lowered extra (A.serve (Knit.host U w.1 w.2 Q key) (Knitting.first J C, fun _ _ => none, {})) .start b
  (fun y => r.1.2.foul ∨ y ∨ r.1.1.2.1.1.2.2) <$> Knit.routed (lift (test r.1.1.1 r.1.1.2.1.1.1.1 r.1.1.2.1.1.1.2.1.toCore r.1.1.2.1.1.1.2.2))
/-- The simulator over the real run, before the test. -/
def before : J.Code C ((α × Note J C) × J.Inside C) := ((Knitting.core U A).serve Knitting.noting []).serve (Knitting.playing U w Q key) (Knitting.first J C)
/-- The same with the test. -/
def midRun : J.Code C (Prop × Note J C) := do
  let r ← before U w Q key A
  (fun y => (y ∨ r.2.1.2.2, r.1.2)) <$> lift (lift (test r.1.1 r.2.1.1.1 r.2.1.1.2.1.toCore r.2.1.1.2.2))
/-- The adversary, all honest code but the steps of accounts, and the test. -/
def caller : J.Over C (J.Oracle C) Oracle.Val Prop := do
  let r ← A.serve (Knit.host U w.1 w.2 Q key) (Knitting.first J C, fun _ _ => none, {})
  port ((· ∨ r.2.1.1.2.2) <$> Knit.routed (lift (test r.1 r.2.1.1.1.1 r.2.1.1.1.2.1.toCore r.2.1.1.1.2.2)))
theorem looked_eq : looked U Q key A test = sample (wordStreams (J.R.words C)) >>= fun w₁ => sample (tallyStreams (J.R.tallying C)) >>= fun w₂ =>
    sample (unif (J.Streams C)) >>= fun k =>
      (caller U (w₁, w₂) Q key A test).via (Groups.real (fun r g e => lift (extra (.inl (.step r g e)))) k.1 k.2) := by
  refine congrArg (sample _ >>= ·) (funext fun w₁ => congrArg (sample _ >>= ·) (funext fun w₂ => congrArg (sample _ >>= ·) (funext fun k => ?_)))
  rw [caller, via_bind]
  refine congrArg (_ >>= ·) (funext fun r => ?_)
  simp only [port, lift, via_map, via_via, via_call, Groups.real]
theorem realRun_eq : realRun U w Q key A test = (fun r => r.2.foul ∨ r.1) <$> (do
    let b ← sample (J.Y.Γ.start p.N); Prod.fst <$> ((caller U w Q key A test).serve (feignedActs extra) .start).serve logged b) := by
  have e {α : Type} (x : J.Code C α) (L : Log J C) (b : Keys J.Y) :
      ((port x : J.Over C _ _ α).serve (feignedActs extra) L).serve logged b = (fun a => ((a, L), b)) <$> x := by
    rw [port, lift_serve (f := call) (fun _ _ => rfl), via_self, serve_map, lift_serve (f := call) (fun _ _ => rfl), via_self, Functor.map_map]
  simp only [realRun, lowered, caller, serve_seq, _root_.map_bind, e, Functor.map_map]
/-- Masks and veils go out. -/
theorem real (ν : Laws) (ok : J.Ok C) : (J.Y.Γ.beside p.N True (J.oracles C ν.1 ν.2)).law (looked U Q key A test) True ≤
    mean (wordStreams (J.R.words C)) fun w₁ => mean (tallyStreams (J.R.tallying C)) fun w₂ => Knitting.drawn ν (realRun U (w₁, w₂) Q key A test) True := by
  rw [looked_eq, Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine mean_mono _ fun w₁ _ => ?_
  rw [Env.law_sample_seq, mean_bind]
  refine mean_mono _ fun w₂ _ => ?_
  have h := joinedAccounts p.Party p.f (J.accounting C) (Knitting.fine_of ok) _ _ (J.Y.Γ.beside p.N True (J.oracles C ν.1 ν.2))
    (fun r g e => lift (extra (.inl (.step r g e)))) _ (caller U (w₁, w₂) Q key A test) (fun a => ind a) fun _ => ind_le_one _
  rw [Env.law_sample_seq]
  refine h.trans (le_of_eq ?_)
  rw [add_zero, beside_mean, Knitting.drawn, ← Env.law_random, ← Knitting.oracles_eq, realRun_eq, Env.law_map, ← mean_ind_true, mean_map]
  refine congrArg _ (funext fun r => ?_)
  by_cases f : r.2.foul <;> simp [f]
/-- One table for all oracles, on fixed streams. -/
theorem fixed_streams (ν : Laws) : Knitting.drawn ν (Prod.fst <$> midRun U w Q key A test) = lazy ν.1 (closed ν.2 (do
    let r ← Course.tooled (Course.trueTools w.1 w.2) (.start _, ()) ((unsworn U A).serve (Course.shownHost U Q key) (({}, {}, {}), {}, False, fun _ => none))
    (· ∨ r.2.2.2.1) <$> test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2)) fun _ => none := by
  have e := Knitting.unpassed_serve U Q key (aside Extra.law (Knitting.core U A)) (({}, {}, {}), {}, False) (D := fun _ => none) fun _ _ => nofun
  rw [← Knitting.unsworn_eq] at e
  have drop : (do
      let r ← Course.tooled (Course.trueTools w.1 w.2) (.start _, ()) ((unsworn U A).serve (Course.shownHost U Q key) (({}, {}, {}), {}, False, fun _ => none))
      (· ∨ r.2.2.2.1) <$> test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2) = (do
      let r ← Course.tooled (Course.trueTools w.1 w.2) (.start _, ()) ((aside Extra.law (Knitting.core U A)).serve (Knitting.plainHost U Q key) (({}, {}, {}), {}, False))
      (· ∨ r.2.2.2) <$> test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2) := by
    rw [← e, Knitting.Flat.tooled_map, bind_map_left]
  rw [drop, Knitting.Flat.tooled_eq, closed, aside_seq, aside_seq, lazy_aside, lazy_aside, lazy_aside, lazy_aside, lazy_aside, Knitting.drawn]
  congr 1
  · funext z
    rcases z with ((((z | z) | z) | z) | z) | z <;> rfl
  · conv_rhs => rw [← Knitting.Flat.unnoted (Knitting.core U A) []]
    simp only [midRun, before, serve_map, bind_map_left, _root_.map_bind, Functor.map_map, lift, via_via, via_call, via_map]
theorem feigned (ν : Laws) : ((wordStreams (J.R.words C)).bind fun w₁ => (tallyStreams (J.R.tallying C)).bind fun w₂ =>
    Knitting.drawn ν (Prod.fst <$> midRun U (w₁, w₂) Q key A test)) = lazy ν.1 (closed ν.2 (ranTest U Q key (unsworn U A) test)) fun _ => none :=
  congrArg (PMF.bind _) (funext fun w₁ => congrArg (PMF.bind _) (funext fun w₂ => fixed_streams U (w₁, w₂) Q key A test ν))

/-! ## The record of calls does not read the test -/
theorem mean_after {Z β γ δ : Type} {V : Z → Type} (μ : (z : Z) → PMF (V z)) (c : Prog Z V β) (d : β → Prog Z V γ) (f : β → γ → δ) (ψ : δ → ℝ≥0∞) (χ : β → ℝ≥0∞)
    (h : ∀ b y, ψ (f b y) = χ b) : mean (lazy μ (c >>= fun b => f b <$> d b) fun _ => none) ψ = mean (lazy μ c fun _ => none) χ := by
  rw [MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, mean_map, mean_map, mean_lawWith_seq]
  refine mean_congr _ fun r _ => ?_
  rw [mean_lawWith_map]
  simp only [h, mean_const]
theorem note_via (ν : Laws) (k : (z : J.Oracle C) → J.Code C (Oracle.Val z)) (ψ : Note J C → ℝ≥0∞) :
    mean (Knitting.drawn ν ((midRun U w Q key A test).via k)) (fun r => ψ r.2) = mean (Knitting.drawn ν ((Knitting.simRun U w Q key A fun _ _ _ => pure False).via k)) fun r => ψ r.2 := by
  simp only [midRun, Knitting.simRun, via_bind, via_map, Knitting.drawn]
  have e (d : (α × Note J C) × J.Inside C → J.Code C Prop) := mean_after (Knitting.laws J C ν) ((before U w Q key A).via k) d (fun a y => (y ∨ a.2.1.2.2, a.1.2))
    (fun r => ψ r.2) (fun r => ψ r.1.2) fun _ _ => rfl
  exact (e _).trans (e _).symm
theorem note_eq (ν : Laws) (ψ : Note J C → ℝ≥0∞) :
    mean (Knitting.drawn ν (midRun U w Q key A test)) (fun r => ψ r.2) = mean (Knitting.drawn ν (Knitting.simRun U w Q key A fun _ _ _ => pure False)) fun r => ψ r.2 := by
  have := note_via U w Q key A test ν call ψ
  rwa [via_self, via_self] at this

/-! ## Under linked functions -/
variable {U w Q key} {g g' : Fns J C} {ε : ℝ}
/-- Code that calls no oracle for pads runs alike in both games. -/
theorem fixed_unpadded (k : Knitting.Linked g g') {β : Type} {c : X.Whole β} (h : Law.Calls Padded c 0) : fixed g (Knit.routed (lift c)) = fixed g' (lift (lift c)) := by
  rw [Knitting.Blinding.fixed_routed, Pairs.fixed_lift, Pairs.fixed_lift, Pairs.fixed_lift]
  change fixed (Knitting.Blinding.routes g).low c = fixed (low g') c
  induction c with
  | ret a => rfl
  | draw l f ih => exact ext_mean fun φ => by simp only [fixed, mean_bind]; exact mean_congr l fun b hb => by rw [ih b (h b hb)]
  | ask z f ih =>
    have e : ¬ IsPad z := by rintro ⟨l, rfl | rfl⟩ <;> exact absurd h.1 (by simp [Padded])
    have := h.2 (low g' z)
    rw [Nat.zero_sub] at this
    rw [fixed, fixed, Knitting.Blinding.routes_base g z e, k.base z e]
    exact ih _ this
theorem fixed_le (all : ∀ x, Knitting.Matches U w Q key g g' x) (fine : X.Fine C U.1 ε) (k : Knitting.Linked g g') {test : X.Look α}
    (ht : ∀ a F W V, Law.Calls Padded (test a F W V) 0) :
    mean (fixed g (realRun U w Q key A test)) ind ≤ mean (fixed g' (midRun U w Q key A test)) fun r => ind (r.1 ∨ Knitting.Bad (keysIn g') r.2) := by
  rw [After.mean_fixed, After.mean_fixed, realRun, midRun, before, mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve, Knitting.core,
    mean_lawWith_sample_seq]
  refine mean_mono _ fun b hb => ?_
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
  simp only [mean_lawWith_seq, lowered, mean_lawWith_serve, mean_lawWith_pure, mean_lawWith_map]
  simp only [law_byFun, mean_map, fixed_unpadded k (ht ..)]
  have := run_until (B := fun u : Knitting.Right J C => Knitting.Bad (keysIn g') u.2.2.2.1) (Knitting.Joining.right_stays _) all A
    (s := ((Knitting.first J C, fun _ _ => none, {}), .start, ⟨v, [], ∅⟩, ())) (t := ((({}, ∅, False), {}), .start, ⟨v, [], ∅⟩, [], Knitting.first J C, ()))
    ⟨rfl, rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, rfl, by simp [Knitting.first]⟩, rfl, rfl⟩, (Knitting.keepsCore p X J C U w Q ε key _ fine).1, id, nofun, nofun,
      fun _ _ e => (e rfl).elim, nofun⟩
  refine (this _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq ((add_zero _).trans (one_mul _))
  rintro r r' (c | ⟨c, d⟩)
  · exact (mean_ind_le_one _ _).trans (by simp [c])
  · rw [c, d.state]
    exact mean_mono _ fun t _ => ind_mono fun e => .inl (e.resolve_left d.books.fair)
theorem matches_all (fine : X.Fine C U.1 ε) (ok : J.Ok C) (k : Knitting.Linked g g') (x : Bytes ⊕ J.Deed C) : Knitting.Matches U w Q key g g' x := by
  have a₁ := Knitting.onMove_of (Knitting.keepsMove_of Knitting.keepsCore) (Knitting.keepsTurn_of Knitting.keepsCore)
  rcases x with z | x
  · exact a₁ p X J C U w Q ε key g g' _ fine ok k (.inl ⟨z, rfl⟩)
  cases x with
  | move y => exact a₁ p X J C U w Q ε key g g' _ fine ok k (.inr ⟨y, rfl⟩)
  | prove => exact Knitting.onProve_of (Knitting.truth_of runRows) p X J C U w Q ε key g g' _ fine ok k ⟨_, _, rfl⟩
  | answer => exact Knitting.onAnswer p X J C U w Q ε key g g' _ fine ok k ⟨_, _, _, rfl⟩
  | sign => exact Knitting.onSign p X J C U w Q ε key g g' _ fine ok k ⟨_, _, _, _, _, rfl⟩
  | point => exact Knitting.onPoint p X J C U w Q ε key g g' _ fine ok k ⟨_, _, _, _, _, _, _, _, rfl⟩
  | _ => exact Knitting.onSmall p X J C U w Q ε key g g' _ fine ok k (by simp)

/-- The step beside logged signatures. -/
theorem logs (ν : Laws) {A : J.Player C α} {test : X.Look α} {h h' m : ℕ} (fine : X.Fine C U.1 ε) (ok : J.Ok C) (calls : A.Calls h h' m)
    (ht : ∀ a F W V, Law.Calls Padded (test a F W V) 0) : (J.Y.Γ.beside p.N True (J.oracles C ν.1 ν.2)).law (looked U Q key A test) True ≤
      lazy ν.1 (closed ν.2 (ranTest U Q key (unsworn U A) test)) (fun _ => none) True + Knitting.slack J h' m := by
  have one (w : Hid J C) : Knitting.drawn ν (realRun U w Q key A test) True ≤ mean (Knitting.drawn ν (Prod.fst <$> midRun U w Q key A test)) ind + Knitting.slack J h' m := by
    have back (φ : Prop × Note J C → ℝ≥0∞) : (mean (unif (PairKeys X)) fun t => mean (Knitting.drawn ν ((midRun U w Q key A test).via (Knitting.plant t))) φ) =
        mean (Knitting.drawn ν (midRun U w Q key A test)) φ := by rw [Knitting.early p X J C ν _ (midRun U w Q key A test), mean_bind]
    obtain ⟨d₁, d₂⟩ := Knitting.clashes p X J C U w Q ν key α A (fun _ _ _ => pure False) h h' m calls
    have d₀ := Knitting.guesses p X J C U w Q ν key α A (fun _ _ _ => pure False) h h' m calls
    rw [← note_eq U w Q key A test ν fun N => ind (Clash Knitting.digestOf N)] at d₁
    rw [← note_eq U w Q key A test ν fun N => ind (Clash summaryOf N)] at d₂
    have d₀' : (mean (unif (PairKeys X)) fun t => mean (Knitting.drawn ν ((midRun U w Q key A test).via (Knitting.plant t))) fun r => ind (Knitting.Guess t r.2)) ≤
        h' / Fintype.card X.R.K := (mean_congr _ fun t _ => note_via U w Q key A test ν (Knitting.plant t) fun N => ind (Knitting.Guess t N)).le.trans d₀
    rw [← mean_ind_true]
    refine (Knitting.tables p X J C ν _ _ _ (midRun U w Q key A test) _ (fun t r => ind (r.1 ∨ Knitting.Bad t r.2))
      fun g g' k => fixed_le A (matches_all fine ok k) fine k ht).trans ?_
    calc _ ≤ mean (unif (PairKeys X)) fun t => mean (Knitting.drawn ν ((midRun U w Q key A test).via (Knitting.plant t))) fun r =>
          ind r.1 + (ind (Knitting.Guess t r.2) + ind (Clash Knitting.digestOf r.2) + ind (Clash summaryOf r.2)) :=
        mean_mono _ fun t _ => mean_mono _ fun r _ => ind_four ..
      _ ≤ _ := by
        simp only [mean_add, back]
        refine add_le_add (le_of_eq ?_) (add_le_add (add_le_add d₀' d₁) d₂)
        rw [Knitting.drawn, Knitting.drawn, MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, lawWith_map, mean_map, mean_map, mean_map]
  refine (real U Q key A test ν ok).trans ?_
  rw [← feigned U Q key A test ν, ← mean_ind_true, mean_bind, ← mean_add_const]
  refine mean_mono _ fun w₁ _ => ?_
  rw [mean_bind, ← mean_add_const]
  exact mean_mono _ fun w₂ _ => one (w₁, w₂)

/-! ## Signatures -/
open MoulinCores (Costs)
open RobustTables.Sworn.Counting (costs_lift costs_talk)
theorem costs_looked {U : Sets p.Party p.f} {Q : ℕ} {key : Key} {A : J.Player C α} {h h' m : ℕ} (hA : A.Calls h h' m) (test : X.Look α) :
    Costs (Sum.elim (fun _ => 0) (Sworn.Counting.signs J.Y 1)) (looked U Q key A test) m := by
  refine (Costs.sample _ 0).bind (fun w => (Costs.sample _ 0).bind (fun t => (Costs.sample _ 0).bind (fun k =>
    Costs.bind (a := m) (b := 0) (Costs.via ?_ (Knitting.Counting.costs_host U Q key hA _)) (fun _ => Costs.map (costs_lift (Costs.zero ..))) le_rfl)
    (zero_add _).le) (zero_add _).le) (zero_add _).le
  rintro (z | ⟨j, st, S, hs⟩ | ⟨j, sm, l, y⟩)
  · exact Costs.call le_rfl
  · exact Costs.ite (costs_talk (Groups.spread S) (fun r g e => costs_lift (Costs.zero ..)) (fun _ => Costs.pure _ 0) ..) trivial
  · trivial
end Unswearing
open Unswearing

theorem unsworn_holds : Unsworn := by
  intro p X J _ _ _ C U Q ε ν key α A test h h' m fine ok calls ht
  refine ⟨?_, Sworn.Counting.forger_calls (costs_looked calls test)⟩
  have a := Knitting.Ending.slack_le fine h' m (PMF.apply_ne_top _ _) (logs (Q := Q) (key := key) ν fine ok calls ht)
  have b := (Adaptive.Records.logged _ _ J.Y.Γ p.N (J.oracles C ν.1 ν.2)).1 (looked U Q key A test)
  simp only [Knit.price, Env.Pr] at b ⊢
  linarith

end RobustTables.Passes.Onward
