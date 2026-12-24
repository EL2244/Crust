import RobustTables.Proof.Joined.Game.Plan
import RobustTables.Proof.Sworn.Join
import RobustTables.Proof.Both.Ends
import RobustTables.Proof.Joined.Game.Shown

/-! # Joined accounts beside the run: the claims from the step beside logged signatures -/
noncomputable section
namespace RobustTables.Knitting
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows)
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open MoulinCores (bits)
open RobustTables.Both.Ending (draws_le price_le)
namespace Ending
variable {U : Sets p.Party p.f} {ε : ℝ}

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem slack_le (fine : X.Fine C U.1 ε) (h' m : ℕ) {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ b + slack J h' m) :
    a.toReal ≤ b.toReal + (h' * ε + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm) :=
  Sworn.slack_le (Y := J.Y) fine h' m hb h
theorem runGame_eq {Y : X.Course} (Q : ℕ) (ν : Shares → PMF Pair) (B : KeyShown → Y.Player C (Bytes × Sig)) :
    Course.shownGame U Q ν B = (do
      let key ← sample (ideal Stock.key); let v ← sample (maskedKey key.2)
      let r ← closed ν (Course.shownRan U Q key (B v)); pure ((← forged key r.2.1.2.1.toCore.desk.book r.1) ∨ r.2.2.2.1)) := rfl
theorem whole_eq (Q : ℕ) (A : KeyShown → J.Player C (Bytes × Sig)) : Knit.whole U Q A = (do
    let key ← sample (ideal Stock.key); let v ← sample (maskedKey key.2); tested U Q key (A v) fun y W _ => forged key W.desk.book y) := rfl
/-- The whole game beside logged signatures. -/
theorem whole_le (logs : Logs) (Q : ℕ) (ν : Shares → PMF Pair) (A : KeyShown → J.Player C (Bytes × Sig)) {h h' m : ℕ} (fine : X.Fine C U.1 ε) (ok : J.Ok C)
    (calls : ∀ v, (A v).Calls h h' m) : (J.Y.Γ.beside p.N True (J.oracles C (fun _ => unif Out) ν)).law (Knit.whole U Q A) True ≤
      (Env.random fun _ : Bytes => unif Out).law (Course.shownGame U Q ν fun v => unsworn U (A v)) True + slack J h' m := by
  have one (key : Key) (v : KeyShown) := logs p X J C U Q ε (fun _ => unif Out) ν key _ (A v) (fun y W _ => forged key W.desk.book y) h h' m fine ok (calls v)
  simp only [← Env.law_random] at one
  have two := draws_le (l := ideal Stock.key) (l' := fun key => maskedKey key.2) _ _ _ _ _ _ one
  rw [runGame_eq, whole_eq]
  refine le_of_eq_of_le ?_ (le_of_le_of_eq two ?_) <;> with_reducible rfl

end Ending
open Ending

theorem joinedSim_of (logs : Logs) (counts : Counts) : JoinedSim := by
  intro p X J _ _ C U Q ε η ν key α A test h h' m fine ok calls
  obtain ⟨c₁, c₂⟩ := counts p X J C U Q h h' m α A calls
  refine ⟨?_, c₁, c₂ key test⟩
  have a := slack_le fine h' m (PMF.apply_ne_top _ _) (logs p X J C U Q ε η ν key α A test h h' m fine ok calls)
  have b := (Adaptive.Records.logged _ _ J.Y.Γ p.N (J.oracles C η ν)).1 (tested U Q key A test)
  rw [← Env.law_random] at a
  simp only [Knit.price, Env.Pr] at b ⊢
  linarith

theorem joinedStep_of (s : JoinedSim) (r : ShownEach) : JoinedStep := by
  intro p X J _ _ C U Q ε η ν key α A test h h' m fine ok calls
  obtain ⟨a, c, -⟩ := s p X J C U Q ε η ν key α A test h h' m fine ok calls
  obtain ⟨b, d⟩ := r p X J.R C U Q ε ν key α (unsworn U A) test (Env.random η) h (h' + m) ((J.Y.most + 2) * m) fine ok.course ok.least c
  exact ⟨by linarith, d⟩

theorem joinedNumbers_of (logs : Logs) (counts : Counts) (r : ShownStep) (n : InNumbers) : JoinedNumbers := by
  refine ⟨fun p X J _ _ d C U Q ε a A h h' m fine ok fit dev hQ calls => ?_, fun p X R _ _ C => price_le R C⟩
  have c (v) := (counts p X J C U Q h h' m _ (A v) (calls v)).1
  have a₁ := slack_le fine h' m (PMF.apply_ne_top _ _) (whole_le logs Q (MoulinTables.drawn 17 d) A fine ok calls)
  have a₂ := (Adaptive.Records.logged _ _ J.Y.Γ p.N (J.oracles C (fun _ => unif Out) (MoulinTables.drawn 17 d))).1 (Knit.whole U Q A)
  obtain ⟨a₃, c'⟩ := r p X J.R C U Q ε (MoulinTables.drawn 17 d) (fun v => unsworn U (A v)) h (h' + m) ((J.Y.most + 2) * m) fine ok.course ok.least c
  replace a₃ := a₃.trans (add_le_add_right (n.1 p X d C U.1 Q ε a _ _ _ _ fine fit dev hQ c') _)
  rw [Run.pr_random] at a₃
  simp only [Knit.price, Env.Pr] at a₂ a₃ ⊢
  linarith

end RobustTables.Knitting
