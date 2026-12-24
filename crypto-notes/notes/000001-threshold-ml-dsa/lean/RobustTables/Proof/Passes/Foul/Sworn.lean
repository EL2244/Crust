import RobustTables.Proof.Passes.Foul.SwornEnds
import RobustTables.Proof.Blame

/-! # Few attempts that are not clean, with accounts as messages: the claim -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting)
open RobustTables.Sworn
open RobustTables.Blame
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
namespace Fouling
open Luck (lazy_le_of_fixed)
/-- A test in the simulated run holds at a bad event, or with none. -/
theorem bad_le {C' : Finset p.Party} {Q : ℕ} {ε δ : ℝ} (η : Laws) (key : Key) {α : Type} {A : Y.Player C α} (test : X.Look α) {h h' m : ℕ}
    (fine : X.Fine C C' ε) (ok : Y.Ok C) (signs : Signs Y.Γ δ) (calls : A.Calls h h' m) :
    mean (Sworn.drawn η (simRun C' Q key A test)) (fun r => ind r.1) ≤
      .ofReal ((h' + m) ^ 2 / Fintype.card Y.Sm + ((h' + (Y.deep + 3) * m) * Y.fooled + (h' + (Y.deep + 3) * m) ^ 2 / Fintype.card Y.Dg) + m * δ) +
        mean (Sworn.drawn η (Blame.watched C' Q key A test)) fun r => ind (r.1 ∧ ¬ r.2.Bad) := by
  have same (g) (φ : Prop × Note Y C → ℝ≥0∞) : mean (fixed g (simRun C' Q key A test)) φ = mean (fixed g (Blame.watched C' Q key A test)) fun r => φ (r.1, r.2.note) := by
    rw [← forget p X Y C C' Q ε key g fine ok, mean_map]
  refine (lazy_le_of_fixed _ _ (Blame.watched C' Q key A test) _ (fun r => ind r.1) fun g => (same g _).le).trans ?_
  refine (mean_mono _ (g' := fun r => ind (Clash summaryOf r.2.note) + ind (Freed r.2.chains) + ind r.2.failed + ind (r.1 ∧ ¬ r.2.Bad)) fun r _ => ind_split ..).trans ?_
  rw [mean_add, mean_add, mean_add]
  refine add_le_add ?_ le_rfl
  have a₁ := (lazy_le_of_fixed _ (Blame.watched C' Q key A test) (simRun C' Q key A test) (fun r => ind (Clash summaryOf r.2.note)) (fun r => ind (Clash summaryOf r.2)) fun g => Eq.ge (same g _)).trans
    (Sworn.clashes p X Y C C' Q η key _ A test h h' m calls).2
  have a₂ := rarely p X Y C C' Q ε η key _ A test h h' m fine ok calls
  have a₃ := (lazy_le_of_fixed (laws Y C η) _ (pure ()) _ (fun _ => m * ENNReal.ofReal δ) fun g =>
    (Blame.signed p X Y C C' Q ε key g fine ok _ A test h h' m δ signs calls).trans (mean_const _ _).ge).trans (mean_const _ _).le
  refine (add_le_add (add_le_add a₁ a₂) a₃).trans (le_of_eq ?_)
  have f : 0 ≤ Y.fooled := by unfold fooled; positivity
  have s := signs.1
  have d : (0 : ℝ) < Fintype.card Y.Dg := by exact_mod_cast Fintype.card_pos
  have d' : (0 : ℝ) < Fintype.card Y.Sm := by exact_mod_cast Fintype.card_pos
  have e : ENNReal.ofReal Y.fooled = ∑ c : Ring, 15 / (residues (Y.carrier c) : ℝ≥0∞) := by
    rw [fooled, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast SeedEngine.Proof.Check.residues_pos (Λ := Y.carrier c)), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have n₁ : ((h' : ℝ) + m) = ((h' + m : ℕ) : ℝ) := by push_cast; rfl
  have n₂ : ((h' : ℝ) + (Y.deep + 3) * m) = ((h' + (Y.deep + 3) * m : ℕ) : ℝ) := by push_cast; rfl
  rw [n₁, n₂, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_div_of_pos d', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), e]
  simp only [ENNReal.ofReal_natCast]
end Fouling
open Fouling

/-- The last step, on real numbers. -/
theorem last_step {S T D a b c d e f k z Q : ℝ} (hQ : 0 ≤ Q) (sq : b ≤ d) (h : S ≤ D + (Q * k + z) + T + Q * (a + b + c + (c + (e + d) + f))) :
    S ≤ D + T + Q * (a + 2 * d + 2 * c + e + f + k) + z := by
  have := mul_le_mul_of_nonneg_left sq hQ
  linarith
theorem real_le {C' : Finset p.Party} {Q : ℕ} {ε : ℝ} (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) {α : Type} {A : Y.Player C α} {test : X.Look α} {h h' m : ℕ}
    (fine : X.Fine C C' ε) (ok : Y.Ok C) (calls : A.Calls h h' m) (un : ∀ a F W V, Law.Calls Padded (test a F W V) 0) :
    (Y.Γ.beside p.N False (Y.oraclesBy C (fun z => pure (H z)) ν)).Pr (tested C' Q key A test) ≤
      ∑ j, (Y.Γ.scheme Oracle.Val).euf (Y.oraclesBy C (fun z => pure (H z)) ν) (Scheme.forger (tested C' Q key A test) j) +
        (h' * ε + (h' + m) ^ 2 / Fintype.card Y.Dg + (h' + m) ^ 2 / Fintype.card Y.Sm) +
        (mean (Sworn.drawn (fun z => pure (H z), ν) (simRun C' Q key A test)) fun r => ind r.1).toReal := by
  refine (swornSim p X Y C C' Q ε (fun z => pure (H z)) ν key _ A test h h' m fine ok calls un).1.trans (le_of_eq ?_)
  have e := Sworn.feigned p X Y C C' Q (fun z => pure (H z), ν) key _ A test
  rw [Env.Pr, Env.law_random, ← e, ← mean_ind_true, Sworn.drawn, Luck.lazy_map, mean_map, Sworn.drawn]
  simp only [add_assoc]

theorem given_le (few : GivenFew) (Z : Y.Cheats C) (Q) {next β ρ} (n) (rule : X.Audits next β ρ) : Leaves (·.1.given.length ≤ min Q (β * n)) (Ledger.together Z Q next n) := by
  unfold Ledger.together
  exact leaves_serve (P := fun B : Firm.Books p => B.given.length ≤ min Q (β * n)) (few p X Q β next n fun B b a e => (rule B b a e).1) (Ledger.network Z) _

theorem sworn_of (budget : FoulBudget) (few : GivenFew) : SwornFoul := by
  intro p X Y C C' Z Q L ε δ ρ β H ν key next n h h' m fine ok signs calls h1 hρ rule
  have c (i : ℕ) := (swornSim p X Y C C' Q ε (fun z => pure (H z)) ν key _ (Ledger.together Z Q next n) (exceeds C C' key i (·.toNet)) h h' m fine ok calls
    (exceeds_unpadded C C' key i _)).2.2
  have l := given_le few Z Q n rule
  dsimp only
  refine And.intro ?_ (And.intro l c)
  have f : 0 ≤ Y.fooled := by unfold fooled; positivity
  have s := signs.1
  have a₁ (i : ℕ) := real_le (Q := Q) H ν key fine ok calls (exceeds_unpadded C C' key i (fun N : Y.Net Z.σ => N.toNet))
  have a₂ (i : ℕ) := bad_le (Q := Q) (fun z => pure (H z), ν) key (exceeds C C' key i (fun N : Y.Net Z.σ => N.toNet)) fine ok signs calls
  have a₃ := sum_le budget Blame.recorded counted Blame.first Blame.walk H ν (key := key) fine ok calls h1 hρ rule L
  have all := sum_real (by positivity) (foul_nonneg fine.ok h1 hρ) a₁ a₂ a₃
  have sq : ((h' : ℝ) + m) ^ 2 / Fintype.card Y.Dg ≤ (h' + (Y.deep + 3) * m) ^ 2 / Fintype.card Y.Dg := by
    gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) Y.deep]
  rw [mul_div_assoc 2, mul_div_assoc 2]
  exact last_step (Nat.cast_nonneg L) sq all

end RobustTables.Passes

namespace RobustTables
theorem swornFoul_of (budget : Passes.FoulBudget) (few : Passes.GivenFew) : SwornFoul := Passes.sworn_of budget few
end RobustTables
