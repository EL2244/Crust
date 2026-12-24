import Moulin.Proof.Chain.OnePlant
import MoulinMajority.Proof.Reduction.OneMid
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes
open Moulin.Proof Moulin.Proof.OneKey MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Common
open Moulin.Proof.Chain hiding below toOne Ask Ask.Reply Ask.isOra Ask.f Ask.opens Ask.use Inner moves toCore simulate reply toKey toSis coreBound bound Bound reading Profiles ideal single late code core Cells Splits Tests Moves Plants Guards Dithers Tilts Sets Swaps Ends
open MoulinMajority.Reduction
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal

def spotted : (z : Ora) → Cells (spot z) → z.Ans | .h _, v => v | .a _, v => v | .tie .., v => v
abbrev cellLaw : (z : Ora ⊕ Bytes) → PMF (Cells z) := laws Ora.law fun _ => unif Out
theorem lazy_spot (T : Tools) (p : X Bool) :
    lazy cellLaw (p.via fun z => spotted z <$> call (spot z)) (fun _ => none) = lazy Ora.law p fun _ => none :=
  T.tables.1 Ora (Ora ⊕ Bytes) Bool Ora.Ans Cells Ora.law cellLaw spot spotted p
    (by rintro (a | a | a) (b | b | b) h <;> simp_all [spot]) (by rintro (a | a | a) <;> exact PMF.map_id _)
variable (C : Caps) (B : IdealSigner.Caller)
def midRun (s₀ : Option Pair) (ω₀ : Option Omega) : X Bool :=
  play (pure ((), [])) (mid C s₀ ω₀) (fun o l => verdict o (passing l)) B
def coreRun (A : Mat) (s : Pair) (ω : Omega) : Prog (Ora ⊕ Bytes) Cells Bool :=
  play (pure ((), (A, ω, none), s, State.start A (image A s))) (joined C) (fun o t => second (realLast (claim o) t.2)) B
theorem early_le : lazy Ora.law (midRun C B none none) (fun _ => none) true ≤
    avg keyLaw fun s => avg (unif Omega) fun ω => lazy Ora.law (midRun C B (some s) (some ω)) (fun _ => none) true := by
  refine (lazy_le_cover Ora.law (p' := .draw keyLaw fun s => .draw (unif Omega) fun ω => midRun C B (some s) (some ω))
    (T' := fun _ => none) fun g => le_of_eq ?_).trans (le_of_eq ?_)
  · simp only [fixed, bind_true, midRun, fixed_play, fixed_pure, avg_pure]
    rw [late_key]
    exact congrArg _ (funext fun s => late_omega ..)
  · simp only [lazy_draw, bind_true]
theorem plant_le (T : Tools) (s : Pair) (ω : Omega) : lazy Ora.law (midRun C B (some s) (some ω)) (fun _ => none) true ≤
    avg (unif Mat) fun A => lazy cellLaw (coreRun C B A s ω) (fun _ => none) true := by
  rw [← lazy_spot T, ← fill (z := .inl (.a (rhoOf ω))) _ rfl, bind_true]
  refine avg_mono' _ fun A => lazy_le_cover cellLaw fun G => ?_
  rw [fixed_via' _ (laid G ω A)]
  · simp only [midRun, coreRun, fixed_play, fixed_pure, avg_pure]
    exact val_le_rel (Fits s ω A) (mid_last G s ω A) (mid_step C G s ω A) _ _ _ (.inl ⟨rfl, rfl⟩)
  · intro z
    refine congrArg PMF.pure (?_ : spotted z (cover _ G (spot z)) = _)
    rcases z with y | rho | ⟨rid, w⟩
    · simp [spot, spotted, laid, cover]
    · by_cases e : rho = rhoOf ω
      · subst e; simp [spot, spotted, laid, cover]
      · simp [spot, spotted, laid, cover, e]
    · simp [spot, spotted, laid, cover]
theorem plants (T : Tools) : Plants := by
  intro C B
  have right : (core C .real false).chance ((keyFree C).run B) = (lazy cellLaw (.draw (unif Mat) fun A => .draw keyLaw fun s =>
      .draw (unif Omega) fun ω => coreRun C B A s ω) (fun _ => none) true).toReal := (comp_on ..).trans (chance_on ..)
  rw [right, single, chance_on, ← mid_none]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((early_le C B).trans ?_)
  simp only [lazy_draw, bind_true]
  rw [avg_swap (unif Mat)]
  refine avg_mono' _ fun s => ?_
  rw [avg_swap (unif Mat)]
  exact avg_mono' _ fun ω => plant_le C B T s ω
end MoulinMajority.OnBytes
