import Moulin.Proof.Chain.OneTest
import MoulinMajority.Proof.Reduction.OneBase
import MoulinMajority.Proof.Reduction.OneHold
import MoulinMajority.Proof.Reduction.Plan
open Common.Hop Moulin.Proof.OneKey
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
variable (C : Caps) (g : (z : Ora) → z.Ans)

theorem ideal_tested {x : Step} (hx : x ≠ .publish) (k : KeyState) : ideal C .tested x k = step C x k := by
  cases x with
  | publish => exact (hx rfl).elim
  | use u => rfl
  | _ => exact if_neg Form.noConfusion
theorem lost_stays (x : Call) (l : List KeyState) (h : Lost l) :
    ∀ r ∈ (fixed g (answer (one C) (step C) x l)).support, Lost r.2 := by
  obtain ⟨k, rfl, hs, hl⟩ := h
  intro r hr
  have same {v : x.Reply} (hr : r ∈ (PMF.pure (v, [k])).support) : Lost r.2 := by
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨k, rfl, hs, hl⟩
  cases x with
  | ora z => exact same hr
  | key cls => exact same hr
  | under j y =>
    rcases j with _ | j
    swap; · exact same hr
    simp only [answer, List.getElem?_cons_zero] at hr
    by_cases hy : y = .publish
    · subst hy
      obtain ⟨cls, s, runs, _ | sh, live, tries⟩ := k
      · exact (hs rfl).elim
      have : step C .publish ⟨cls, s, runs, some sh, live, tries⟩ = pure none := by
        simp only [step]; rcases List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
      rw [this] at hr; exact same hr
    · rw [show step C y k = _ from step_like C hy k k.shown, fixed_map, fixed_map, PMF.map_comp,
        PMF.mem_support_map_iff] at hr
      obtain ⟨_ | a, -, rfl⟩ := hr
      exacts [⟨k, rfl, hs, hl⟩, ⟨_, rfl, hs, hl⟩]
theorem test_step (x : Call) (l l' : List KeyState) (F F' : x.Reply × List KeyState → ℝ≥0∞) (h : OneKey.Alike l l')
    (zero : ∀ r, Lost r.2 → F r = 0) (hF : ∀ r s t, OneKey.Alike s t → F (r, s) ≤ F' (r, t)) :
    avg (fixed g (answer (one C) (step C) x l)) F ≤ avg (fixed g (answer (one C) (ideal C .tested) x l')) F' := by
  have same (v : x.Reply) : avg (PMF.pure (v, l)) F ≤ avg (PMF.pure (v, l')) F' := by
    rw [avg_pure, avg_pure]; exact hF _ _ _ h
  rcases h with ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl, sh, rfl, hs, hr, hp⟩
  · cases x with
    | ora z => exact same _
    | under j y => exact same _
    | key cls =>
      simp only [answer, one, List.length_nil, Nat.lt_one_iff, if_true, fixed_map, fixed_sample']
      exact avg_le_maps _ _ hF fun s h => ⟨rfl, .inr ⟨_, _, rfl, rfl, none, rfl, Iff.rfl, key_range s h, fun n => (n rfl).elim⟩⟩
  cases x with
  | ora z => exact same _
  | key cls => exact same _
  | under j y =>
    rcases j with _ | j
    swap; · exact same _
    simp only [answer, List.getElem?_cons_zero]
    by_cases hy : y = .publish
    · subst hy
      obtain ⟨cls, s, runs, shown, live, tries⟩ := k
      simp only [step, ideal]
      rcases hω : List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩
      · exact same none
      · exact same none
      rcases shown with _ | shown
      · obtain rfl := hs.1 rfl
        simp only [fixed_map, fixed_bind, fixed_sample', fixed_pure, avg_map, avg_bind', avg_pure]
        exact avg_mono' _ fun A => opens_le (k := ⟨cls, s, runs, none, live, tries⟩) hr A _ F F' zero hF
      · rcases sh with _ | sh
        · exact (Option.some_ne_none _ (hs.2 rfl)).elim
        exact same none
    · rw [ideal_tested C hy, step_like C hy k sh, show step C y k = _ from step_like C hy k k.shown]
      simp only [fixed_map, PMF.map_comp]
      refine avg_le_maps _ _ hF ?_
      rintro (_ | a) -
      exacts [⟨rfl, .inr ⟨_, _, rfl, rfl, sh, rfl, hs, hr, hp⟩⟩, ⟨rfl, .inr ⟨_, _, rfl, rfl, sh, rfl, hs, hr, hp⟩⟩]
theorem tests : Tests := by
  intro C B
  rw [idealGame, single, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover Ora.law fun g => ?_)
  simp only [fixed_play, fixed_pure, avg_pure]
  refine val_le_lost OneKey.Alike Lost (lost_stays C _) ?_ (test_last _) (test_step C _) _ _ _ (.inl ⟨rfl, rfl⟩)
  rintro o _ ⟨k, rfl, -, hl⟩
  exact verdict_dead _ o hl
end MoulinMajority.OnBytes
