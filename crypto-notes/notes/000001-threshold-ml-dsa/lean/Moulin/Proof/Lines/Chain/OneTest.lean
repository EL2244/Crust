import Moulin.Proof.Lines.Chain.OneHold
import Moulin.Proof.Lines.Chain.OneKey
import Moulin.Proof.Lines.Chain.Plan
open Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.OneKey
open Classical Function Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key times conj)
open scoped ENNReal
variable (C : Caps) (g : (z : Ora) → z.Ans)

def Like (k k' : KeyState) : Prop := ∃ sh, k' = { k with shown := sh } ∧ (k.shown = none ↔ sh = none) ∧ InRange k.s ∧
  (k.live ≠ none → Passes k.cls.row k.s)
def Alike (l l' : List KeyState) : Prop := (l = [] ∧ l' = []) ∨ ∃ k k', l = [k] ∧ l' = [k'] ∧ Like k k'
def Lost (l : List KeyState) : Prop := ∃ k, l = [k] ∧ k.shown ≠ none ∧ k.live = none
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
theorem opens_le {k : KeyState} (hr : InRange k.s) (A : Mat) (rho : Key) (F F' : Option ((Bool × Bool) × Vec 6 Fp) × List KeyState → ℝ≥0∞)
    (zero : ∀ r, Lost r.2 → F r = 0) (hF : ∀ r s t, Alike s t → F (r, s) ≤ F' (r, t)) :
    avg (unif Quotient) (fun qm => let Tz := opened A k.s qm; let b := bits k.cls.row k.s
      F (some (b, Tz), [{ k with
        shown := some (qm, Tz), live := if Lives b Tz then some (⟨rho, A, high (reduced Tz)⟩, reduced Tz) else none }])) ≤
    avg (unif Quotient) fun U => let T := image A k.s
      F' (some ((true, true), raised T U), [{ k with shown := some (U, raised T U), live := some (⟨rho, A, high T⟩, T) }]) := by
  obtain ⟨φ, main, inj⟩ := opened_live A hr
  refine avg_unif_inj (fun qm => Lives (bits k.cls.row k.s) (opened A k.s qm)) φ (fun a b ha hb => inj a b ha.2 hb.2)
    (fun qm h => zero _ ⟨_, rfl, by simp, if_neg h⟩) fun qm h => ?_
  obtain ⟨e, e'⟩ := main qm h.2
  dsimp only
  rw [if_pos h, h.1, e, ← e']
  exact hF _ _ _ (.inr ⟨_, _, rfl, rfl, _, rfl, by simp, hr, fun _ => passes_of_bits k.cls hr h.1⟩)
theorem test_step (x : Call) (l l' : List KeyState) (F F' : x.Reply × List KeyState → ℝ≥0∞) (h : Alike l l')
    (zero : ∀ r, Lost r.2 → F r = 0) (hF : ∀ r s t, Alike s t → F (r, s) ≤ F' (r, t)) :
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
theorem test_last (o : Output) (l l' : List KeyState) (h : Alike l l') :
    fixed g (verdict o l) true ≤ fixed g (verdict o (passing l')) true := by
  rcases h with ⟨rfl, rfl⟩ | ⟨k, _, rfl, rfl, sh, rfl, -, -, hp⟩
  · exact le_rfl
  by_cases hl : k.live = none
  · rw [verdict_dead g o hl]; exact zero_le
  · simp only [passing, List.map_cons, List.map_nil, if_pos (hp hl)]
    exact le_of_eq (congrArg (fixed g · true) (verdict_shown o k sh).symm)
theorem tests : Tests := by
  intro C B
  rw [signs, single, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le_cover Ora.law fun g => ?_)
  simp only [fixed_play, fixed_pure, avg_pure]
  refine val_le_lost Alike Lost (lost_stays C _) ?_ (test_last _) (test_step C _) _ _ _ (.inl ⟨rfl, rfl⟩)
  rintro o _ ⟨k, rfl, -, hl⟩
  exact verdict_dead _ o hl
end Moulin.Proof.Lines.OneKey
