import MoulinMajority.Proof.AllKeys.EnterFix
import MoulinMajority.Proof.AllKeys.EnterKeep
open MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.OneKey (spot spotted Cells fixed_sample' fixed_via' fixed_second' hashX)
open scoped ENNReal
variable (C : Caps)

theorem step_keeps (G : (z : Ora) → z.Ans) (y : IdealSigner.Step) (k : KeyState) (hs : k.shown.isSome) :
    ∀ r ∈ (fixed G (step C y k)).support, ∀ p ∈ r, p.2.shown = k.shown ∧ p.2.live = k.live ∧ p.2.cls = k.cls := by
  intro r hr p hp
  cases y with
  | use u =>
    obtain ⟨cls, s, runs, shown, live, tries⟩ := k
    rcases live with _ | ⟨pk, T⟩
    · simp only [step, fixed_pure, PMF.mem_support_pure_iff] at hr; subst hr; cases hp
    · simp only [step, fixed_map, PMF.mem_support_map_iff] at hr
      obtain ⟨_ | q, -, rfl⟩ := hr
      · cases hp
      · cases hp; exact ⟨rfl, rfl, rfl⟩
  | publish =>
    obtain ⟨cls, s, runs, _ | sh, live, tries⟩ := k
    · cases hs
    · have : step C .publish ⟨cls, s, runs, some sh, live, tries⟩ = pure none := by
        simp only [step]; rcases List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
      rw [this, fixed_pure, PMF.mem_support_pure_iff] at hr; subst hr; cases hp
  | mask j rid =>
    rw [step_runs C (x := .mask j rid) (by intro e; cases e) (by intro _ e; cases e), fixed_map,
      PMF.mem_support_map_iff] at hr
    obtain ⟨_ | q, -, rfl⟩ := hr
    · cases hp
    · cases hp; exact ⟨rfl, rfl, rfl⟩
  | seed j =>
    rw [step_runs C (x := .seed j) (by intro e; cases e) (by intro _ e; cases e), fixed_map,
      PMF.mem_support_map_iff] at hr
    obtain ⟨_ | q, -, rfl⟩ := hr
    · cases hp
    · cases hp; exact ⟨rfl, rfl, rfl⟩
  | sums j =>
    rw [step_runs C (x := .sums j) (by intro e; cases e) (by intro _ e; cases e), fixed_map,
      PMF.mem_support_map_iff] at hr
    obtain ⟨_ | q, -, rfl⟩ := hr
    · cases hp
    · cases hp; exact ⟨rfl, rfl, rfl⟩
theorem stays (G : (z : Ora) → z.Ans) (x : Call) (l : List KeyState) (hl : Lost l) :
    ∀ r ∈ (fixed G (boxHost C x l)).support, Lost r.2 := by
  obtain ⟨κ, k, xx, hk, hsh, hlv, hg⟩ := hl
  have same : Lost l := ⟨κ, k, xx, hk, hsh, hlv, hg⟩
  have under (κ' : ℕ) (y : IdealSigner.Step) (r) (hr : r ∈ (fixed G (IdealSigner.answer C (step C) (.under κ' y) l)).support) :
      Lost r.2 := by
    simp only [IdealSigner.answer] at hr
    rcases e : l[κ']? with _ | k'
    · rw [e, fixed_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact same
    rw [e] at hr
    simp only [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨_ | ⟨v, k''⟩, hq, rfl⟩ := hr
    · exact same
    by_cases n : κ' = κ
    · subst n
      rw [hk] at e; cases e
      obtain ⟨h1, h2, h3⟩ := step_keeps C G y k hsh _ hq _ rfl
      exact ⟨κ', k'', xx, Fits.get_set hk, by rw [h1]; exact hsh, by rw [h2]; exact hlv, by rw [h3]; exact hg⟩
    · exact ⟨κ, k, xx, (Fits.get_set_ne n).trans hk, hsh, hlv, hg⟩
  intro r hr
  rcases x with z | cls | ⟨κ', y⟩
  · have : fixed G (boxHost C (.ora z) l) = PMF.pure (G z, l) := rfl
    rw [this, PMF.mem_support_pure_iff] at hr; subst hr; exact same
  · simp only [boxHost, IdealSigner.answer] at hr
    split_ifs at hr
    · rw [fixed_map, fixed_sample', PMF.mem_support_map_iff] at hr
      obtain ⟨s, -, rfl⟩ := hr
      exact ⟨κ, k, xx, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1).trans hk, hsh, hlv, hg⟩
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact same
  · cases y with
    | use u =>
      simp only [boxHost] at hr
      split_ifs at hr
      · exact under κ' _ r hr
      · rw [fixed_pure, PMF.mem_support_pure_iff] at hr; subst hr; exact same
    | _ => exact under κ' _ r hr

theorem strict_lost (G : (z : Ora) → z.Ans) (o : Box.Output) (l : List KeyState) (hl : Lost l) :
    fixed G (strict true o l) true = 0 := by
  obtain ⟨κ, k, xx, hk, -, hlv, hg⟩ := hl
  have key : ∀ f : Bool, ¬ ((f || decide (∃ g ∈ o.guesses, ∃ k ∈ l[g.1]?, ∃ x ∈ k.live, Finds x.1.A x.2 g.2)) &&
      decide (true = true → ∀ k ∈ l, ∀ x ∈ k.live, Good k.cls x.1.A)) = true := fun f hf => by
    rw [Bool.and_eq_true] at hf
    exact hg ((of_decide_eq_true hf.2) rfl k (List.mem_of_getElem? hk) xx (by rw [hlv]; rfl))
  rw [PMF.apply_eq_zero_iff, strict]
  split <;> (try split) <;>
    (rw [fixed_bind, PMF.mem_support_bind_iff]; rintro ⟨f, -, hf⟩
     rw [fixed_pure, PMF.mem_support_pure_iff] at hf; exact key f hf.symm)
end MoulinMajority.AllKeys
