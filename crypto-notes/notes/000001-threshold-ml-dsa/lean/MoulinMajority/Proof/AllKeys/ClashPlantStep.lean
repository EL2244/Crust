import Moulin.Proof.Chain.OneLate
import Moulin.Proof.Gauss.Core.Guard
import MoulinMajority.Proof.AllKeys.ClashPlant
open Common.Hop Shared.Gauss Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
variable (C : Caps)

theorem stepP_omega (ω₀ ω₀' : Option Omega) (qm₀ : Option Moulin.Proof.Quotient) (y : IdealSigner.Step) (k : KeyState)
    (h : ¬ (y = .seed 0 ∧ ∃ r ∈ k.runs.lookup 0, r.ω = Option.none)) : stepP C ω₀ qm₀ y k = stepP C ω₀' qm₀ y k := by
  cases y with
  | seed j =>
    simp only [stepP]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · by_cases j0 : j = 0
      · subst j0; exact (h ⟨rfl, _, e, rfl⟩).elim
      · simp only [if_neg j0]
    · rfl
  | _ => rfl
theorem stepP_qm (ω₀ : Option Omega) (qm₀ qm₀' : Option Moulin.Proof.Quotient) (y : IdealSigner.Step) (k : KeyState)
    (h : ¬ (y = .publish ∧ (∃ r ∈ k.runs.lookup 0, r.ω ≠ Option.none) ∧ k.shown = Option.none)) :
    stepP C ω₀ qm₀ y k = stepP C ω₀ qm₀' y k := by
  cases y with
  | publish =>
    simp only [stepP]
    rcases e : List.lookup 0 k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · rfl
    · rfl
    · rcases s : k.shown with _ | sh
      · exact (h ⟨rfl, ⟨_, e, by simp⟩, s⟩).elim
      · rfl
  | _ => rfl
theorem stepP_drawO (qm₀ : Option Moulin.Proof.Quotient) (k : KeyState) (h : ∃ r ∈ k.runs.lookup 0, r.ω = Option.none) :
    stepP C Option.none qm₀ (.seed 0) k = sample (unif Omega) >>= fun v => stepP C (some v) qm₀ (.seed 0) k := by
  obtain ⟨⟨rid, D, ω, Xi⟩, e, rfl⟩ := h
  rw [Option.mem_def] at e
  simp only [stepP, e]; rfl
theorem stepP_drawQ (ω₀ : Option Omega) (k : KeyState) (h : ∃ r ∈ k.runs.lookup 0, r.ω ≠ Option.none)
    (hs : k.shown = Option.none) : ∃ (rho : Key) (K : Mat → Moulin.Proof.Quotient → Box.X (Option (IdealSigner.Step.publish.Value × KeyState))),
      stepP C ω₀ Option.none .publish k = (call (Box.Ora.a rho) >>= fun A => sample (unif Moulin.Proof.Quotient) >>= K A) ∧
      ∀ v, stepP C ω₀ (some v) .publish k = call (Box.Ora.a rho) >>= fun A => K A v := by
  obtain ⟨⟨rid, D, _ | ω, Xi⟩, e, hω⟩ := h
  · exact (hω rfl).elim
  rw [Option.mem_def] at e
  refine ⟨rhoOf ω, fun A qm => pure (some ((bits k.cls.row k.s, opened A k.s qm), { k with
    shown := some (qm, opened A k.s qm), live := if Lives (bits k.cls.row k.s) (opened A k.s qm) then
      some (⟨rhoOf ω, A, high (Moulin.Proof.reduced (opened A k.s qm))⟩, Moulin.Proof.reduced (opened A k.s qm)) else Option.none })),
    ?_, fun v => ?_⟩
  · simp only [stepP, e, hs, Option.elim]
  · simp only [stepP, e, hs, Option.elim, pure_bind]
def Keeps (y : IdealSigner.Step) (k k' : KeyState) : Prop :=
  (omega0 k ≠ Option.none ∨ y = .seed 0 → omega0 k' ≠ Option.none) ∧ (k.shown ≠ Option.none ∨ y = .publish → k'.shown ≠ Option.none)
theorem stepP_keeps (ω₀ : Option Omega) (qm₀ : Option Moulin.Proof.Quotient) (y : IdealSigner.Step) (k : KeyState) :
    Leaves (fun r => ∀ a ∈ r, Keeps y k a.2) (stepP C ω₀ qm₀ y k) := by
  cases y with
  | mask j rid =>
    simp only [stepP, step]
    split_ifs
    · refine Core.Mix.leaves_any _ fun D => ?_
      rintro _ ⟨⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · simp only [omega0, List.lookup_append] at h ⊢
          rcases e : List.lookup 0 k.runs with _ | r
          · simp [e] at h
          · simpa [e] using h
        · cases h
      · rcases h with h | h
        · exact h
        · cases h
    · exact nofun
  | seed j =>
    simp only [stepP]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · exact nofun
    · refine leaves_map _ fun v => ?_
      rintro _ ⟨⟩
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [omega0, KeyState.put, lookup_put]
        split_ifs with j0
        · subst j0; simp [e]
        · rcases h with h | h
          · exact h
          · cases h; exact (j0 rfl).elim
      · rcases h with h | h
        · exact h
        · cases h
    · exact nofun
  | sums j =>
    simp only [stepP, step]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩
    · exact nofun
    · exact nofun
    · exact nofun
    rotate_left
    · exact nofun
    · refine Core.Mix.leaves_any _ fun W => Core.Mix.leaves_any _ fun g => ?_
      intro a ha
      obtain rfl := (Option.some_inj.1 ha).symm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [omega0, KeyState.put, lookup_put]
        split_ifs with j0
        · subst j0; simp [e]
        · rcases h with h | h
          · exact h
          · cases h
      · rcases h with h | h
        · exact h
        · cases h
  | publish =>
    simp only [stepP]
    split
    · refine Core.Mix.leaves_any _ fun A => Core.Mix.leaves_any _ fun qm => ?_
      rintro _ ⟨⟩
      exact ⟨fun h => h.elim id nofun, fun _ => Option.some_ne_none _⟩
    · exact nofun
  | use u =>
    simp only [stepP, step]
    split
    · refine leaves_map _ fun r => ?_
      rintro _ h
      cases r with
      | none => cases h
      | some r => cases h; exact ⟨fun h => h.elim id nofun, fun h => h.elim id nofun⟩
    · exact nofun
end MoulinMajority.AllKeys
