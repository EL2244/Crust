import Common.Hops.Proof.Logged
import MoulinMajority.Proof.AllKeys.ClashDefs
import MoulinMajority.Proof.AllKeys.ClashPlantKeep
open Common.Hop Shared.Gauss MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open scoped ENNReal
variable (C : Caps)

theorem use_mus {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (r : Row) (s : Pair) (pk : PK) (u : IdealSigner.Use)
    (t : Attempts) (hu : ∀ no i m W, u ≠ .commit no i m W) :
    Leaves (fun o => ∀ a ∈ o, a.2.mus = t.mus) (use C hash r s pk u t) := by
  cases u with
  | block no a =>
    simp only [use]
    split_ifs
    · exact Core.Mix.leaves_any _ fun _ => Core.Mix.leaves_any _ fun _ => by rintro _ ⟨⟩; rfl
    · exact nofun
  | commit no i m W => exact (hu no i m W rfl).elim
  | test no i c =>
    simp only [use]
    split
    · rintro _ ⟨⟩; rfl
    · exact nofun
  | release no i =>
    simp only [use]
    split
    · split_ifs
      all_goals first | (intro a ha; obtain rfl := (Option.some_inj.1 ha).symm; rfl) | exact nofun
    · exact nofun

def StepKeeps (ω' : Omega) (y : IdealSigner.Step) (k k' : KeyState) : Prop :=
  k'.s = k.s ∧ (omega0 k' = omega0 k ∨ (omega0 k = Option.none ∧ omega0 k' = some ω')) ∧
    (y ≠ .publish → k'.live = k.live ∧ k'.shown = k.shown) ∧
    (k'.tries.mus = k.tries.mus ∨ ∃ no i m W, y = .use (.commit no i m W))
theorem stepP_prog (ω' : Omega) (qm₀ : Option Moulin.Proof.Quotient) (y : IdealSigner.Step) (k : KeyState) (hy : y ≠ .publish) :
    Leaves (fun o => ∀ a ∈ o, StepKeeps ω' y k a.2) (stepP C (some ω') qm₀ y k) := by
  cases y with
  | mask j rid =>
    simp only [stepP, step]
    split_ifs
    · refine Core.Mix.leaves_any _ fun D => ?_
      intro a ha; obtain rfl := (Option.some_inj.1 ha).symm
      refine ⟨rfl, .inl ?_, fun _ => ⟨rfl, rfl⟩, .inl rfl⟩
      simp only [omega0, List.lookup_append]
      rcases e : List.lookup 0 k.runs with _ | r
      · rcases j with _ | j <;> rfl
      · rfl
    · exact nofun
  | seed j =>
    simp only [stepP]
    rcases e : List.lookup j k.runs with _ | ⟨rid, D, _ | ω, Xi⟩
    · exact nofun
    · by_cases j0 : j = 0
      · subst j0
        simp only [Option.elim]
        intro a ha; obtain rfl := (Option.some_inj.1 ha).symm
        refine ⟨rfl, .inr ⟨by simp [omega0, e], by simp [omega0, KeyState.put, lookup_put, e]⟩, fun _ => ⟨rfl, rfl⟩, .inl rfl⟩
      · simp only [if_neg j0]
        refine leaves_map _ fun ω a ha => ?_
        obtain rfl := (Option.some_inj.1 ha).symm
        refine ⟨rfl, .inl ?_, fun _ => ⟨rfl, rfl⟩, .inl rfl⟩
        simp only [omega0, KeyState.put, lookup_put, if_neg (Ne.symm j0)]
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
      refine ⟨rfl, .inl ?_, fun _ => ⟨rfl, rfl⟩, .inl rfl⟩
      simp only [omega0, KeyState.put, lookup_put]
      split_ifs with j0
      · subst j0; simp [e]
      · rfl
  | publish => exact (hy rfl).elim
  | use u =>
    simp only [stepP, step]
    split
    · refine leaves_map' (P' := fun o => ∀ a ∈ o, a.2.mus = k.tries.mus ∨ ∃ no i m W, u = .commit no i m W) ?_ fun o ho a ha => ?_
      · by_cases hu : ∃ no i m W, u = .commit no i m W
        · exact leaves_imp (leaves_true _) fun _ _ _ _ => .inr hu
        · simp only [not_exists] at hu
          exact leaves_imp (use_mus C _ _ _ _ u _ hu) fun o h a ha => .inl (h a ha)
      · rcases o with _ | o
        · cases ha
        · obtain rfl := (Option.some_inj.1 ha).symm
          exact ⟨rfl, .inl rfl, fun _ => ⟨rfl, rfl⟩, (ho o rfl).imp_right fun ⟨no, i, m, W, e⟩ => ⟨no, i, m, W, e ▸ rfl⟩⟩
    · exact nofun

theorem fixed_call_bind {β : Type} (g : (z : Box.Ora) → z.Ans) (z : Box.Ora) (f : z.Ans → Box.X β) :
    fixed g (call z >>= f) = fixed g (f (g z)) := rfl
theorem stepP_opens (g : (z : Box.Ora) → z.Ans) (k : KeyState) (v : Late) (hs : k.s = v.1) (hω : ∀ ω ∈ omega0 k, ω = v.2.1) :
    ∀ o ∈ (fixed g (stepP C (some v.2.1) (some v.2.2) .publish k)).support, ∀ a ∈ o, a.2.s = k.s ∧ omega0 a.2 = omega0 k ∧
      (∀ z ∈ a.2.live, z.1 = pkWith (g (.a (rhoOf v.2.1))) v) ∧ a.2.shown ≠ Option.none ∧ a.2.tries = k.tries ∧
        k.shown = Option.none := by
  intro o ho a ha
  simp only [stepP] at ho
  rcases e : List.lookup 0 k.runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rw [e] at ho
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; cases ha
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; cases ha
  rcases hsh : k.shown with _ | sh <;> rw [hsh] at ho
  · have hw : ω = v.2.1 := hω ω (by simp [omega0, e])
    subst hw
    rw [fixed_call_bind] at ho
    obtain rfl := (PMF.mem_support_pure_iff ..).1 ho
    obtain rfl := (Option.some_inj.1 ha).symm
    refine ⟨rfl, rfl, fun z hz => ?_, Option.some_ne_none _, rfl, rfl⟩
    simp only at hz
    split_ifs at hz
    · obtain rfl := (Option.some_inj.1 hz).symm
      rw [hs]; rfl
    · cases hz
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 ho; cases ha
end MoulinMajority.AllKeys
