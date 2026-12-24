import MoulinHelped.Adaptive.Counted.Proof.Code.GameTab
/-! # The waits of sessions of four rounds beside the list of runs -/
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinMajority MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β : ℕ} {E : Library} {v w : Val} {c c₀ c₁ : Code} {m m₀ m₁ : ℕ}
  {l l' : List (OnlineRun G)} {x : FastState G} {y : ShortWaits G}

instance [h : Ev E v x (sideHeld β l) c m] : Ev E v x.waits (pauses β l) (.comp .fst c) (m + 2) :=
  h.comp fun _ u => ⟨_, 1, rfl, u.1, le_rfl⟩
instance [h : Ev E v x (sideHeld β l) c m] : Ev E v x.marks (formedBy β) (.comp .snd c) (m + 2) :=
  h.comp fun _ u => ⟨_, 1, rfl, u.2, le_rfl⟩
theorem ev_sideHeld (h₀ : Ev E v x.waits (pauses β l) c₀ m₀) (h₁ : Ev E v x.marks (formedBy β) c₁ m₁) :
    Ev E v x (sideHeld β l) (.pair c₀ c₁) (m₀ + m₁ + 1) := (h₀.two h₁).as fun _ ⟨_, _, e, p, p'⟩ => e ▸ ⟨p, p'⟩
def waitView (a : OnlineRun G) := (a.transcript, a.party, a.wait, a.result, a.log)
theorem pauses.of (h : pauses β l y w) (e : ∀ c, (y.lookup c).isSome → l'[c]?.map waitView = l[c]?.map waitView) : pauses β l' y w := by
  refine ⟨fun c g => ?_, ?_⟩
  · obtain ⟨a, e₀, e₁⟩ := h.1 c g
    have := e c g
    rw [show l[c]? = some a from e₀, Option.map_some, Option.map_eq_some_iff] at this
    obtain ⟨a', p, q⟩ := this
    exact ⟨a', p, (congrArg (·.2.2.1) q).trans e₁.1, (congrArg (·.2.2.2.1.join) q).trans e₁.2⟩
  · have : paused l' y = paused l y := funext fun c => by
      unfold paused
      cases g : y.lookup c with
      | none => rfl
      | some k => simpa [waitView, comp_def] using congrArg (Option.map fun z => (z.1, z.2.1, k, z.2.2.2.2.length)) (e c (by simp [g]))
    exact this ▸ h.2
theorem sideHeld.of (h : sideHeld β l x w) (e : ∀ c, (x.waits.lookup c).isSome → l'[c]?.map waitView = l[c]?.map waitView) : sideHeld β l' x w :=
  ⟨h.1.of e, h.2⟩
theorem sideHeld.set {c a} (h : sideHeld β l x w) (e : x.waits.lookup c = none) : sideHeld β (l.set c a) x w :=
  h.of fun i g => by rw [List.getElem?_set_ne]; rintro rfl; rw [e] at g; cases g
theorem sideHeld.push {a} (h : sideHeld β l x w) : sideHeld β (l ++ [a]) x w :=
  h.of fun i g => let ⟨_, e, _⟩ := h.1.1 i g; by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
theorem sideHeld.free (h : sideHeld β l x w) : x.waits.lookup l.length = none :=
  Option.not_isSome_iff_eq_none.1 fun g => let ⟨_, e, _⟩ := h.1.1 _ g; by simp at e
theorem sideHeld.busy {c a} (h : sideHeld β l x w) (e : l[c]? = some a) (g : a.wait.isSome ∨ a.result.join.isSome) : x.waits.lookup c = none :=
  Option.not_isSome_iff_eq_none.1 fun u => let ⟨_, p, q⟩ := h.1.1 _ u; by
    obtain rfl := Option.some.inj (e.symm.trans p); simp [q] at g
theorem sideHeld.kin {s s' : State G} (h : sideHeld β s.runs x w) (e : Kin s s') : sideHeld β s'.runs x w :=
  h.of fun i _ => by
    have := congrArg (fun l => l[i]?.map fun z => (z.2.1, z.1, z.2.2)) e.1
    simp only [List.getElem?_map, Option.map_map] at this; exact this
end MoulinHelped.Adaptive.Code
