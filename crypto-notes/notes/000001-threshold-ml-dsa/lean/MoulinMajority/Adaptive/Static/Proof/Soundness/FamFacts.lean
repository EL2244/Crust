-- Counterpart under static corruption: `MoulinMajority.Proof.Soundness.FamFacts`.
import MoulinMajority.Adaptive.Static.Proof.PostPlan
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpStart
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset
variable {G : Setup} {ρ : Task G → Plan} {I : SessionId G}

theorem Stop.lookup_map_ne (D : Table G) {J : SessionId G} (h : J ≠ I) (l : List (SessionId G × Table G)) :
    (l.map fun y => if y.1 = I then (y.1, y.2 + D) else y).lookup J = l.lookup J := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨k, b⟩ := y
    by_cases hk : k = I
    · subst hk
      have e : (J == k) = false := by simpa using h
      simp [List.lookup, e, ih]
    · simp only [List.map_cons, if_neg hk, List.lookup]
      split <;> simp_all
theorem Stop.own_bump_ne (w : World G) (D : Table G) {a : PrepRun G} (h : a.transcript.sid ≠ some I) :
    (w.bump I D).own a = w.own a := by
  rcases e : a.transcript.sid with _ | J
  · simp [World.own, e]
  · have hJ : J ≠ I := fun h' => h (e.trans (congrArg some h'))
    simp only [World.own, e, Option.bind_some, World.bump, Stop.lookup_map_ne D hJ]
theorem Stop.lister_unwait {w : World G} {c : ℕ} {a : PrepRun G} (hc : w.runs[c]? = some a) {v : ℕ} {b : PrepRun G}
    (h : World.Lister ρ { w with runs := w.runs.set c { a with wait := none } } I v b) : ∃ b', w.Lister ρ I v b' := by
  obtain ⟨hn, hb, hr, hd, hC, hy⟩ := h
  rcases List.mem_or_eq_of_mem_set hb with hb' | rfl
  · exact ⟨b, hn, hb', hr, hd, hC, hy⟩
  · exact ⟨a, hn, List.mem_of_getElem? hc, hr, hd, hC, hy⟩
theorem Stop.lock_head {w : World G} (hw : w.Sane ρ) {a : PrepRun G} (ha : a ∈ w.runs) (hl : a.Locked) :
    ∃ y ∈ a.log.head?, y.1.step matches .commit :=
  Stop.lock_head_help hw ha hl
end MoulinMajority.Adaptive
