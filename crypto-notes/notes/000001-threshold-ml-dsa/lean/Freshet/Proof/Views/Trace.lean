import Freshet.Proof.Views.InvKeep
/-! # Two locks: what a run of random oracles leaves in the table

Each call of a program under random oracles leaves its answer in the table, to the end of the run (`ro_call_seq`). These
lemmas read off the table at the end of a notarize or finalize vote the points that the invariant needs. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

section Trace
variable {Z β γ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- A call leaves its answer in the table, and the run goes on from the table with it. -/
theorem ro_call_seq {z : Z} {k : V z → Prog Z V β} {T : Tab V} {r : β × Tab V}
    (hr : r ∈ (lawWith (ro ν) (call z >>= k) T).support) :
    ∃ w, r.2 z = some w ∧ (∀ w', T z = some w' → w' = w) ∧ Extends T (update T z (some w)) ∧
      r ∈ (lawWith (ro ν) (k w) (update T z (some w))).support := by
  rw [mem_lawWith_seq] at hr
  obtain ⟨y, hy, hr⟩ := hr
  rw [lawWith_call] at hy
  obtain ⟨e, hv⟩ := mem_ro ν hy
  refine ⟨y.1, ?_, fun w' h => (hv w' h).symm, ?_, ?_⟩
  · have := ro_extends ν (k y.1) y.2 r hr
    exact this z y.1 (by rw [e]; simp)
  · intro z' w' h'
    by_cases hz : z' = z
    · subst hz; rw [hv w' h']; simp
    · rw [update_of_ne hz]; exact h'
  · rw [← e]; exact hr

/-- A part of a program whose answers are not read later extends the table. -/
theorem ro_skip_seq {p : Prog Z V γ} {k : γ → Prog Z V β} {T : Tab V} {r : β × Tab V}
    (hr : r ∈ (lawWith (ro ν) (p >>= k) T).support) :
    ∃ y : γ × Tab V, Extends T y.2 ∧ r ∈ (lawWith (ro ν) (k y.1) y.2).support := by
  rw [mem_lawWith_seq] at hr
  obtain ⟨y, hy, hr⟩ := hr
  exact ⟨y, ro_extends ν p T y hy, hr⟩
end Trace
end Freshet.Views
